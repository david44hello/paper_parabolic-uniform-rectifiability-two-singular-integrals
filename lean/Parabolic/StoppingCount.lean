-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Definitions

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {P T : Finset ℤ} {m₀ : ℕ}

/-- Group the bad levels by the number of marked levels strictly below
them. Within each group the largest possible separation is m₀. -/
theorem stopping_count
    (hsep : ∀ i ∈ P, ∀ j ∈ P, i + (m₀ : ℤ) < j → ∃ t ∈ T, i < t ∧ t < j) :
    P.card ≤ (m₀ + 1) * (T.card + 1) := by
  let rank (i : ℤ) := (T.filter (· < i)).card
  have hmap : Set.MapsTo rank (P : Set ℤ) (Finset.range (T.card + 1) : Set ℕ) := by
    intro i _
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_filter_le _ _))
  have hgap (i : ℤ) (hi : i ∈ P) (j : ℤ) (hj : j ∈ P) (he : rank i = rank j) :
      j ≤ i + (m₀ : ℤ) := by
    by_contra! h
    obtain ⟨t, ht, hit, htj⟩ := hsep i hi j hj h
    have hlt : rank i < rank j := by
      apply Finset.card_lt_card
      constructor
      · intro k hk
        obtain ⟨hkT, hki⟩ := Finset.mem_filter.mp hk
        exact Finset.mem_filter.mpr ⟨hkT, hki.trans (hit.trans htj)⟩
      · intro hsub
        have hti := (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨ht, htj⟩))).2
        exact hit.not_gt hti
    exact hlt.ne he
  rw [Finset.card_eq_sum_card_fiberwise hmap]
  calc
    _ ≤ ∑ _k ∈ Finset.range (T.card + 1), (m₀ + 1) := by
      refine Finset.sum_le_sum fun k _ => ?_
      let F := P.filter (fun i => rank i = k)
      change F.card ≤ m₀ + 1
      by_cases hF : F.Nonempty
      · let i := F.min' hF
        obtain ⟨hi, he⟩ := Finset.mem_filter.mp (F.min'_mem hF)
        have hsub : F ⊆ Finset.Icc i (i + (m₀ : ℤ)) := by
          intro j hj
          obtain ⟨hjP, hjk⟩ := Finset.mem_filter.mp hj
          exact Finset.mem_Icc.mpr ⟨F.min'_le j hj, hgap i hi j hjP (he.trans hjk.symm)⟩
        refine (Finset.card_le_card hsub).trans ?_
        rw [Int.card_Icc]
        omega
      · simp [Finset.not_nonempty_iff_eq_empty.mp hF]
    _ = _ := by simp [Nat.mul_comm]

variable {α : Type*} {S : Set α} {X Y B : ℤ → Set α}

private theorem sum_indicator_eq_count (I : Finset ℤ) (E : ℤ → Set α) (p : α)
    [DecidablePred fun i => p ∈ E i] :
    (∑ i ∈ I, (E i).indicator (1 : α → ℝ≥0∞) p) =
      ((I.filter (fun i => p ∈ E i)).card : ℝ≥0∞) := by
  calc
    _ = ∑ _i ∈ I.filter (fun i => p ∈ E i), (1 : ℝ≥0∞) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : p ∈ E i <;> simp [hi]
    _ = _ := by simp

/-- At p only the bad and marked levels containing p count. The extra
term is the indicator of the top, so integration costs exactly μ S. -/
theorem stopping_count_pointwise
    (hsub : ∀ i ∈ P, X i ⊆ S)
    (hsep : ∀ p ∈ S, ∀ i ∈ P, p ∈ X i → ∀ j ∈ P, p ∈ X j →
      i + (m₀ : ℤ) < j → ∃ t ∈ T, i < t ∧ t < j ∧ p ∈ Y t) (p : α) :
    (∑ i ∈ P, (X i).indicator (1 : α → ℝ≥0∞) p) ≤
      (m₀ + 1 : ℝ≥0∞) * (S.indicator 1 p + ∑ t ∈ T, (Y t).indicator 1 p) := by
  classical
  by_cases hp : p ∈ S
  · have hcount := stopping_count (m₀ := m₀) (P := P.filter (fun i => p ∈ X i))
        (T := T.filter (fun t => p ∈ Y t)) (by
      intro i hi j hj hij
      obtain ⟨hiP, hpi⟩ := Finset.mem_filter.mp hi
      obtain ⟨hjP, hpj⟩ := Finset.mem_filter.mp hj
      obtain ⟨t, ht, hit, htj, hpt⟩ := hsep p hp i hiP hpi j hjP hpj hij
      exact ⟨t, Finset.mem_filter.mpr ⟨ht, hpt⟩, hit, htj⟩)
    rw [sum_indicator_eq_count, sum_indicator_eq_count, indicator_of_mem hp,
      Pi.one_apply, add_comm (1 : ℝ≥0∞)]
    exact_mod_cast hcount
  · have hz : ∀ i ∈ P, (X i).indicator (1 : α → ℝ≥0∞) p = 0 :=
      fun i hi => indicator_of_notMem (fun h => hp (hsub i hi h)) _
    rw [Finset.sum_eq_zero hz]
    exact zero_le

variable [MeasurableSpace α] {μ : Measure α}

private theorem lintegral_level_count {I : Finset ℤ} {E : ℤ → Set α}
    (hm : ∀ i ∈ I, MeasurableSet (E i)) :
    (∫⁻ p, ∑ i ∈ I, (E i).indicator (1 : α → ℝ≥0∞) p ∂μ) = ∑ i ∈ I, μ (E i) := by
  rw [lintegral_finsetSum I (f := fun i => (E i).indicator (1 : α → ℝ≥0∞))
    (fun i hi => measurable_one.indicator (hm i hi))]
  exact Finset.sum_congr rfl fun i hi => lintegral_indicator_one (hm i hi)

/-- The integrated stopping count works for arbitrary measures and with
overlap among the sets at different levels. -/
theorem stopping_measure_sum (μ : Measure α) (hS : MeasurableSet S)
    (hX : ∀ i ∈ P, MeasurableSet (X i)) (hY : ∀ t ∈ T, MeasurableSet (Y t))
    (hsub : ∀ i ∈ P, X i ⊆ S)
    (hsep : ∀ p ∈ S, ∀ i ∈ P, p ∈ X i → ∀ j ∈ P, p ∈ X j →
      i + (m₀ : ℤ) < j → ∃ t ∈ T, i < t ∧ t < j ∧ p ∈ Y t) :
    ∑ i ∈ P, μ (X i) ≤ (m₀ + 1 : ℝ≥0∞) * (μ S + ∑ t ∈ T, μ (Y t)) := by
  rw [← lintegral_level_count hX]
  refine (lintegral_mono (μ := μ) (stopping_count_pointwise hsub hsep)).trans_eq ?_
  rw [lintegral_const_mul' _ _ (by finiteness),
    lintegral_add_left (measurable_one.indicator hS), lintegral_indicator_one hS,
    lintegral_level_count hY]

/-- Transfer the count to the original bad sets before dividing by the
retained fraction. This form works for any extended nonnegative factor. -/
theorem stopping_measure_sum_mul {c : ℝ≥0∞} (hS : MeasurableSet S)
    (hX : ∀ i ∈ P, MeasurableSet (X i)) (hY : ∀ t ∈ T, MeasurableSet (Y t))
    (hsub : ∀ i ∈ P, X i ⊆ S)
    (hsep : ∀ p ∈ S, ∀ i ∈ P, p ∈ X i → ∀ j ∈ P, p ∈ X j →
      i + (m₀ : ℤ) < j → ∃ t ∈ T, i < t ∧ t < j ∧ p ∈ Y t)
    (hlower : ∀ i ∈ P, c * μ (B i) ≤ μ (X i)) :
    c * (∑ i ∈ P, μ (B i)) ≤ (m₀ + 1 : ℝ≥0∞) * (μ S + ∑ t ∈ T, μ (Y t)) := by
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum hlower).trans (stopping_measure_sum μ hS hX hY hsub hsep)

/-- If each retained set has at least a positive fraction c of the original
mass, the original sum has the explicit factor (m₀ + 1) / c. -/
theorem stopping_measure_sum_of_lower {c : ℝ} (hc : 0 < c) (hS : MeasurableSet S)
    (hX : ∀ i ∈ P, MeasurableSet (X i)) (hY : ∀ t ∈ T, MeasurableSet (Y t))
    (hsub : ∀ i ∈ P, X i ⊆ S)
    (hsep : ∀ p ∈ S, ∀ i ∈ P, p ∈ X i → ∀ j ∈ P, p ∈ X j →
      i + (m₀ : ℤ) < j → ∃ t ∈ T, i < t ∧ t < j ∧ p ∈ Y t)
    (hlower : ∀ i ∈ P, ENNReal.ofReal c * μ (B i) ≤ μ (X i)) :
    ∑ i ∈ P, μ (B i) ≤ (m₀ + 1 : ℝ≥0∞) / ENNReal.ofReal c *
      (μ S + ∑ t ∈ T, μ (Y t)) := by
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hc).ne'
    ENNReal.ofReal_ne_top).mp
  rw [← mul_assoc, ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top]
  exact stopping_measure_sum_mul hS hX hY hsub hsep hlower

end Parabolic
