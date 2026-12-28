-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.TimeCard

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Parabolic

/-- Until the sum of the neighborhood masses reaches the mass of E,
another separated time can be selected. -/
private theorem half_select {γ : Measure ℝ} {E : Set ℝ} {δ M : ℝ} (hδ : 0 < δ)
    (hu : ∀ t ∈ E, γ {u | |t - u| < δ} ≤ ENNReal.ofReal M) (n : ℕ)
    (hl : ∀ j : ℕ, j < n → ENNReal.ofReal ((j : ℝ) * M) < γ E) :
    ∃ S : Finset ℝ, (↑S : Set ℝ) ⊆ E ∧ S.card = n ∧
      (↑S : Set ℝ).Pairwise (fun x y => δ ≤ |x - y|) := by
  classical
  induction n with
  | zero => exact ⟨∅, by simp, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨S, hS, hc, hsep⟩ := ih fun j hj => hl j (hj.trans (Nat.lt_succ_self n))
    let V := fun t : ℝ => {u | |t - u| < δ}
    have hmiss : ¬ E ⊆ ⋃ t ∈ S, V t := by
      intro hcov
      apply (hl n (Nat.lt_succ_self n)).not_ge
      calc
        γ E ≤ ∑ t ∈ S, γ (V t) :=
          (measure_mono hcov).trans (measure_biUnion_finset_le S V)
        _ ≤ ∑ _t ∈ S, ENNReal.ofReal M := Finset.sum_le_sum fun t ht => hu t (hS ht)
        _ = ENNReal.ofReal ((n : ℝ) * M) := by
          rw [Finset.sum_const, nsmul_eq_mul, hc, ENNReal.ofReal_mul (Nat.cast_nonneg n),
            ENNReal.ofReal_natCast]
    obtain ⟨x, hx, hout⟩ := Set.not_subset.mp hmiss
    have hfar (t : ℝ) (ht : t ∈ S) : δ ≤ |t - x| :=
      le_of_not_gt fun h => hout (mem_iUnion₂.mpr ⟨t, ht, h⟩)
    have hxS : x ∉ S := by
      intro h
      have hd := hfar x h
      rw [sub_self, abs_zero] at hd
      exact hδ.not_ge hd
    refine ⟨insert x S, ?_, ?_, ?_⟩
    · rw [Finset.coe_insert]
      exact insert_subset hx hS
    · rw [Finset.card_insert_of_notMem hxS, hc]
    · rw [Finset.coe_insert]
      refine hsep.insert fun t ht _ => ⟨?_, hfar t ht⟩
      rw [abs_sub_comm]
      exact hfar t ht

private theorem half_fiber_gauge {d : ℕ} (p : Point d) (u : ℝ) :
    gauge (par p (p.1, u)) = 2 * Real.sqrt |p.2 - u| := by
  rw [show par p (p.1, u) = ((0 : Space d), p.2 - u) by apply Prod.ext <;> simp [par]]
  simp only [gauge, norm_zero, zero_pow (by norm_num : 4 ≠ 0), zero_add]
  have he : 16 * (p.2 - u) ^ 2 = (4 * |p.2 - u|) ^ 2 := by
    rw [mul_pow, sq_abs]
    ring
  rw [he, Real.sqrt_sq (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  norm_num

/-- A one-regular time measure in the square-root metric gives the endpoint
time count on the whole product support. The constant is independent of the
spatial dimension and of the measure carried by that support. -/
theorem half_count (d k : ℕ) (L : Space (k+1) →ₗᵢ[ℝ] Space d) (γ : Measure ℝ) :
    γ.Regular → γ ≠ 0 → ∀ C : ℝ, 0 < C →
      (∀ t ∈ γ.support, ∀ r : ℝ, 0 < r →
        ENNReal.ofReal (r / C) ≤ γ {u | 2 * Real.sqrt |t - u| < r} ∧
        γ {u | 2 * Real.sqrt |t - u| < r} ≤ ENNReal.ofReal (C * r)) →
      ∀ μ : Measure (Point d),
        μ.support = {p | p.1 ∈ LinearMap.range L.toLinearMap ∧ p.2 ∈ γ.support} →
        ∃ c : ℝ, 0 < c ∧ TimeCount μ (1 / 2) c := by
  classical
  intro _ _ C hC hγ μ hsupp
  let c := 1 / (4 * C ^ 2)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c, hc, ?_⟩
  intro p hp r hr _ h hh _
  rw [hsupp] at hp
  let E := γ.support ∩ {u | 2 * Real.sqrt |p.2 - u| < r / 2}
  have hmass : ENNReal.ofReal (r / 2 / C) ≤ γ E := by
    refine (hγ p.2 hp.2 (r / 2) (half_pos hr)).1.trans (measure_mono_ae ?_)
    filter_upwards [Measure.support_mem_ae (μ := γ)] with u hu
    exact fun hmem => ⟨hu, hmem⟩
  have hroot := Real.sqrt_pos.mpr hh
  let M := C * (2 * r * Real.sqrt h)
  have hM : 0 < M := by unfold M; positivity
  have hu (t : ℝ) (ht : t ∈ E) :
      γ {u | |t - u| < h * r ^ 2} ≤ ENNReal.ofReal M := by
    refine (measure_mono ?_).trans (hγ t ht.1 (2 * r * Real.sqrt h) (by positivity)).2
    intro u hut
    have hlt := Real.sqrt_lt_sqrt (abs_nonneg (t - u)) (show |t - u| < h * r ^ 2 from hut)
    rw [Real.sqrt_mul hh.le, Real.sqrt_sq hr.le] at hlt
    change 2 * Real.sqrt |t - u| < 2 * r * Real.sqrt h
    linarith only [hlt]
  let b := c * h ^ (-(1 / 2 : ℝ))
  have hb : b * M = r / 2 / C := by
    unfold b c M
    rw [Real.rpow_neg hh.le, ← Real.sqrt_eq_rpow]
    field_simp
    norm_num
  have hl (j : ℕ) (hj : j < ⌈b⌉₊) : ENNReal.ofReal ((j : ℝ) * M) < γ E := by
    have hj' : (j : ℝ) < b := lt_of_not_ge fun hle => hj.not_ge (Nat.ceil_le.mpr hle)
    refine lt_of_lt_of_le ?_ hmass
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
      ((mul_lt_mul_of_pos_right hj' hM).trans_eq hb)
  obtain ⟨S, hS, hcard, hsep⟩ := half_select (mul_pos hh (sq_pos_of_pos hr)) hu ⌈b⌉₊ hl
  let lift := fun u : ℝ => (p.1, u)
  have hinj : Function.Injective lift := fun _ _ he => congrArg Prod.snd he
  refine ⟨S.image lift, ?_, ?_, ?_⟩
  · rw [Finset.coe_image]
    rintro _ ⟨u, huS, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hsupp]
      exact ⟨hp.1, (hS huS).1⟩
    · change gauge (par p (p.1, u)) ≤ r
      rw [half_fiber_gauge]
      exact (show 2 * Real.sqrt |p.2 - u| < r / 2 from (hS huS).2).le.trans
        (half_le_self hr.le)
  · rw [Finset.card_image_of_injective _ hinj, hcard]
    exact Nat.le_ceil b
  · rw [Finset.coe_image]
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
    exact hsep hx hy (fun he => hne (congrArg lift he))

end Parabolic
