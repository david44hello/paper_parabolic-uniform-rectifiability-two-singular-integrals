-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.TentMass
public import Parabolic.TentEntropy
public import Parabolic.TentSmall
public import Parabolic.Sharp

@[expose] public section
open MeasureTheory Set Filter
noncomputable section
namespace Parabolic.TimeTent

variable {ν : Measure ℝ} {w u L A B : ℝ}

theorem energy_nonneg (ν : Measure ℝ) (hw : 0 < w) : 0 ≤ energy ν w := by
  unfold energy
  exact tsum_nonneg fun j => div_nonneg (sq_nonneg _)
    (add_nonneg (mass_nonneg ν hw j) (mass_nonneg ν hw (j + 1)))

/-- The refinement inequality charges the energy at the finer width. -/
theorem total_refine [IsFiniteMeasure ν] (hs : ∀ᵐ t ∂ν, |t| ≤ 4) (hw : 0 < w) :
    total ν (w / 2) ≤ total ν w + 8 * energy ν (w / 2) := by
  have h := entropy_sum hw (mass_nonneg ν (half_pos hw))
    (mass_support_finite ν (half_pos hw) hs)
  simp_rw [← mass_refine ν hw] at h
  exact h

/-- Crude entropy control for all widths bounded away from zero. -/
private theorem total_coarse [IsFiniteMeasure ν] (hs : ∀ᵐ t ∂ν, |t| ≤ 4)
    (hB : 0 < B) (hm : ν.real univ ≤ B) (hu : 0 < u) (huw : u ≤ w) :
    total ν w ≤ B / u * B := by
  have hw := hu.trans_le huw
  have hf : Function.HasFiniteSupport (mass ν w) := mass_support_finite ν hw hs
  have hsum : Summable (fun j : ℤ => entropy w (mass ν w j)) :=
    summable_of_hasFiniteSupport (hf.fun_comp (g := entropy w) (by simp [entropy]))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hm (div_pos hB hu).le)
  refine hasSum_le ?_ hsum.hasSum ((hasSum_mass ν hw).mul_left (B / u))
  intro j
  have hpos := mass_nonneg ν hw j
  have hj : mass ν w j ≤ B := by
    calc
      _ ≤ ∫ _ : ℝ, (1 : ℝ) ∂ν :=
        integral_mono (hat_integrable ν hw j) (integrable_const _) (hat_le_one hw j)
      _ ≤ _ := by rw [integral_const, smul_eq_mul, mul_one]; exact hm
  rw [entropy, mul_comm]
  apply mul_le_mul_of_nonneg_right _ hpos
  exact (Real.log_le_self (div_nonneg hpos hw.le)).trans
    ((div_le_div_of_nonneg_right hj hw.le).trans (div_le_div_of_nonneg_left hB.le hu huw))

private theorem radius_nat (i : ℕ) : dyadicRadius (i : ℤ) = (1 / 2 : ℝ) ^ i := by
  rw [dyadicRadius, zpow_neg, zpow_natCast, one_div, inv_pow]

private theorem radius_sq_nat (i : ℕ) : dyadicRadius (i : ℤ) ^ 2 = (1 / 2 : ℝ) ^ (2 * i) := by
  rw [radius_nat, ← pow_mul, Nat.mul_comm]

private theorem total_next [IsFiniteMeasure ν] (hs : ∀ᵐ t ∂ν, |t| ≤ 4) (n : ℕ) :
    total ν ((1 / 2 : ℝ) ^ (n + 1)) ≤ total ν ((1 / 2 : ℝ) ^ n) +
      8 * energy ν ((1 / 2 : ℝ) ^ (n + 1)) := by
  rw [pow_succ, ← div_eq_mul_one_div]
  exact total_refine hs (by positivity)

private def pairCost (ν : Measure ℝ) (i : ℤ) : ℝ :=
  energy ν (dyadicRadius i ^ 2) + energy ν (dyadicRadius i ^ 2 / 2)

/-- The two widths at a fixed spatial level are the fine widths for
the two consecutive refinements ending at time levels 2i and 2i+1. -/
private theorem total_pair_step [IsFiniteMeasure ν] (hs : ∀ᵐ t ∂ν, |t| ≤ 4)
    (i : ℕ) {T : ℝ} (he : total ν ((1 / 2 : ℝ) ^ (2 * i)) ≤
      T + 8 * energy ν ((1 / 2 : ℝ) ^ (2 * i))) :
    total ν ((1 / 2 : ℝ) ^ (2 * i)) ≤ T + 8 * pairCost ν i ∧
    total ν ((1 / 2 : ℝ) ^ (2 * i + 1)) ≤ T + 8 * pairCost ν i := by
  have ho := total_next hs (2 * i)
  have hn := energy_nonneg ν (by positivity : 0 < (1 / 2 : ℝ) ^ (2 * i) / 2)
  rw [pairCost, radius_sq_nat, pow_succ, ← div_eq_mul_one_div]
  rw [pow_succ, ← div_eq_mul_one_div] at ho
  constructor <;> linarith only [he, ho, hn]

/-- Telescope in pairs, keeping both parities so that the last level may
be either even or odd. The initial even level uses the coarse bound. -/
private theorem total_pair_bound [IsFiniteMeasure ν] (hs : ∀ᵐ t ∂ν, |t| ≤ 4)
    {i₀ : ℕ} {T : ℝ} (hbase : total ν ((1 / 2 : ℝ) ^ (2 * i₀)) ≤ T)
    (i : ℕ) (hi : i₀ ≤ i) :
    total ν ((1 / 2 : ℝ) ^ (2 * i)) ≤
      T + 8 * (∑ j ∈ Finset.Icc (i₀ : ℤ) (i : ℤ), pairCost ν j) ∧
    total ν ((1 / 2 : ℝ) ^ (2 * i + 1)) ≤
      T + 8 * (∑ j ∈ Finset.Icc (i₀ : ℤ) (i : ℤ), pairCost ν j) := by
  induction i, hi using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton]
    apply total_pair_step hs
    exact hbase.trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) (energy_nonneg ν (by positivity))))
  | succ i hi ih =>
    have he : Finset.Icc (i₀ : ℤ) ((i + 1 : ℕ) : ℤ) =
        insert ((i + 1 : ℕ) : ℤ) (Finset.Icc (i₀ : ℤ) (i : ℤ)) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hn : ((i + 1 : ℕ) : ℤ) ∉ Finset.Icc (i₀ : ℤ) (i : ℤ) := by
      rw [Finset.mem_Icc]
      omega
    rw [he, Finset.sum_insert hn, add_comm (pairCost ν _), mul_add (8 : ℝ), ← add_assoc T]
    apply total_pair_step hs
    have hnext := total_next hs (2 * i + 1)
    rw [show 2 * i + 1 + 1 = 2 * (i + 1) by omega] at hnext
    exact hnext.trans (add_le_add ih.2 le_rfl)

/-- The energy estimate at the two endpoint widths controls entropy at all
dyadic widths. The initial level depends only on L, before ν is chosen. -/
theorem tent_telescoping (L A B : ℝ) (hL : 0 < L) (hA : 0 < A) (hB : 0 < B) :
    ∃ W : ℝ, 0 < W ∧ ∀ (ν : Measure ℝ) [IsFiniteMeasure ν],
      ν.real univ ≤ B → (∀ᵐ t ∂ν, |t| ≤ 4) →
      (∀ I : Finset ℤ, (∀ i ∈ I, L * dyadicRadius i < 1 ∧ dyadicRadius i ≤ 1) →
        ∀ w : ℤ → ℝ, (∀ i ∈ I, dyadicRadius i ^ 2 / 2 ≤ w i ∧ w i ≤ dyadicRadius i ^ 2) →
        (∑ i ∈ I, energy ν (w i)) ≤ A) →
      ∀ n : ℕ, total ν ((1 / 2 : ℝ) ^ n) ≤ W := by
  obtain ⟨i₀, h₀⟩ := exists_pow_lt_of_lt_one (one_div_pos.mpr hL)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have hrad (j : ℤ) (hj : (i₀ : ℤ) ≤ j) :
      L * dyadicRadius j < 1 ∧ dyadicRadius j ≤ 1 := by
    have hle : dyadicRadius j ≤ dyadicRadius (i₀ : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (neg_le_neg hj)
    rw [radius_nat] at hle
    exact ⟨(mul_comm _ _).trans_lt ((lt_div_iff₀ hL).mp (hle.trans_lt h₀)),
      hle.trans (pow_le_one₀ (by norm_num) (by norm_num))⟩
  let u := (1 / 2 : ℝ) ^ (2 * i₀)
  have hu : 0 < u := by unfold u; positivity
  let T := B / u * B
  have hT : 0 < T := by unfold T; positivity
  refine ⟨T + 16 * A, by positivity, ?_⟩
  intro ν _ hm hs henergy n
  have hbase : total ν u ≤ T := total_coarse hs hB hm hu le_rfl
  by_cases hsmall : n ≤ 2 * i₀
  · have hwidth : u ≤ (1 / 2 : ℝ) ^ n :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hsmall
    exact (total_coarse hs hB hm hu hwidth).trans (le_add_of_nonneg_right (by positivity))
  let i := n / 2
  have hi : i₀ ≤ i := by unfold i; omega
  let I := Finset.Icc (i₀ : ℤ) (i : ℤ)
  have hI := henergy I (fun j hj => hrad j (Finset.mem_Icc.mp hj).1)
  have hfull := hI (fun j => dyadicRadius j ^ 2)
    (fun _ _ => ⟨half_le_self (sq_nonneg _), le_rfl⟩)
  have hhalf := hI (fun j => dyadicRadius j ^ 2 / 2)
    (fun _ _ => ⟨le_rfl, half_le_self (sq_nonneg _)⟩)
  have hsum : (∑ j ∈ I, pairCost ν j) ≤ A + A := by
    unfold pairCost
    rw [Finset.sum_add_distrib]
    exact add_le_add hfull hhalf
  have hpair := total_pair_bound (i₀ := i₀) hs hbase i hi
  have he : n = 2 * i ∨ n = 2 * i + 1 := by unfold i; omega
  refine le_trans (b := T + 8 * ∑ j ∈ I, pairCost ν j) ?_ (by linarith only [hsum])
  rcases he with he | he
  · rw [he]
    exact hpair.1
  · rw [he]
    exact hpair.2

end Parabolic.TimeTent
