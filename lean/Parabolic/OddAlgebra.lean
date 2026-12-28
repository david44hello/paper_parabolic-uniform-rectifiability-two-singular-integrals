-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddBlock

@[expose] public section
open scoped ContDiff
noncomputable section
namespace Parabolic.Odd

variable {d : ℕ} {B C : ℝ} {H K : Point d → ℝ}

private lemma norm_second (H : Point d → ℝ) (z : Point d) :
    ‖iteratedFDeriv ℝ 2 H z‖ = ‖fderiv ℝ (fderiv ℝ H) z‖ := by
  rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]

theorem smoothBlock_iff :
    SmoothBlock B H ↔ ContDiff ℝ ∞ H ∧
      ∀ n : ℕ, n ≤ 2 → ∀ z, ‖iteratedFDeriv ℝ n H z‖ ≤ B := by
  constructor
  · intro h
    refine ⟨h.smooth, fun n hn z => ?_⟩
    interval_cases n
    · simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h.bound z
    · simpa only [norm_iteratedFDeriv_one] using h.first z
    · simpa only [norm_second] using h.second z
  · rintro ⟨h, h'⟩
    refine ⟨h, fun z => ?_, fun z => ?_, fun z => ?_⟩
    · simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using h' 0 (by decide) z
    · simpa only [norm_iteratedFDeriv_one] using h' 1 (by decide) z
    · simpa only [norm_second] using h' 2 le_rfl z

namespace SmoothBlock

theorem nonneg (h : SmoothBlock B H) : 0 ≤ B :=
  (abs_nonneg _).trans (h.bound 0)

theorem mono (h : SmoothBlock B H) (hle : B ≤ C) : SmoothBlock C H :=
  ⟨h.smooth, fun z => (h.bound z).trans hle, fun z => (h.first z).trans hle,
    fun z => (h.second z).trans hle⟩

theorem iterated (h : SmoothBlock B H) {n : ℕ} (hn : n ≤ 2) (z : Point d) :
    ‖iteratedFDeriv ℝ n H z‖ ≤ B :=
  (smoothBlock_iff.mp h).2 n hn z

theorem add (h : SmoothBlock B H) (k : SmoothBlock C K) :
    SmoothBlock (B + C) (H + K) := by
  refine smoothBlock_iff.mpr ⟨h.smooth.add k.smooth, fun n hn z => ?_⟩
  rw [iteratedFDeriv_add_apply (h.smooth.contDiffAt.of_le (by simp))
    (k.smooth.contDiffAt.of_le (by simp))]
  exact (norm_add_le _ _).trans (add_le_add (h.iterated hn z) (k.iterated hn z))

theorem sub (h : SmoothBlock B H) (k : SmoothBlock C K) :
    SmoothBlock (B + C) (H - K) := by
  refine smoothBlock_iff.mpr ⟨h.smooth.sub k.smooth, fun n hn z => ?_⟩
  rw [iteratedFDeriv_sub_apply (h.smooth.contDiffAt.of_le (by simp))
    (k.smooth.contDiffAt.of_le (by simp))]
  exact (norm_sub_le _ _).trans (add_le_add (h.iterated hn z) (k.iterated hn z))

theorem const_mul (h : SmoothBlock B H) (c : ℝ) :
    SmoothBlock (|c| * B) (fun z => c * H z) := by
  change SmoothBlock (|c| * B) (c • H)
  refine smoothBlock_iff.mpr ⟨h.smooth.const_smul c, fun n hn z => ?_⟩
  rw [iteratedFDeriv_const_smul_apply (h.smooth.contDiffAt.of_le (by simp)),
    norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (h.iterated hn z) (abs_nonneg _)

theorem sum {ι : Type*} {J : Finset ι} {H : ι → Point d → ℝ} {b : ι → ℝ}
    (h : ∀ j ∈ J, SmoothBlock (b j) (H j)) :
    SmoothBlock (∑ j ∈ J, b j) (fun z => ∑ j ∈ J, H j z) := by
  refine smoothBlock_iff.mpr ⟨ContDiff.sum fun j hj => (h j hj).smooth, fun n hn z => ?_⟩
  rw [iteratedFDeriv_sum (i := n) (f := H) (u := J)
    (fun j hj => (h j hj).smooth.of_le (by simp)), Finset.sum_apply]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => (h j hj).iterated hn z)

theorem linear_combination {ι : Type*} {J : Finset ι} {H : ι → Point d → ℝ}
    {c : ι → ℝ} (hB : 0 ≤ B) (h : ∀ j ∈ J, SmoothBlock B (H j))
    (hc : ∑ j ∈ J, |c j| ≤ 2) :
    SmoothBlock (2 * B) (fun z => ∑ j ∈ J, c j * H j z) := by
  apply (sum (b := fun j => |c j| * B) (H := fun j z => c j * H j z)
    (fun j hj => (h j hj).const_mul (c j))).mono
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hc hB

/-- This version also covers an empty index set with an arbitrary real bound. -/
theorem linear_combination_abs {ι : Type*} {J : Finset ι} {H : ι → Point d → ℝ}
    {c : ι → ℝ} (h : ∀ j ∈ J, SmoothBlock B (H j)) (hc : ∑ j ∈ J, |c j| ≤ 2) :
    SmoothBlock (2 * |B|) (fun z => ∑ j ∈ J, c j * H j z) :=
  linear_combination (abs_nonneg B) (fun j hj => (h j hj).mono (le_abs_self B)) hc

/-- Composition costs at most two powers of an operator norm bound above one. -/
theorem comp_clm (h : SmoothBlock B H) (T : Point d →L[ℝ] Point d)
    {D : ℝ} (hD : 1 ≤ D) (hT : ‖T‖ ≤ D) :
    SmoothBlock (B * D ^ 2) (H ∘ T) := by
  refine smoothBlock_iff.mpr ⟨h.smooth.comp T.contDiff, fun n hn z => ?_⟩
  rw [T.iteratedFDeriv_comp_right h.smooth z (i := n) (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hp : ‖T‖ ^ n ≤ D ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg T) hT n).trans (pow_le_pow_right₀ hD hn)
  exact mul_le_mul (h.iterated hn _) hp (by positivity) h.nonneg

theorem neg_comp (h : SmoothBlock B H) : SmoothBlock B (fun z => H (-z)) := by
  let T : Point d →L[ℝ] Point d := -ContinuousLinearMap.id ℝ (Point d)
  have hT : ‖T‖ ≤ 1 := T.opNorm_le_bound zero_le_one (by intro z; simp [T])
  have hh := h.comp_clm T le_rfl hT
  rw [one_pow, mul_one] at hh
  exact hh

theorem anti (h : SmoothBlock B H) : SmoothBlock B (Odd.anti H) := by
  have heq : Odd.anti H = fun z => (1/2 : ℝ) * (H - fun x => H (-x)) z := by
    funext z
    simp only [Odd.anti, Pi.sub_apply]
    ring
  rw [heq]
  apply ((h.sub h.neg_comp).const_mul (1/2)).mono
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
  linarith

theorem symm (h : SmoothBlock B H) : SmoothBlock B (Odd.symm H) := by
  have heq : Odd.symm H = fun z => (1/2 : ℝ) * (H + fun x => H (-x)) z := by
    funext z
    simp only [Odd.symm, Pi.add_apply]
    ring
  rw [heq]
  apply ((h.add h.neg_comp).const_mul (1/2)).mono
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
  linarith

theorem comp_scale (h : SmoothBlock B H) {a : ℝ} (ha : 0 < a) :
    SmoothBlock (B * (max 1 (a ^ 2)) ^ 2) (fun z => H (scale a z)) := by
  let T : Point d →L[ℝ] Point d :=
    (a • ContinuousLinearMap.fst ℝ (Space d) ℝ).prod
      ((a ^ 2) • ContinuousLinearMap.snd ℝ (Space d) ℝ)
  have ha' : a ≤ max 1 (a ^ 2) := by
    rcases le_total a 1 with h1 | h1
    · exact le_max_of_le_left h1
    · exact le_max_of_le_right (by nlinarith)
  have hT : ‖T‖ ≤ max 1 (a ^ 2) := by
    apply T.opNorm_le_bound (by positivity)
    intro z
    change ‖scale a z‖ ≤ _
    simp only [scale, Prod.norm_def, norm_smul, norm_mul, Real.norm_of_nonneg ha.le,
      Real.norm_of_nonneg (sq_nonneg a)]
    exact max_le
      (mul_le_mul ha' (le_max_left _ _) (norm_nonneg _) (by positivity))
      (mul_le_mul (le_max_right _ _) (le_max_right _ _) (norm_nonneg _) (by positivity))
  exact h.comp_clm T (le_max_left _ _) hT

theorem cancel (h : SmoothBlock B H) (s : ℝ) {a : ℝ} (ha : 0 < a) :
    SmoothBlock (B + a ^ (s - 1) * (B * (max 1 (a ^ 2)) ^ 2)) (Odd.cancel s a H) := by
  have hc := h.sub ((h.comp_scale ha).const_mul (a ^ (s - 1)))
  rw [abs_of_pos (Real.rpow_pos_of_pos ha (s - 1))] at hc
  exact hc

end SmoothBlock

/-- One bound works for every block in every dimension. -/
theorem exists_cancel_bound (hB : 0 < B) (s : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} {H : Point d → ℝ},
      SmoothBlock B H → SmoothBlock C (cancel s a H) :=
  ⟨B + a ^ (s - 1) * (B * (max 1 (a ^ 2)) ^ 2), by positivity,
    fun {_} {_} h => h.cancel s ha⟩

theorem anti_neg (H : Point d → ℝ) (z : Point d) : anti H (-z) = -anti H z := by
  simp only [anti, neg_neg]
  ring

theorem symm_neg (H : Point d → ℝ) (z : Point d) : symm H (-z) = symm H z := by
  simp only [symm, neg_neg, add_comm]

theorem spatialOdd.anti (h : spatialOdd H) : spatialOdd (Odd.anti H) := by
  intro x t
  change (H (-x, t) - H (- -x, -t)) / 2 = -((H (x, t) - H (-x, -t)) / 2)
  rw [neg_neg, h x t, h x (-t)]
  ring

theorem spatialOdd.symm (h : spatialOdd H) : spatialOdd (Odd.symm H) := by
  intro x t
  change (H (-x, t) + H (- -x, -t)) / 2 = -((H (x, t) + H (-x, -t)) / 2)
  rw [neg_neg, h x t, h x (-t)]
  ring

theorem spatialOdd.cancel (h : spatialOdd H) (s a : ℝ) : spatialOdd (Odd.cancel s a H) := by
  intro x t
  simp only [Odd.cancel, scale, smul_neg]
  rw [h x t, h (a • x) (a ^ 2 * t)]
  ring

theorem cancel_parity {ε : ℝ} (h : ∀ z, H (-z) = ε * H z) (s a : ℝ) (z : Point d) :
    cancel s a H (-z) = ε * cancel s a H z := by
  have he : scale a (-z) = -scale a z := by
    apply Prod.ext <;> simp [scale]
  rw [cancel, cancel, he, h, h]
  ring

theorem cancel_odd (h : ∀ z, H (-z) = -H z) (s a : ℝ) (z : Point d) :
    cancel s a H (-z) = -cancel s a H z := by
  simpa only [neg_one_mul] using
    cancel_parity (H := H) (ε := -1) (by simpa only [neg_one_mul]) s a z

theorem cancel_even (h : ∀ z, H (-z) = H z) (s a : ℝ) (z : Point d) :
    cancel s a H (-z) = cancel s a H z := by
  simpa only [one_mul] using
    cancel_parity (H := H) (ε := 1) (by simpa only [one_mul]) s a z

theorem anti_vanish {R : ℝ} (h : ∀ z, R ≤ gauge z → H z = 0)
    (z : Point d) (hz : R ≤ gauge z) : anti H z = 0 := by
  rw [anti, h z hz, h (-z) (by rwa [gauge_neg]), sub_zero, zero_div]

theorem symm_vanish {R : ℝ} (h : ∀ z, R ≤ gauge z → H z = 0)
    (z : Point d) (hz : R ≤ gauge z) : symm H z = 0 := by
  rw [symm, h z hz, h (-z) (by rwa [gauge_neg]), add_zero, zero_div]

theorem cancel_vanish (h : ∀ z, 2 ≤ gauge z → H z = 0)
    (s : ℝ) {a : ℝ} (ha : 1 / 2 ≤ a) (z : Point d) (hz : 4 ≤ gauge z) :
    cancel s a H z = 0 := by
  have hscale : 2 ≤ gauge (scale a z) := by
    rw [gauge_scale (by linarith : 0 < a)]
    calc
      (2 : ℝ) = 1 / 2 * 4 := by norm_num
      _ ≤ a * gauge z := mul_le_mul ha hz (by norm_num) (by linarith)
  rw [cancel, h z (by linarith), h _ hscale, mul_zero, sub_zero]

theorem cancel_two_vanish (h : ∀ z, 2 ≤ gauge z → H z = 0)
    (s : ℝ) (z : Point d) (hz : 4 ≤ gauge z) : cancel s 2 H z = 0 :=
  cancel_vanish h s (by norm_num) z hz

theorem cancel_half_vanish (h : ∀ z, 2 ≤ gauge z → H z = 0)
    (s : ℝ) (z : Point d) (hz : 4 ≤ gauge z) : cancel s (1 / 2) H z = 0 :=
  cancel_vanish h s le_rfl z hz

end Parabolic.Odd
