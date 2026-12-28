-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Definitions

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Parabolic
variable {X : Type} [MeasurableSpace X] {μ : Measure X} {ρ : X → ℝ}
  {s B A R γ : ℝ} {f : X → ℝ}

/-- A common summation argument for small and large distances. -/
private theorem geometric_shells {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (hA : 0 < A) (hB : 0 < B)
    (hg : ∀ r, 0 < r → μ {x | ρ x < r} ≤ ENNReal.ofReal (A * r ^ s))
    (r : ℕ → ℝ) (hr : ∀ n, 0 < r n) (U : ℕ → Set X)
    (hU : ∀ n, MeasurableSet (U n)) (hcover : ∀ x, f x ≠ 0 → ∃ n, x ∈ U n)
    (hsub : ∀ n, U n ⊆ {x | ρ x < 2 * r n})
    (hsize : ∀ n, ∀ x ∈ U n, |f x| ≤ B * q^n * (r n)^(-s)) :
    (∫⁻ x, ‖f x‖ₑ ∂μ) ≤ ENNReal.ofReal (B * A * 2^s * (1-q)⁻¹) := by
  let D := B * A * 2^s
  have hD : 0 < D := by unfold D; positivity
  have hsum : ∑' n : ℕ, ENNReal.ofReal (D*q^n) = ENNReal.ofReal (D * (1-q)⁻¹) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      ((summable_geometric_of_lt_one hq.le hq').mul_left D),
      tsum_mul_left, tsum_geometric_of_lt_one hq.le hq']
  have he : (∫⁻ x, ‖f x‖ₑ ∂μ) = ∫⁻ x in ⋃ n, U n, ‖f x‖ₑ ∂μ := by
    rw [← lintegral_indicator (MeasurableSet.iUnion hU)]
    apply lintegral_congr
    intro x
    by_cases hx : x ∈ ⋃ n, U n
    · rw [indicator_of_mem hx]
    have hz : f x = 0 := by_contra fun hn => hx (mem_iUnion.mpr (hcover x hn))
    simp [indicator_of_notMem hx, hz]
  rw [he, ← hsum]
  refine (lintegral_iUnion_le U _).trans (tsum_le_tsum fun n => ?_)
  have hp := hr n
  calc
    _ ≤ ∫⁻ _x in U n, ENNReal.ofReal (B*q^n*(r n)^(-s)) ∂μ := by
      refine setLIntegral_mono' (hU n) fun x hx => ?_
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hsize n x hx)
    _ ≤ ENNReal.ofReal (B*q^n*(r n)^(-s)) * ENNReal.ofReal (A*(2*r n)^s) := by
      rw [setLIntegral_const]
      exact mul_le_mul_of_nonneg_left ((measure_mono (hsub n)).trans (hg _ (by positivity))) zero_le
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hp.le,
        Real.rpow_neg hp.le]
      have hpos : 0 < r n ^ s := by positivity
      unfold D
      congr 1
      field_simp

/-- Summation of the kernel difference outside the doubled ball. -/
theorem far_integral (hs : 0 < s) (hR : 0 < R) (hA : 0 < A) (hB : 0 < B)
    (hρ : Measurable ρ)
    (hg : ∀ r, 0 < r → μ {x | ρ x < r} ≤ ENNReal.ofReal (A * r ^ s))
    (hsupp : ∀ x, f x ≠ 0 → R ≤ ρ x)
    (hf : ∀ x, R ≤ ρ x → |f x| ≤ B * R * (ρ x)^(-s-1)) :
    (∫⁻ x, ‖f x‖ₑ ∂μ) ≤ ENNReal.ofReal (B * A * 2^s * (1-1/2)⁻¹) := by
  let r := fun n : ℕ => (2:ℝ)^n * R
  let U := fun n => {x | r n ≤ ρ x ∧ ρ x < 2 * r n}
  refine geometric_shells (q := 1/2) (by norm_num) (by norm_num) hA hB hg r
    (fun n => by unfold r; positivity) U
    (fun _ => (measurableSet_le measurable_const hρ).inter (measurableSet_lt hρ measurable_const))
    ?_ (fun _ _ hx => hx.2) ?_
  · intro x hx
    obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near ((one_le_div hR).mpr (hsupp x hx))
      (by norm_num : (1:ℝ) < 2)
    rw [pow_succ, div_lt_iff₀ hR] at hn'
    exact ⟨n,(le_div_iff₀ hR).mp hn,by unfold r; linarith⟩
  · intro n x hx
    have hr : 0 < r n := by unfold r; positivity
    have hr' : R ≤ r n := le_mul_of_one_le_left hR.le (one_le_pow₀ (by norm_num))
    refine (hf x (hr'.trans hx.1)).trans ?_
    calc
      _ ≤ B * R * (r n)^(-s-1) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hr hx.1 (by linarith)) (by positivity)
      _ = _ := by
        rw [Real.rpow_sub_one hr.ne', div_pow, one_pow]
        unfold r
        field_simp

/-- A Hölder increment of order γ makes the singularity summable.
The origin is explicitly excluded from the support. -/
theorem near_integral (hs : 0 < s) (hR : 0 < R) (hA : 0 < A) (hB : 0 < B)
    (hγ : 0 < γ) (hρ : Measurable ρ)
    (hg : ∀ r, 0 < r → μ {x | ρ x < r} ≤ ENNReal.ofReal (A * r ^ s))
    (hsupp : ∀ x, f x ≠ 0 → 0 < ρ x ∧ ρ x ≤ R)
    (hf : ∀ x, 0 < ρ x → ρ x ≤ R → |f x| ≤ B * (ρ x/R)^γ * (ρ x)^(-s)) :
    (∫⁻ x, ‖f x‖ₑ ∂μ) ≤
      ENNReal.ofReal (B * 2^s * A * 2^s * (1-(1/2:ℝ)^γ)⁻¹) := by
  let r := fun n : ℕ => (1/2:ℝ)^n * R
  let U := fun n => {x | (1/2) * r n < ρ x ∧ ρ x ≤ r n}
  refine geometric_shells (q := (1/2:ℝ)^γ) (by positivity)
    (Real.rpow_lt_one (by norm_num) (by norm_num) hγ) hA (by positivity) hg r
    (fun n => by unfold r; positivity) U
    (fun _ => (measurableSet_lt measurable_const hρ).inter (measurableSet_le hρ measurable_const))
    ?_ ?_ ?_
  · intro x hx
    obtain ⟨hp,hle⟩ := hsupp x hx
    obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near_of_lt_one (div_pos hp hR)
      ((div_le_one hR).mpr hle) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    rw [pow_succ', lt_div_iff₀ hR, mul_assoc] at hn
    exact ⟨n,hn,(div_le_iff₀ hR).mp hn'⟩
  · intro n x hx
    have hr : 0 < r n := by unfold r; positivity
    exact hx.2.trans_lt (by linarith : r n < 2*r n)
  · intro n x hx
    have hr : 0 < r n := by unfold r; positivity
    have hp : 0 < ρ x := lt_trans (by positivity) hx.1
    have hr' : r n ≤ R := mul_le_of_le_one_left hR.le (pow_le_one₀ (by norm_num) (by norm_num))
    have hpow : (ρ x/R)^γ ≤ ((1/2:ℝ)^γ)^n := by
      rw [← Real.rpow_mul_natCast (by norm_num), mul_comm γ, Real.rpow_natCast_mul (by norm_num)]
      exact Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hR).mpr hx.2) hγ.le
    have hpow' : (ρ x)^(-s) ≤ 2^s * (r n)^(-s) := by
      have h := Real.rpow_le_rpow_of_nonpos (by positivity) hx.1.le (neg_nonpos.mpr hs.le)
      rwa [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/2) hr.le, one_div,
        Real.inv_rpow (by norm_num : (0:ℝ) ≤ 2), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
        inv_inv] at h
    refine (hf x hp (hx.2.trans hr')).trans ?_
    calc
      _ ≤ B * ((1/2:ℝ)^γ)^n * (2^s * (r n)^(-s)) := by gcongr
      _ = _ := by ring


/-- The square of a size kernel is integrable at infinity for every
positive dimension, including the range below one. -/
theorem exterior_square (hs : 0 < s) (hR : 0 < R) (hA : 0 < A) (hB : 0 < B)
    (hρ : Measurable ρ)
    (hg : ∀ r, 0 < r → μ {x | ρ x < r} ≤ ENNReal.ofReal (A * r ^ s))
    (hsupp : ∀ x, f x ≠ 0 → R ≤ ρ x)
    (hf : ∀ x, R ≤ ρ x → |f x| ≤ B * (ρ x)^(-s)) :
    (∫⁻ x, ‖(f x)^2‖ₑ ∂μ) < ∞ := by
  let r := fun n : ℕ => (2:ℝ)^n * R
  let U := fun n => {x | r n ≤ ρ x ∧ ρ x < 2 * r n}
  have hq : (2:ℝ)^(-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  refine lt_of_le_of_lt (geometric_shells (q := (2:ℝ)^(-s)) (by positivity) hq hA
    (by positivity : 0 < B^2 * R^(-s)) hg r (fun n => by unfold r; positivity) U
    (fun _ => (measurableSet_le measurable_const hρ).inter (measurableSet_lt hρ measurable_const))
    ?_ (fun _ _ hx => hx.2) ?_) ENNReal.ofReal_lt_top
  · intro x hx
    have hx' : f x ≠ 0 := fun he => hx (by simp [he])
    obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near ((one_le_div hR).mpr (hsupp x hx'))
      (by norm_num : (1:ℝ) < 2)
    rw [pow_succ, div_lt_iff₀ hR] at hn'
    exact ⟨n,(le_div_iff₀ hR).mp hn,by unfold r; linarith⟩
  · intro n x hx
    have hr : 0 < r n := by unfold r; positivity
    have hr' : R ≤ r n := le_mul_of_one_le_left hR.le (one_le_pow₀ (by norm_num))
    have hl := (hf x (hr'.trans hx.1)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hr hx.1 (by linarith)) hB.le)
    rw [abs_of_nonneg (sq_nonneg _),← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) hl 2).trans_eq ?_
    have he : r n ^ (-s) = ((2:ℝ)^(-s))^n * R^(-s) := by
      unfold r
      rw [Real.mul_rpow (by positivity) hR.le,
        ← Real.rpow_natCast_mul (by norm_num), mul_comm (n:ℝ),Real.rpow_mul_natCast (by norm_num)]
    rw [he]
    ring

end Parabolic
