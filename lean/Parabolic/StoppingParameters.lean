-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Definitions

@[expose] public section
namespace Parabolic

variable {ρ a b P W M C τ₀ d0 : ℝ}

/-- Choose the ancestor threshold before the detection constants are fixed. -/
theorem stopping_large_M (hρ : 0 < ρ) (hρ' : ρ < 1) :
    ∃ M : ℝ, 1 < M ∧ (M ^ 2)⁻¹ * (1 - ρ ^ 2)⁻¹ ≤ 1 / 4 := by
  have hpos : 0 < 1 - ρ ^ 2 := sub_pos.mpr (pow_lt_one₀ hρ.le hρ' (by decide))
  let T := 4 * (1 - ρ ^ 2)⁻¹
  have hT : 0 < T := by unfold T; positivity
  refine ⟨1 + T, lt_add_of_pos_right _ hT, ?_⟩
  rw [inv_mul_le_iff₀ (by positivity : 0 < (1 + T) ^ 2)]
  have hle : T ≤ (1 + T) ^ 2 := by nlinarith [sq_nonneg T]
  unfold T at hle ⊢
  linarith only [hle]

/-- Parameters for the finite-depth stopping argument. The absorption
threshold and counting budget are fixed before the initial ceiling and depth. -/
theorem stopping_parameters (hρ : 0 < ρ) (hρ' : ρ < 1)
    (ha : 0 < a) (hb : 0 < b) (hP : 0 < P) (hW : 0 < W)
    (hM : 1 < M) (hC : 1 < C) (hτ₀ : 0 < τ₀) :
    ∃ (τ : ℝ) (N : ℕ) (d0 : ℝ) (h : ℕ),
      0 < τ ∧ τ ≤ τ₀ ∧ τ ^ 2 / a ^ 2 * P ≤ 1 / 4 ∧ 1 ≤ N ∧
      P * (1 + 2 * (M ^ 2 / (1 - ρ ^ 2) + W / b ^ 2 + 1 / 4)) / a ^ 2 ≤ (N : ℝ) / 2 ∧
      0 < d0 ∧ d0 * C ^ (N + 2) < τ ∧ M * ρ ^ h < d0 := by
  let τ := min τ₀ (Real.sqrt (a ^ 2 / (4 * P)))
  have hτ : 0 < τ := lt_min hτ₀ (Real.sqrt_pos.mpr (by positivity))
  have habs : τ ^ 2 / a ^ 2 * P ≤ 1 / 4 := by
    have ht : τ ^ 2 ≤ a ^ 2 / (4 * P) :=
      (pow_le_pow_left₀ hτ.le (min_le_right _ _) 2).trans_eq (Real.sq_sqrt (by positivity))
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (sq_pos_of_pos ha) (by norm_num : (0 : ℝ) < 4)]
    linarith only [(le_div_iff₀ (by positivity : 0 < 4 * P)).mp ht]
  let S := P * (1 + 2 * (M ^ 2 / (1 - ρ ^ 2) + W / b ^ 2 + 1 / 4)) / a ^ 2
  have hden : 0 < 1 - ρ ^ 2 := sub_pos.mpr (pow_lt_one₀ hρ.le hρ' (by decide))
  have hS : 0 < S := by unfold S; positivity
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * S)
  have hN0 : 0 < (N : ℝ) := lt_trans (by positivity) hN
  have hN1 : 0 < N := by exact_mod_cast hN0
  have hcount : S ≤ (N : ℝ) / 2 := by linarith only [hN]
  have hC0 := zero_lt_one.trans hC
  have hM0 := zero_lt_one.trans hM
  let d0 := τ / 2 / C ^ (N + 2)
  have hd : 0 < d0 := by unfold d0; positivity
  have hgap : d0 * C ^ (N + 2) < τ := by
    rw [show d0 = τ / 2 / C ^ (N + 2) from rfl, div_mul_cancel₀ _ (by positivity)]
    exact half_lt_self hτ
  obtain ⟨h, hh⟩ := exists_pow_lt_of_lt_one (div_pos hd hM0) hρ'
  refine ⟨τ, N, d0, h, hτ, min_le_left _ _, habs, hN1, hcount, hd, hgap, ?_⟩
  rw [mul_comm]
  exact (lt_div_iff₀ hM0).mp hh

/-- An initial value discounted by h powers controls all levels through h.
Only steps strictly before h are needed. -/
theorem stopping_initial_bound (hC : 1 < C) {h : ℕ} (hd : 0 < d0) {β : ℕ → ℝ}
    (hstart : β 0 ≤ d0 / C ^ h) (hstep : ∀ i < h, β (i + 1) ≤ C * β i) :
    ∀ i ≤ h, β i ≤ d0 := by
  have hC0 := zero_lt_one.trans hC
  have hg (i : ℕ) (hi : i ≤ h) : β i ≤ C ^ i * (d0 / C ^ h) := by
    induction i with
    | zero => simpa using hstart
    | succ i ih =>
      rw [pow_succ', mul_assoc]
      exact (hstep i hi).trans (mul_le_mul_of_nonneg_left (ih (by omega)) hC0.le)
  intro i hi
  calc
    β i ≤ C ^ i * (d0 / C ^ h) := hg i hi
    _ ≤ C ^ h * (d0 / C ^ h) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC.le hi) (by positivity)
    _ = d0 := mul_div_cancel₀ _ (by positivity)

/-- Version for a nonnegative sequence with the step bound at every index. -/
theorem stopping_initial_levels (hC : 1 < C) (h : ℕ) (hd : 0 < d0) {β : ℕ → ℝ}
    (_hβ : ∀ i, 0 ≤ β i) (hstart : β 0 ≤ d0 / C ^ h)
    (hstep : ∀ i, β (i + 1) ≤ C * β i) :
    ∀ i ≤ h, β i ≤ d0 :=
  stopping_initial_bound hC hd hstart (fun i _ => hstep i)

end Parabolic
