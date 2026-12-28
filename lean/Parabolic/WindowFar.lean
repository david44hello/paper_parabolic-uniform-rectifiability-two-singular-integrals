-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeatFarCut
public import Parabolic.WindowHeat

@[expose] public section
open MeasureTheory Set Filter
noncomputable section
namespace Parabolic

variable {k : ℕ} {a b h : ℝ} {ψ : Point k → ℝ}

private theorem window_heat_outer (s b : ℝ) (ha : 0 < a) (ha₁ : a ≤ 1)
    {z : Point k} (hz : 2 ≤ gauge z) :
    window a b z * heat s z = heat s z - lostHeat s b z := by
  have he : 2 ≤ gauge z / a := (le_div_iff₀ ha).mpr (by linarith)
  rw [window, χ_eq_one he, one_mul, lostHeat]
  ring

/-- For separated points the inner cutoff is one at both arguments.
The outer cutoff error has the same difference bound as the heat kernel. -/
theorem window_heat_far_difference (k : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ a b : ℝ, 0 < a → 0 < b → a ≤ 1 →
      ∀ p q : Point k, 4 ≤ gauge p → 2 * gauge q ≤ gauge p →
        |window a b (par p q) * heat ((k : ℝ) + 2) (par p q) -
          window a b p * heat ((k : ℝ) + 2) p| ≤
          A * gauge q * (1 + gauge p) ^ (-(k : ℝ) - 4) := by
  obtain ⟨U, hU, _, hu⟩ := heat_size_difference_general k ((k : ℝ) + 2)
  obtain ⟨V, hV, hv⟩ := lostHeat_size_difference k ((k : ℝ) + 2)
  refine ⟨(U + V) * (2 : ℝ) ^ ((k : ℝ) + 4), by positivity, ?_⟩
  intro a b ha hb ha₁ p q hp hq
  have hp₀ : 0 < gauge p := by linarith
  have ht := par_triangle p q 0
  rw [show par p 0 = p from sub_zero p, show par q 0 = q from sub_zero q] at ht
  have hpq : 2 ≤ gauge (par p q) := by linarith
  have hw : gauge p ^ (-(k : ℝ) - 4) ≤
      (2 : ℝ) ^ ((k : ℝ) + 4) * (1 + gauge p) ^ (-(k : ℝ) - 4) := by
    calc
      _ ≤ ((1 + gauge p) / 2) ^ (-(k : ℝ) - 4) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith)
          (by linarith [Nat.cast_nonneg (α := ℝ) k])
      _ = _ := by
        rw [Real.div_rpow (by positivity) zero_le_two, div_eq_mul_inv,
          ← Real.rpow_neg zero_le_two, show -(-(k : ℝ) - 4) = (k : ℝ) + 4 by ring, mul_comm]
  rw [window_heat_outer _ _ ha ha₁ hpq, window_heat_outer _ _ ha ha₁ (by linarith : 2 ≤ gauge p),
    sub_sub_sub_comm]
  refine (abs_sub _ _).trans ((add_le_add (hu p q hp₀ hq) ((hv b hb).2 p q hp₀ hq)).trans ?_)
  rw [show -((k : ℝ) + 2) - 2 = -(k : ℝ) - 4 by ring, ← add_mul, ← add_mul]
  refine (mul_le_mul_of_nonneg_left hw (mul_nonneg (add_pos hU hV).le (gauge_nonneg q))).trans_eq ?_
  ring

private theorem centered_pairing_bound (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hz : (∫ q, ψ q) = 0) {K : Point k → ℝ} (hK : Continuous K) (c M : ℝ)
    (hbound : ∀ q ∈ Function.support ψ, |K q - c| ≤ M) :
    |∫ q, ψ q * K q| ≤ (∫ q, |ψ q|) * M := by
  have hi : Integrable ψ volume := hψ.integrable_of_hasCompactSupport hc
  have hmul : Integrable (fun q => ψ q * K q) volume :=
    (hψ.mul hK).integrable_of_hasCompactSupport hc.mul_right
  have he : (∫ q, ψ q * K q) = ∫ q, ψ q * (K q - c) := by
    simp_rw [mul_sub]
    rw [integral_sub hmul (hi.mul_const c), integral_mul_const, hz, zero_mul, sub_zero]
  rw [he, ← Real.norm_eq_abs, ← integral_mul_const]
  refine norm_integral_le_of_norm_le (hi.abs.mul_const M) (Eventually.of_forall fun q => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  by_cases hq : ψ q = 0
  · simp [hq]
  exact mul_le_mul_of_nonneg_left (hbound q hq) (abs_nonneg _)

/-- Cancellation of the test gains one power of decay, uniformly in both
window parameters, including when the outer cutoff meets the support. -/
theorem window_heat_far (hψ : Continuous ψ) (hc : HasCompactSupport ψ)
    (hz : (∫ q, ψ q) = 0) (hh : 1 ≤ h) (hs : Function.support ψ ⊆ ball par 0 h) :
    ∃ D : ℝ, 0 < D ∧ ∀ a b : ℝ, 0 < a → 0 < b → a ≤ 1 →
      ∀ p : Point k, 4 * h ≤ gauge p →
        |∫ q, (ψ p - ψ q) * (window a b (par p q) * heat ((k : ℝ) + 2) (par p q))| ≤
          D * (1 + gauge p) ^ (-(k : ℝ) - 4) := by
  obtain ⟨A, hA, hdiff⟩ := window_heat_far_difference k
  have hmass : 0 ≤ ∫ q, |ψ q| := integral_nonneg fun _ => abs_nonneg _
  have hh₀ := zero_lt_one.trans_le hh
  refine ⟨((∫ q, |ψ q|) + 1) * (A * h), by positivity, ?_⟩
  intro a b ha hb ha₁ p hp
  have hsmall (q : Point k) (hq : q ∈ Function.support ψ) : gauge q < h := by
    have hq' : gauge (par 0 q) < h := hs hq
    rwa [par, zero_sub, gauge_neg] at hq'
  have hp₀ : ψ p = 0 := by
    by_contra hn
    linarith only [hp, hh, hsmall p hn]
  let K (q : Point k) := window a b (par p q) * heat ((k : ℝ) + 2) (par p q)
  have hK : Continuous K :=
    (continuous_window_heat ((k : ℝ) + 2) ha b).comp (continuous_const.sub continuous_id)
  let w := (1 + gauge p) ^ (-(k : ℝ) - 4)
  have hw : 0 ≤ w := Real.rpow_nonneg (add_nonneg zero_le_one (gauge_nonneg p)) _
  have hbound (q : Point k) (hq : q ∈ Function.support ψ) : |K q - K 0| ≤ A * h * w := by
    have hq' := hsmall q hq
    unfold K
    rw [show par p 0 = p from sub_zero p]
    exact (hdiff a b ha hb ha₁ p q (by linarith) (by linarith)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq'.le hA.le) hw)
  simp_rw [hp₀, zero_sub, neg_mul, integral_neg, abs_neg]
  refine (centered_pairing_bound hψ hc hz hK (K 0) (A * h * w) hbound).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)) hw

end Parabolic
