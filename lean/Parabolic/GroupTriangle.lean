-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Group

@[expose] public section
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Parabolic
variable {d : ℕ}

private theorem gauge_nonneg (p : Point d) : 0 ≤ gauge p :=
  Real.sqrt_nonneg _

private theorem gauge_sq (p : Point d) :
    gauge p ^ 2 = Real.sqrt ((‖p.1‖ ^ 2) ^ 2 + (4 * p.2) ^ 2) := by
  have h : (‖p.1‖ ^ 2) ^ 2 + (4 * p.2) ^ 2 = ‖p.1‖ ^ 4 + 16 * p.2 ^ 2 := by ring
  rw [h]
  unfold gauge
  exact Real.sq_sqrt (Real.sqrt_nonneg _)

private theorem rotate_norm_sq {n : ℕ} (x : Space (n+n)) : ‖rotate x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq (rotate x), ← real_inner_self_eq_norm_sq x,
    PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_add, Fin.sum_univ_add]
  simp only [rotate_left, rotate_right, inner_neg_left, inner_neg_right, neg_neg]
  exact add_comm _ _

private theorem bessel_rotate {n : ℕ} (x y : Space (n+n)) :
    inner ℝ x y ^ 2 + inner ℝ (rotate x) y ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  let a := inner ℝ x y
  let b := inner ℝ (rotate x) y
  let v : Space (n+n) := a • x + b • rotate x
  have hv : inner ℝ v y = a ^ 2 + b ^ 2 := by
    simp only [v, inner_add_left, real_inner_smul_left, a, b]
    ring
  have horth : inner ℝ x (rotate x) = 0 := by
    rw [real_inner_comm, rotate_orthogonal]
  have hvn : ‖v‖ ^ 2 = (a ^ 2 + b ^ 2) * ‖x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq v]
    simp only [v, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq x, real_inner_self_eq_norm_sq (rotate x),
      rotate_orthogonal, horth, rotate_norm_sq]
    ring
  have hcs : a ^ 2 + b ^ 2 ≤ ‖v‖ * ‖y‖ := by
    rw [← hv]
    exact real_inner_le_norm v y
  have hsq : (a ^ 2 + b ^ 2) * (a ^ 2 + b ^ 2) ≤ (a ^ 2 + b ^ 2) * (‖x‖ ^ 2 * ‖y‖ ^ 2) := by
    calc (a ^ 2 + b ^ 2) * (a ^ 2 + b ^ 2)
        ≤ (‖v‖ * ‖y‖) * (‖v‖ * ‖y‖) := mul_le_mul hcs hcs (by positivity) (by positivity)
      _ = ‖v‖ ^ 2 * ‖y‖ ^ 2 := by ring
      _ = (a ^ 2 + b ^ 2) * (‖x‖ ^ 2 * ‖y‖ ^ 2) := by rw [hvn]; ring
  by_cases h0 : a ^ 2 + b ^ 2 = 0
  · change a ^ 2 + b ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2
    rw [h0]
    positivity
  · have hpos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    exact le_of_mul_le_mul_left hsq hpos

private theorem sqrt_add_sq_le (a₁ a₂ b₁ b₂ : ℝ) :
    Real.sqrt ((a₁ + b₁) ^ 2 + (a₂ + b₂) ^ 2) ≤
      Real.sqrt (a₁ ^ 2 + a₂ ^ 2) + Real.sqrt (b₁ ^ 2 + b₂ ^ 2) := by
  simpa only [Complex.norm_eq_sqrt_sq_add_sq, Complex.add_re, Complex.add_im] using
    norm_add_le (⟨a₁,a₂⟩ : ℂ) ⟨b₁,b₂⟩

private theorem gauge_mul_le {n : ℕ} (p q : Point (n+n)) :
    gauge (p.1 + q.1, p.2 + q.2 + inner ℝ (rotate p.1) q.1 / 2) ≤ gauge p + gauge q := by
  let r : Point (n+n) := (p.1 + q.1, p.2 + q.2 + inner ℝ (rotate p.1) q.1 / 2)
  have hcomm : inner ℝ q.1 p.1 = inner ℝ p.1 q.1 := real_inner_comm _ _
  have hnorm_add : ‖p.1 + q.1‖ ^ 2 = ‖p.1‖ ^ 2 + ‖q.1‖ ^ 2 + 2 * inner ℝ p.1 q.1 := by
    rw [← real_inner_self_eq_norm_sq (p.1 + q.1)]
    simp only [inner_add_left, inner_add_right]
    rw [real_inner_self_eq_norm_sq p.1, real_inner_self_eq_norm_sq q.1, hcomm]
    ring
  have hcross : Real.sqrt ((2 * inner ℝ p.1 q.1) ^ 2 + (2 * inner ℝ (rotate p.1) q.1) ^ 2) ≤
      2 * gauge p * gauge q := by
    have hb := bessel_rotate p.1 q.1
    have h1 : (2 * inner ℝ p.1 q.1) ^ 2 + (2 * inner ℝ (rotate p.1) q.1) ^ 2 ≤
        (2 * ‖p.1‖ * ‖q.1‖) ^ 2 := by
      calc (2 * inner ℝ p.1 q.1) ^ 2 + (2 * inner ℝ (rotate p.1) q.1) ^ 2
          = 4 * (inner ℝ p.1 q.1 ^ 2 + inner ℝ (rotate p.1) q.1 ^ 2) := by ring
        _ ≤ 4 * (‖p.1‖ ^ 2 * ‖q.1‖ ^ 2) := by linarith
        _ = (2 * ‖p.1‖ * ‖q.1‖) ^ 2 := by ring
    have h2 : Real.sqrt ((2 * inner ℝ p.1 q.1) ^ 2 + (2 * inner ℝ (rotate p.1) q.1) ^ 2) ≤
        2 * ‖p.1‖ * ‖q.1‖ := by
      calc Real.sqrt ((2 * inner ℝ p.1 q.1) ^ 2 + (2 * inner ℝ (rotate p.1) q.1) ^ 2)
          ≤ Real.sqrt ((2 * ‖p.1‖ * ‖q.1‖) ^ 2) := Real.sqrt_le_sqrt h1
        _ = 2 * ‖p.1‖ * ‖q.1‖ := Real.sqrt_sq (by positivity)
    have hmul : ‖p.1‖ * ‖q.1‖ ≤ gauge p * gauge q :=
      mul_le_mul (spatial_le_gauge p) (spatial_le_gauge q) (norm_nonneg q.1) (gauge_nonneg p)
    linarith
  have hsq : gauge r ^ 2 ≤ (gauge p + gauge q) ^ 2 := by
    calc gauge r ^ 2
        = Real.sqrt ((‖r.1‖ ^ 2) ^ 2 + (4 * r.2) ^ 2) := gauge_sq r
      _ = Real.sqrt (((‖p.1‖ ^ 2 + ‖q.1‖ ^ 2) + 2 * inner ℝ p.1 q.1) ^ 2 +
            ((4 * p.2 + 4 * q.2) + 2 * inner ℝ (rotate p.1) q.1) ^ 2) := by
          congr 1
          have hre : ‖r.1‖ ^ 2 = (‖p.1‖ ^ 2 + ‖q.1‖ ^ 2) + 2 * inner ℝ p.1 q.1 := by
            dsimp only [r]
            exact hnorm_add
          have him : 4 * r.2 = (4 * p.2 + 4 * q.2) + 2 * inner ℝ (rotate p.1) q.1 := by
            dsimp only [r]
            ring
          rw [hre, him]
      _ ≤ Real.sqrt ((‖p.1‖ ^ 2 + ‖q.1‖ ^ 2) ^ 2 + (4 * p.2 + 4 * q.2) ^ 2) +
            Real.sqrt ((2 * inner ℝ p.1 q.1) ^ 2 + (2 * inner ℝ (rotate p.1) q.1) ^ 2) :=
          sqrt_add_sq_le _ _ _ _
      _ ≤ (Real.sqrt ((‖p.1‖ ^ 2) ^ 2 + (4 * p.2) ^ 2) +
            Real.sqrt ((‖q.1‖ ^ 2) ^ 2 + (4 * q.2) ^ 2)) +
            2 * gauge p * gauge q :=
          add_le_add (sqrt_add_sq_le _ _ _ _) hcross
      _ = gauge p ^ 2 + gauge q ^ 2 + 2 * gauge p * gauge q := by
          rw [← gauge_sq p, ← gauge_sq q]
      _ = (gauge p + gauge q) ^ 2 := by ring
  calc gauge r
      = Real.sqrt (gauge r ^ 2) := (Real.sqrt_sq (gauge_nonneg r)).symm
    _ ≤ Real.sqrt ((gauge p + gauge q) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = gauge p + gauge q := Real.sqrt_sq (add_nonneg (gauge_nonneg p) (gauge_nonneg q))

theorem group_triangle (n : ℕ) (x y z : Point (n+n)) :
    gauge (groupDiff n x z) ≤ gauge (groupDiff n x y) + gauge (groupDiff n y z) := by
  let u := groupDiff n y z
  let v := groupDiff n x y
  have huv : groupDiff n x z = (u.1 + v.1, u.2 + v.2 + inner ℝ (rotate u.1) v.1 / 2) := by
    apply Prod.ext
    · dsimp only [u, v, groupDiff]
      abel
    · dsimp only [u, v, groupDiff]
      rw [rotate_sub, inner_sub_left, inner_sub_right, inner_sub_right, rotate_orthogonal]
      ring
  rw [huv, add_comm (gauge (groupDiff n x y)) (gauge (groupDiff n y z))]
  exact gauge_mul_le u v
end Parabolic
