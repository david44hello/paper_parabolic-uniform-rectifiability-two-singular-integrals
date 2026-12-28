-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Definitions

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

/-- Sum the one-sided distance comparison through a family of scales. -/
theorem height_telescope {f : ℕ → ℝ} {A D : ℝ} (hA : 0 ≤ A) (hD : 1 < D)
    (n : ℕ) (hstep : ∀ i < n, f i ≤ f (i+1) + A * D ^ i) :
    f 0 ≤ f n + A * D ^ n / (D-1) := by
  have hd : 0 < D-1 := sub_pos.mpr hD
  induction n with
  | zero =>
    rw [pow_zero,mul_one]
    exact le_add_of_nonneg_right (div_nonneg hA hd.le)
  | succ n ih =>
    refine (ih fun i hi => hstep i (Nat.lt_succ_of_lt hi)).trans ?_
    refine (add_le_add (hstep n (Nat.lt_succ_self n)) le_rfl).trans_eq ?_
    rw [pow_succ]
    field_simp
    ring

theorem exists_dyadic_ceiling {R : ℝ} (hR : 1 ≤ R) :
    ∃ n : ℕ, R ≤ (2 : ℝ)^n ∧ (2 : ℝ)^n ≤ 2 * R := by
  have hex : ∃ n : ℕ, R ≤ (2:ℝ)^n := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt R (by norm_num : (1:ℝ) < 2)
    exact ⟨n,hn.le⟩
  refine ⟨Nat.find hex,Nat.find_spec hex,?_⟩
  cases he : Nat.find hex with
  | zero => rw [pow_zero]; linarith
  | succ n =>
    have h := not_le.mp (Nat.find_min hex (show n < Nat.find hex by omega))
    rw [pow_succ]; linarith

/-- Each step grows as the fourth root of the current scale. -/
theorem quarter_dyadic (n : ℕ) : ((2:ℝ)^n)^(1/4:ℝ) = ((2:ℝ)^(1/4:ℝ))^n := by
  rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),mul_comm,
    Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast]

theorem quarter_sq {r : ℝ} (hr : 0 < r) : (r^(1/4:ℝ))^2 = r^(1/2:ℝ) := by
  rw [← Real.rpow_two,← Real.rpow_mul hr.le]
  norm_num

/-- Both least-squares errors at scales r and 2r are bounded by one
common error expressed in units of the smaller moment. -/
theorem dyadic_moment_conversion {B δ r s : ℝ}
    (hB : 0 < B) (hδ : 0 < δ) (hr : 0 < r) (hs : 0 < s) :
    let ε := Real.sqrt (B * (2:ℝ)^(s+2+1/2)) * δ * r^(1/4:ℝ)
    B * δ^2 * r^(s+2+1/2) ≤ ε^2 * r^(s+2) ∧
    B * δ^2 * (2*r)^(s+2+1/2) = ε^2 * r^(s+2) := by
  intro ε
  have he : B * δ^2 * (2*r)^(s+2+1/2) = ε^2 * r^(s+2) := by
    unfold ε
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),quarter_sq hr,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le,
      Real.rpow_add hr (s+2) (1/2)]
    ring
  refine ⟨le_trans ?_ he.le,he⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.le (by linarith) (by positivity))
    (by positivity)

end Parabolic
