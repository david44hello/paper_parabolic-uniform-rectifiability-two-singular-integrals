-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddAlgebra
public import Parabolic.OddDescent
public import Parabolic.Partition
public import Parabolic.GroupNet

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

namespace Odd
variable {d k : ℕ} {r R B C : ℝ} {g f : Point d → ℝ}

/-- Size, first difference and mixed difference at a fixed parabolic scale. -/
structure Test (r B : ℝ) (g : Point d → ℝ) : Prop where
  size : ∀ x, |g x| ≤ B
  lip : ∀ x y, |g x - g y| ≤ B / r * gauge (par x y)
  mixed : ∀ x y z, |(g x - g (x-z)) - (g y - g (y-z))| ≤
    B / r^2 * gauge (par x y) * gauge z

theorem Test.mono (h : Test R B g) (hr : 0 < r) (hle : r ≤ R) (hB : 0 ≤ B) (hC : B ≤ C) :
    Test r C g := by
  refine ⟨fun x => (h.size x).trans hC,?_,?_⟩
  · intro x y
    exact (h.lip x y).trans (mul_le_mul_of_nonneg_right
      (div_le_div₀ (hB.trans hC) hC hr hle) (gauge_nonneg _))
  · intro x y z
    exact (h.mixed x y z).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div₀ (hB.trans hC) hC (sq_pos_of_pos hr) (pow_le_pow_left₀ hr.le hle 2))
      (gauge_nonneg _)) (gauge_nonneg _))

theorem Test.continuous (h : Test r B g) : Continuous g :=
  NetPartition.continuous_of_gauge_lip par_homogeneous h.lip

theorem Test.lip_shift (h : Test r B g) (x z : Point d) :
    |g x - g (x-z)| ≤ B / r * gauge z := by
  simpa only [par, sub_sub_cancel] using h.lip x (x-z)

theorem Test.mul (hf : Test r B f) (hg : Test r C g)
    (hr : 0 < r) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    Test r (4 * B * C) (fun x => f x * g x) := by
  constructor
  · intro x
    rw [abs_mul]
    exact (mul_le_mul (hf.size x) (hg.size x) (abs_nonneg _) hB).trans
      (by nlinarith [mul_nonneg hB hC])
  · intro x y
    have hd := gauge_nonneg (par x y)
    refine (NetPartition.mul_diff (hf.size x) (hg.size y) (hf.lip x y) (hg.lip x y)).trans ?_
    have hn : 0 ≤ B*C/r*gauge (par x y) := by positivity
    simp only [div_eq_mul_inv] at hn ⊢
    linarith only [hn]
  intro x y z
  let D := gauge (par x y)
  let E := gauge z
  have hd : 0 ≤ D := gauge_nonneg _
  have he : 0 ≤ E := gauge_nonneg _
  have h₁ : |g (x-z)-g (y-z)| ≤ C/r * D := by
    simpa only [par, sub_sub_sub_cancel_right, D] using hg.lip (x-z) (y-z)
  have h₂ := NetPartition.mul_diff (hf.size x) (hg.lip_shift y z)
    (hf.lip x y) (hg.mixed x y z)
  have h₃ := NetPartition.mul_diff (hf.lip_shift x z) (hg.size (y-z))
    (hf.mixed x y z) h₁
  rw [show f x*g x - f (x-z)*g (x-z) - (f y*g y - f (y-z)*g (y-z)) =
    (f x*(g x-g (x-z)) - f y*(g y-g (y-z))) +
    ((f x-f (x-z))*g (x-z) - (f y-f (y-z))*g (y-z)) by ring]
  refine (abs_add_le _ _).trans ((add_le_add h₂ h₃).trans_eq ?_)
  unfold D
  field_simp
  ring

end Odd

end Parabolic
