-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeatMeridian

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

open scoped ContDiff
namespace Meridian

/-- Half of the time integral on a unit spatial ray, split at time one.
The second term uses reciprocal square-root time. -/
def mass (k : ℕ) (g f : ℝ → ℝ) : ℝ :=
  (∫ u in (0:ℝ)..1, g u) + 2 * ∫ v in (0:ℝ)..1, v^k * f (v^2)

theorem mass_A_pos (k : ℕ) (s : ℝ) : 0 < mass k (A s) (a s) := by
  have hp (t) : 0 < A s t := by unfold A; positivity
  have hi := intervalIntegral.integral_pos zero_lt_one (contDiff_A s).continuous.continuousOn
    (fun u _ => (hp u).le) ⟨1,right_mem_Icc.mpr zero_le_one,hp 1⟩
  refine add_pos_of_pos_of_nonneg hi (mul_nonneg zero_le_two ?_)
  refine intervalIntegral.integral_nonneg zero_le_one ?_
  intro v hv
  apply mul_nonneg (pow_nonneg hv.1 k)
  unfold a
  positivity

theorem mass_sub (k : ℕ) {g f G F : ℝ → ℝ} (hg : Continuous g)
    (hf : Continuous f) (hG : Continuous G) (hF : Continuous F) (c : ℝ) :
    mass k (fun u => g u - c * G u) (fun y => f y - c * F y) =
      mass k g f - c * mass k G F := by
  have ht (v : ℝ) : v^k * (f (v^2) - c * F (v^2)) =
      v^k * f (v^2) - c * (v^k * F (v^2)) := by ring
  have hi (p : ℝ → ℝ) (h : Continuous p) :
      Continuous (fun v : ℝ => v^k * p (v^2)) := by fun_prop
  unfold mass
  simp_rw [ht]
  rw [intervalIntegral.integral_sub (hg.intervalIntegrable _ _)
      ((show Continuous (fun v => c * G v) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_sub ((hi _ hf).intervalIntegrable _ _)
      ((show Continuous (fun v : ℝ => c * (v^k * F (v^2))) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  ring

def coefficient (k : ℕ) (s : ℝ) := mass k (H s) h / mass k (A s) (a s)

theorem balanced (k : ℕ) (s : ℝ) :
    mass k (fun u => H s u - coefficient k s * A s u)
      (fun y => h y - coefficient k s * a s y) = 0 := by
  rw [mass_sub k (contDiff_H s).continuous contDiff_h.continuous
    (contDiff_A s).continuous (contDiff_a s).continuous, coefficient,
    div_mul_cancel₀ _ (mass_A_pos k s).ne', sub_self]

end Meridian

end Parabolic
