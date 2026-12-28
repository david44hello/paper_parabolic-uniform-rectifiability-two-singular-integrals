-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.MeridianCancel
public import Parabolic.MeridianPrimitive
public import Parabolic.MeridianLift

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

open scoped ContDiff
namespace Meridian
variable {d : ℕ}

/-- Subtract the spatial component of the horizontal Riesz kernel with
matching time integral. The remaining primitive is odd on each time fiber. -/
theorem even_primitive (k : ℕ) (i : Fin d) :
    let s := (k:ℝ)+2
    let c := coefficient k s
    ∃ F : Point d → ℝ, (∀ z, z ≠ 0 → ContDiffAt ℝ ∞ F z) ∧
      (∀ r : ℝ, 0 < r → ∀ z, F (scale r z) = r^(2-s) * F z) ∧
      (∀ x t, F (x,-t) = -F (x,t)) ∧ (∀ z, F (-z) = F z) ∧
      (∀ x t, (x,t) ≠ (0 : Point d) → HasDerivAt (fun u => F (x,u))
        (evenHeat s (x,t) i - c * caoA s (x,t) i) t) := by
  intro s c
  let g := fun u => H s u - c * A s u
  let f := fun y => h y - c * a s y
  have hg : ContDiff ℝ ∞ g := (contDiff_H s).sub (contDiff_const.mul (contDiff_A s))
  have hf : ContDiff ℝ ∞ f := contDiff_h.sub (contDiff_const.mul (contDiff_a s))
  have hsym (t) : g (-t) = g t := by unfold g; rw [even_H s t,even_A s t]
  have hs : s+1 = (k:ℝ)+3 := by unfold s; ring
  have hpos (t : ℝ) (ht : 0 < t) : g t = t ^ (-((k:ℝ)+3)/2) * f (1/t) := by
    unfold g f
    rw [H_eq_h s ht, A_eq_a s ht, hs]
    ring
  obtain ⟨P,hP,hD,hO,hT⟩ := exists_primitive hg hf hsym hpos (balanced k s)
  refine ⟨liftP k P i, smooth_lift k i hP hf hO (fun _ _ hx hr => primitive_rescale hT hx hr),
    lift_scale k P i, time_odd k i hO, lift_inversion k i hO, ?_⟩
  intro x t _
  by_cases hx : x = 0
  · subst x
    simpa [liftP,evenHeat,caoA] using hasDerivAt_const t (0:ℝ)
  rw [evenHeat_eq_H s i hx, caoA_eq_A s i hx, hs]
  exact (lift_deriv k i hD hx t).congr_deriv (by unfold g; ring)

end Meridian

end Parabolic
