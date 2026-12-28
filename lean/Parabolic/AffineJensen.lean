-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Definitions

@[expose] public section
open MeasureTheory Filter
noncomputable section
namespace Parabolic

/-- On the time-zero slice, the second difference identities at x, y and 0
give additivity after subtracting the value at zero. -/
theorem affine_of_second_diff {k : ℕ} {v : Point k → ℂ} (hc : Continuous v)
    (ht : ∀ p : Point k, ∀ t : ℝ, v (p + (0,t)) = v p)
    (hs : ∀ p : Point k, ∀ h : Space k, v (p + (h,0)) - 2 * v p + v (p - (h,0)) = 0) :
    ∃ (L : Space k →L[ℝ] ℂ) (a : ℂ), ∀ p, v p = L p.1 + a := by
  let w := fun x : Space k => v (x,0)
  have hw : Continuous w := hc.comp (continuous_id.prodMk continuous_const)
  have hdiff (x y : Space k) : w (x+y) - 2 * w x + w (x-y) = 0 := by
    have h := hs (x,0) y
    change v (x+y, (0:ℝ)+0) - 2 * v (x,0) + v (x-y, (0:ℝ)-0) = 0 at h
    simpa only [add_zero, sub_zero] using h
  have hadd (x y : Space k) :
      w (x+y) - w 0 = (w x - w 0) + (w y - w 0) := by
    have hyx := hdiff y x
    rw [add_comm y x] at hyx
    have hzero := hdiff 0 (x-y)
    rw [zero_add, zero_sub, neg_sub] at hzero
    linear_combination (hdiff x y + hyx - hzero) / 2
  let F : Space k →+ ℂ :=
    { toFun := fun x => w x - w 0
      map_zero' := sub_self _
      map_add' := hadd }
  have hF : Continuous F := hw.sub continuous_const
  refine ⟨F.toRealLinearMap hF,w 0,?_⟩
  rintro ⟨x,t⟩
  change v (x,t) = w x - w 0 + w 0
  rw [sub_add_cancel]
  have h := ht (x,0) t
  change v (x+0,(0:ℝ)+t) = v (x,0) at h
  simpa only [add_zero,zero_add] using h

/-- Taking the real part preserves the continuous spatial affine form. -/
theorem affine_re_of_second_diff {k : ℕ} {v : Point k → ℂ} (hc : Continuous v)
    (ht : ∀ p : Point k, ∀ t : ℝ, v (p + (0,t)) = v p)
    (hs : ∀ p : Point k, ∀ h : Space k, v (p + (h,0)) - 2 * v p + v (p - (h,0)) = 0) :
    ∃ (L : Space k →L[ℝ] ℝ) (a : ℝ), ∀ p, (v p).re = L p.1 + a := by
  obtain ⟨L,a,he⟩ := affine_of_second_diff hc ht hs
  refine ⟨Complex.reCLM.comp L,a.re,fun p => ?_⟩
  rw [he, Complex.add_re]
  rfl

/-- The same second difference criterion for a real-valued representative. -/
theorem real_affine_of_second_diff {k : ℕ} {v : Point k → ℝ} (hc : Continuous v)
    (ht : ∀ p : Point k, ∀ t : ℝ, v (p + (0,t)) = v p)
    (hs : ∀ p : Point k, ∀ h : Space k, v (p + (h,0)) - 2 * v p + v (p - (h,0)) = 0) :
    ∃ (L : Space k →L[ℝ] ℝ) (a : ℝ), ∀ p, v p = L p.1 + a := by
  refine affine_re_of_second_diff (v := fun p => (v p : ℂ))
    (Complex.continuous_ofReal.comp hc) (fun p t => congrArg Complex.ofReal (ht p t)) ?_
  intro p h
  simpa using congrArg Complex.ofReal (hs p h)

variable {k : ℕ} {μ : Measure (Point k)} {u : Point k → ℝ} {v : Point k → ℂ}

/-- Transfer the spatial affine conclusion from the real part of a continuous
representative to an a.e. equal real function, for any measure. -/
theorem ae_affine_of_re_second_diff (hc : Continuous v)
    (ht : ∀ p : Point k, ∀ t : ℝ, v (p + (0,t)) = v p)
    (hs : ∀ p : Point k, ∀ h : Space k, v (p + (h,0)) - 2 * v p + v (p - (h,0)) = 0)
    (hu : u =ᵐ[μ] fun p => (v p).re) :
    ∃ (L : Space k →L[ℝ] ℝ) (a : ℝ), u =ᵐ[μ] fun p => L p.1 + a := by
  obtain ⟨L,a,he⟩ := affine_re_of_second_diff hc ht hs
  exact ⟨L,a,hu.trans (Eventually.of_forall he)⟩

/-- A real function with a continuous complex representative satisfying
the identities agrees a.e. with a real continuous spatial affine function. -/
theorem ae_affine_of_second_diff (hc : Continuous v)
    (ht : ∀ p : Point k, ∀ t : ℝ, v (p + (0,t)) = v p)
    (hs : ∀ p : Point k, ∀ h : Space k, v (p + (h,0)) - 2 * v p + v (p - (h,0)) = 0)
    (hu : (fun p => (u p : ℂ)) =ᵐ[μ] v) :
    ∃ (L : Space k →L[ℝ] ℝ) (a : ℝ), u =ᵐ[μ] fun p => L p.1 + a := by
  apply ae_affine_of_re_second_diff hc ht hs
  filter_upwards [hu] with p hp
  exact congrArg Complex.re hp

end Parabolic
