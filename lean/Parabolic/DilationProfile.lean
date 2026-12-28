-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Definitions

@[expose] public section
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Parabolic
variable {d : ℕ}

def profile {k : ℕ} (L : Space k →ₗᵢ[ℝ] Space d) (H : Point d → ℝ) (b : Space d) :=
  ∫ v : Space k, ∫ t : ℝ, H (b + L v,t)

theorem profile_scale {k : ℕ} (L : Space k →ₗᵢ[ℝ] Space d)
    (H : Point d → ℝ) {a : ℝ} (ha : 0 < a) (b : Space d) :
    profile L (fun z => H (scale a z)) b =
      (a^(k+2))⁻¹ * profile L H (a • b) := by
  have ht : ∀ v : Space k,
      (∫ t : ℝ, H (scale a (b + L v, t))) =
        (a ^ 2)⁻¹ * ∫ t : ℝ, H (a • b + L (a • v), t) := by
    intro v
    have hfun : (fun t : ℝ => H (scale a (b + L v, t))) =
        (fun t : ℝ => (fun s : ℝ => H (a • b + L (a • v), s)) ((a ^ 2) • t)) := by
      ext t
      show H (a • (b + L v), a ^ 2 * t) = H (a • b + L (a • v), (a ^ 2) • t)
      rw [smul_add, L.map_smul, smul_eq_mul]
    rw [hfun]
    refine (Measure.integral_comp_smul (volume : Measure ℝ)
      (fun s : ℝ => H (a • b + L (a • v), s)) (a ^ 2)).trans ?_
    rw [Module.finrank_self, pow_one, smul_eq_mul,
      abs_of_nonneg (inv_nonneg.mpr (pow_nonneg ha.le 2))]
  have hv :
      (∫ v : Space k, ∫ t : ℝ, H (a • b + L (a • v), t)) =
        (a ^ k)⁻¹ * ∫ v : Space k, ∫ t : ℝ, H (a • b + L v, t) := by
    refine (Measure.integral_comp_smul (volume : Measure (Space k))
      (fun w : Space k => ∫ t : ℝ, H (a • b + L w, t)) a).trans ?_
    have hdim : Module.finrank ℝ (Space k) = k := finrank_euclideanSpace_fin
    rw [hdim, smul_eq_mul, abs_of_nonneg (inv_nonneg.mpr (pow_nonneg ha.le k))]
  show (∫ v : Space k, ∫ t : ℝ, H (scale a (b + L v, t))) =
    (a ^ (k + 2))⁻¹ * ∫ v : Space k, ∫ t : ℝ, H (a • b + L v, t)
  rw [funext ht, integral_const_mul, hv, pow_add, mul_inv_rev, mul_assoc]

theorem profile_first_variation {J : Space d → ℝ} {a : ℝ} (ha : 0 < a)
    (h : DifferentiableAt ℝ J 0) :
    HasFDerivAt (fun b : Space d => J b - a⁻¹ * J (a • b)) (0 : Space d →L[ℝ] ℝ) 0 := by
  have hid :
      HasFDerivAt (id : Space d → Space d)
        (ContinuousLinearMap.id ℝ (Space d)) 0 :=
    hasFDerivAt_id 0
  have hS :
      HasFDerivAt (fun b : Space d => a • b)
        (a • ContinuousLinearMap.id ℝ (Space d)) 0 :=
    hid.const_smul a
  have hJ0 : HasFDerivAt J (fderiv ℝ J 0) (a • (0 : Space d)) := by
    rw [smul_zero]
    exact h.hasFDerivAt
  have hcomp :
      HasFDerivAt (fun b : Space d => J (a • b))
        ((fderiv ℝ J 0).comp (a • ContinuousLinearMap.id ℝ (Space d))) 0 :=
    HasFDerivAt.comp (0 : Space d) hJ0 hS
  have hscaled :
      HasFDerivAt (fun b : Space d => a⁻¹ * J (a • b))
        (a⁻¹ • ((fderiv ℝ J 0).comp (a • ContinuousLinearMap.id ℝ (Space d)))) 0 :=
    hcomp.const_mul a⁻¹
  have hsub :
      HasFDerivAt (fun b : Space d => J b - a⁻¹ * J (a • b))
        (fderiv ℝ J 0 -
          a⁻¹ • ((fderiv ℝ J 0).comp (a • ContinuousLinearMap.id ℝ (Space d)))) 0 :=
    h.hasFDerivAt.sub hscaled
  have hderiv :
      fderiv ℝ J 0 -
        a⁻¹ • ((fderiv ℝ J 0).comp (a • ContinuousLinearMap.id ℝ (Space d))) =
        (0 : Space d →L[ℝ] ℝ) := by
    refine ContinuousLinearMap.ext fun v => ?_
    show fderiv ℝ J 0 v - a⁻¹ • (fderiv ℝ J 0 (a • v)) = 0
    rw [(fderiv ℝ J 0).map_smul, smul_smul, inv_mul_cancel₀ ha.ne', one_smul, sub_self]
  rw [hderiv] at hsub
  exact hsub

/-- The profile of a dilation difference on a k-plane times the time line.
Both restricted kernels are integrable on the plane. -/
theorem profile_difference {k : ℕ} (L : Space k →ₗᵢ[ℝ] Space d)
    (H : Point d → ℝ) {a : ℝ} (ha : 0 < a) (b : Space d)
    (hi : Integrable (fun z : Point k => H (b + L z.1,z.2)) (volume.prod volume))
    (hj : Integrable (fun z : Point k => H (scale a (b + L z.1,z.2))) (volume.prod volume)) :
    profile L (fun z => H z - a^(k+1) * H (scale a z)) b =
      profile L H b - a⁻¹ * profile L H (a • b) := by
  have hsum := hi.sub (hj.const_mul (a^(k+1)))
  have he : profile L (fun z => H z - a^(k+1) * H (scale a z)) b =
      profile L H b - a^(k+1) * profile L (fun z => H (scale a z)) b := by
    let f := fun z : Point k => H (b + L z.1,z.2)
    let g := fun z : Point k => H (scale a (b + L z.1,z.2))
    have h := integral_sub hi (hj.const_mul (a^(k+1)))
    rw [integral_const_mul, integral_prod _ hi, integral_prod _ hj] at h
    exact (integral_prod _ hsum).symm.trans h
  rw [he, profile_scale L H ha, show k+2 = (k+1)+1 from rfl,
    pow_succ a (k+1), mul_inv_rev]
  field_simp

end Parabolic
