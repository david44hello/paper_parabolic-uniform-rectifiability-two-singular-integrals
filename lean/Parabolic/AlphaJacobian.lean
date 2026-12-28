-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Definitions

@[expose] public section
open MeasureTheory
noncomputable section
namespace Parabolic

theorem projected_volume {k d : ℕ} (T : Space k →ₗ[ℝ] Space d)
    (hT : Function.Injective T) :
    ∃ L : Space k →ₗᵢ[ℝ] Space d, ∃ c : ℝ, 0 < c ∧
      ∀ (a : Space d) (b : Space k → ℝ) (f : Point d → ℝ),
        (∫ v : Space k, ∫ t : ℝ, f (a + T v, t + b v)) =
          c * ∫ v : Space k, ∫ t : ℝ, f (a + L v, t) := by
  let V := LinearMap.range T
  have hdim : Module.finrank ℝ V = k :=
    (LinearMap.finrank_range_of_inj hT).trans finrank_euclideanSpace_fin
  obtain ⟨e⟩ : Nonempty (Space k ≃ₗᵢ[ℝ] V) := by
    rw [← hdim]
    exact ⟨(stdOrthonormalBasis ℝ V).repr.symm⟩
  let L : Space k →ₗᵢ[ℝ] Space d := V.subtypeₗᵢ.comp e.toLinearIsometry
  let S : Space k ≃ₗ[ℝ] V := LinearEquiv.ofInjective T hT
  let A : Space k ≃ₗ[ℝ] Space k := S.trans e.symm.toLinearEquiv
  have hA (v : Space k) : L (A.toLinearMap v) = T v :=
    congrArg (fun w : V => w.val) (e.apply_symm_apply (S v))
  have hdet : LinearMap.det A.toLinearMap ≠ 0 :=
    by rw [← LinearEquiv.coe_det]; exact Units.ne_zero (LinearEquiv.det A)
  refine ⟨L, |(LinearMap.det A.toLinearMap)⁻¹|,
    abs_pos.mpr (inv_ne_zero hdet), ?_⟩
  intro a b f
  let F : Space k → ℝ := fun w => ∫ t : ℝ, f (a + L w, t)
  have hf (v : Space k) :
      (∫ t : ℝ, f (a + T v, t + b v)) = F (A.toLinearMap v) := by
    unfold F
    rw [hA]
    exact integral_add_right_eq_self (fun t : ℝ => f (a + T v, t)) (b v)
  rw [funext hf]
  change (∫ v : Space k, F (A.toLinearMap v)) =
    |(LinearMap.det A.toLinearMap)⁻¹| • ∫ v : Space k, F v
  calc
      _ = ∫ w, F w ∂Measure.map A.toLinearMap volume :=
        (integral_map_equiv
          A.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv F).symm
      _ = _ := by
        rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ hdet,
          integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _)]

end Parabolic
