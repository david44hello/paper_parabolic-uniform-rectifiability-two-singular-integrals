-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Definitions

@[expose] public section
open MeasureTheory Set
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ : Measure (Point d)}

/-- The time marginal is regular on the entire axis. For compact time sets,
the inverse image on the support is contained in a compact vertical segment. -/
theorem axis_time_regular (hμ : μ.Regular) (haxis : ∀ x ∈ μ.support, x.1 = 0) :
    (μ.map Prod.snd).Regular := by
  have : IsFiniteMeasureOnCompacts (μ.map Prod.snd) := by
    constructor
    intro K hK
    rw [Measure.map_apply measurable_snd hK.measurableSet]
    have hc : IsCompact (({0} : Set (Space d)) ×ˢ K) := isCompact_singleton.prod hK
    refine (measure_mono_ae ?_).trans_lt hc.measure_lt_top
    filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
    exact fun h => ⟨haxis x hx,h⟩
  infer_instance

/-- In spatial dimension zero the plane volume is the unit mass at zero. -/
theorem productModel_axis (L : Space 0 →ₗᵢ[ℝ] Space d) (γ : Measure ℝ) [SFinite γ] :
    productModel par 0 L γ = γ.map (Prod.mk (0 : Space d)) := by
  have hm : Measurable (fun z : Point 0 => (L z.1, z.2)) :=
    (L.continuous.comp continuous_fst).measurable.prodMk measurable_snd
  simp only [productModel, par, neg_zero, sub_zero]
  rw [volume_euclideanSpace_eq_dirac (Fin 0), Measure.dirac_prod,
    Measure.map_map hm measurable_prodMk_left]
  simp [Function.comp_def]

/-- A measure supported on the time axis is globally the product model
whose time factor is its own time marginal. -/
theorem axis_model_global (hμ : μ.Regular) (haxis : ∀ x ∈ μ.support, x.1 = 0)
    (L : Space 0 →ₗᵢ[ℝ] Space d) :
    μ = productModel par 0 L (μ.map Prod.snd) := by
  have := axis_time_regular hμ haxis
  rw [productModel_axis, Measure.map_map measurable_prodMk_left measurable_snd]
  refine (Measure.map_id (μ := μ)).symm.trans (Measure.map_congr ?_)
  filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
  exact Prod.ext (haxis x hx) rfl

theorem axis_product_local (hμ : μ.Regular) (hz : 0 ∈ μ.support)
    (haxis : ∀ x ∈ μ.support, x.1 = 0) (L : Space 0 →ₗᵢ[ℝ] Space d) :
    ∃ γ : Measure ℝ, γ.Regular ∧ γ ≠ 0 ∧ μ.restrict (ball par 0 4) =
      (productModel par 0 L γ).restrict (ball par 0 4) := by
  refine ⟨μ.map Prod.snd, axis_time_regular hμ haxis, ?_, ?_⟩
  · exact (Measure.map_ne_zero_iff measurable_snd.aemeasurable).mpr
      (Measure.nonempty_support_iff.mp ⟨0,hz⟩)
  · exact congrArg (fun ν : Measure (Point d) => ν.restrict (ball par 0 4))
      (axis_model_global hμ haxis L)

end Parabolic
