-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Definitions

@[expose] public section
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Parabolic
variable {d : ℕ}

/-- Both truncation endpoints and the operator norm are preserved when the
measure is restricted to a measurable set. -/
theorem Annular.restrict {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {δ : Diff d} {μ : Measure (Point d)} {K : Point d → F} {M : ℝ}
    (h : Annular δ μ K M) {S : Set (Point d)} (hS : MeasurableSet S) :
    Annular δ (μ.restrict S) K M := by
  intro a b ha hab f hf
  obtain ⟨hc,hm,hu⟩ := h a b ha hab (S.indicator f)
    ((memLp_indicator_iff_restrict hS.nullMeasurableSet).mpr hf)
  have he (p : Point d) : (fun q => S.indicator f q • K (δ p q)) =
      S.indicator (fun q => f q • K (δ p q)) := by
    ext q
    by_cases hq : q ∈ S <;> simp [hq]
  have ht : integralOn δ (μ.restrict S) K f (Ioo a b) =
      integralOn δ μ K (S.indicator f) (Ioo a b) := by
    funext p
    unfold integralOn
    rw [he p, integral_indicator hS, Measure.restrict_comm hS]
  rw [ht]
  refine ⟨?_, hm.restrict S, ?_⟩
  · filter_upwards [ae_restrict_of_ae hc] with p hp
    rw [IntegrableOn, he p, integrable_indicator_iff hS, IntegrableOn,
      Measure.restrict_comm hS] at hp
    exact hp
  · rw [eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet] at hu
    exact (eLpNorm_restrict_le _ _ _ _).trans hu
end Parabolic
