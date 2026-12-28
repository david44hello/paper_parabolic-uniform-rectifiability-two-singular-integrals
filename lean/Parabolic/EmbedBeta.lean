-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Transfer
public import Parabolic.Normalize
public import Parabolic.Targets

@[expose] public section
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Parabolic

variable {d D k : ℕ}

/-- Pushing a spatial submodule forward along a linear isometry preserves its `finrank`. -/
theorem finrank_map_linearIsometry (L : Space d →ₗᵢ[ℝ] Space D)
    (V : Submodule ℝ (Space d)) :
    Module.finrank ℝ (V.map L.toLinearMap) = Module.finrank ℝ V :=
  (Submodule.equivMapOfInjective L.toLinearMap L.injective V).finrank_eq.symm

/-- Spatial distance is invariant under any spatial linear isometry `L`, with offset
mapped by `L`, direction submodule mapped by `L.toLinearMap`, and point mapped by
`linearChart L`. -/
theorem spatialDistance_linearChart (L : Space d →ₗᵢ[ℝ] Space D)
    (a : Space d) (V : Submodule ℝ (Space d)) (p : Point d) :
    spatialDistance (L a) (V.map L.toLinearMap) (linearChart L p) =
      spatialDistance a V p := by
  unfold spatialDistance linearChart
  dsimp only
  rw [← L.map_sub]
  have hmap : ((V.map L.toLinearMap : Submodule ℝ (Space D)) : Set (Space D)) =
      L '' (V : Set (Space d)) := by
    ext y
    simp
  rw [hmap]
  exact Metric.infDist_image L.isometry

/-- The adjoint of a spatial linear isometry is a left inverse on `Space d`. -/
@[simp] theorem linearIsometry_adjoint_apply (L : Space d →ₗᵢ[ℝ] Space D) (x : Space d) :
    LinearMap.adjoint L.toLinearMap (L x) = x :=
  LinearMap.congr_fun L.adjoint_comp_self' x

/-- The adjoint of a spatial linear isometry is norm-nonincreasing. -/
theorem norm_adjoint_linearIsometry_le (L : Space d →ₗᵢ[ℝ] Space D) (y : Space D) :
    ‖LinearMap.adjoint L.toLinearMap y‖ ≤ ‖y‖ := by
  let x := LinearMap.adjoint L.toLinearMap y
  by_cases hx : ‖x‖ = 0
  · change ‖x‖ ≤ ‖y‖
    rw [hx]
    exact norm_nonneg y
  · have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    have hsq : ‖x‖ * ‖x‖ ≤ ‖y‖ * ‖x‖ := by
      calc
        ‖x‖ * ‖x‖ = ‖x‖ ^ 2 := (sq ‖x‖).symm
        _ = inner ℝ x x := (real_inner_self_eq_norm_sq x).symm
        _ = inner ℝ y (L x) := LinearMap.adjoint_inner_left L.toLinearMap x y
        _ ≤ ‖y‖ * ‖L x‖ := real_inner_le_norm y (L x)
        _ = ‖y‖ * ‖x‖ := by rw [L.norm_map]
    exact le_of_mul_le_mul_right hsq hpos

/-- Pulling back a submodule by `L*` does not increase its `finrank`. -/
theorem finrank_map_adjoint_le (L : Space d →ₗᵢ[ℝ] Space D)
    (W : Submodule ℝ (Space D)) :
    Module.finrank ℝ (W.map (LinearMap.adjoint L.toLinearMap)) ≤ Module.finrank ℝ W :=
  Submodule.finrank_map_le (LinearMap.adjoint L.toLinearMap) W

/-- Pulling an ambient affine plane `(b, W)` in `Space D` back by the spatial adjoint
`L*` decreases or preserves spatial distances on `linearChart L`. -/
theorem spatialDistance_adjoint_le (L : Space d →ₗᵢ[ℝ] Space D)
    (b : Space D) (W : Submodule ℝ (Space D)) (p : Point d) :
    spatialDistance (LinearMap.adjoint L.toLinearMap b)
      (W.map (LinearMap.adjoint L.toLinearMap)) p ≤
      spatialDistance b W (linearChart L p) := by
  let Lstar := LinearMap.adjoint L.toLinearMap
  unfold spatialDistance linearChart
  dsimp only
  apply (Metric.le_infDist ⟨0, W.zero_mem⟩).mpr
  intro w hw
  have hmem : Lstar w ∈ (W.map Lstar : Set (Space d)) := ⟨w, hw, rfl⟩
  refine (Metric.infDist_le_dist_of_mem hmem).trans ?_
  rw [dist_eq_norm, dist_eq_norm]
  have heq : p.1 - Lstar b - Lstar w = Lstar (L p.1 - b - w) := by
    rw [map_sub, map_sub, linearIsometry_adjoint_apply]
  rw [heq]
  exact norm_adjoint_linearIsometry_le L (L p.1 - b - w)

/-- Enlarging the direction submodule decreases or preserves `spatialDistance`. -/
theorem spatialDistance_mono (a : Space d)
    {V₁ V₂ : Submodule ℝ (Space d)} (hV : V₁ ≤ V₂) (p : Point d) :
    spatialDistance a V₂ p ≤ spatialDistance a V₁ p :=
  Metric.infDist_le_infDist_of_subset hV ⟨0, V₁.zero_mem⟩

private theorem exists_le_submodule_finrank_add (V₀ : Submodule ℝ (Space d)) :
    ∀ n : ℕ, Module.finrank ℝ V₀ + n ≤ d →
      ∃ V : Submodule ℝ (Space d), V₀ ≤ V ∧
        Module.finrank ℝ V = Module.finrank ℝ V₀ + n
  | 0, _ => ⟨V₀, le_rfl, rfl⟩
  | n + 1, hn => by
    obtain ⟨U, hU, hdU⟩ := exists_le_submodule_finrank_add V₀ n (by omega)
    have hlt : Module.finrank ℝ U < Module.finrank ℝ (Space d) := by
      rw [finrank_euclideanSpace_fin]
      omega
    have hne : U ≠ ⊤ := by
      intro htop
      rw [htop, finrank_top] at hlt
      exact lt_irrefl _ hlt
    have hex : ∃ v : Space d, v ∉ U := by
      by_contra! hall
      exact hne (Submodule.eq_top_iff'.mpr hall)
    obtain ⟨v, hv⟩ := hex
    refine ⟨U ⊔ Submodule.span ℝ {v}, hU.trans le_sup_left, ?_⟩
    rw [Submodule.finrank_sup_span_singleton hv, hdU, add_assoc]

/-- Any submodule of `Space d` of `finrank` at most `k ≤ d` can be enlarged to a
submodule of `finrank` equal to `k`. -/
theorem exists_le_submodule_finrank_eq (hk : k ≤ d)
    (V₀ : Submodule ℝ (Space d)) (hV₀ : Module.finrank ℝ V₀ ≤ k) :
    ∃ V : Submodule ℝ (Space d), V₀ ≤ V ∧ Module.finrank ℝ V = k := by
  obtain ⟨V, hle, hdim⟩ :=
    exists_le_submodule_finrank_add V₀ (k - Module.finrank ℝ V₀) (by omega)
  exact ⟨V, hle, by omega⟩

/-- Enlarging a submodule of `Space d` of `finrank ≤ k` (with `k ≤ d`) to dimension `k`
preserves the spatial distance upper bound at every point. -/
theorem exists_enlarge_spatialDistance_le (hk : k ≤ d) (a : Space d)
    (V₀ : Submodule ℝ (Space d)) (hV₀ : Module.finrank ℝ V₀ ≤ k) :
    ∃ V : Submodule ℝ (Space d), V₀ ≤ V ∧ Module.finrank ℝ V = k ∧
      ∀ p : Point d, spatialDistance a V p ≤ spatialDistance a V₀ p := by
  obtain ⟨V, hle, hdim⟩ := exists_le_submodule_finrank_eq hk V₀ hV₀
  exact ⟨V, hle, hdim, spatialDistance_mono a hle⟩

/-- Given `k ≤ d` and any ambient affine plane `(b, W)` in `Space D` of dimension at
most `k`, pulling back by the adjoint `L*` and enlarging to dimension `k` yields an
affine `k`-plane `(a, V)` in `Space d` preserving the spatial distance inequality along
`linearChart L`. -/
theorem exists_spatialDistance_le_linearChart_of_le (L : Space d →ₗᵢ[ℝ] Space D)
    (hk : k ≤ d) (b : Space D) (W : Submodule ℝ (Space D))
    (hW : Module.finrank ℝ W ≤ k) :
    ∃ (a : Space d) (V : Submodule ℝ (Space d)), Module.finrank ℝ V = k ∧
      ∀ p : Point d, spatialDistance a V p ≤ spatialDistance b W (linearChart L p) := by
  let a := LinearMap.adjoint L.toLinearMap b
  let V₀ := W.map (LinearMap.adjoint L.toLinearMap)
  have hV₀ : Module.finrank ℝ V₀ ≤ k := (finrank_map_adjoint_le L W).trans hW
  obtain ⟨V, hle, hdim⟩ := exists_le_submodule_finrank_eq hk V₀ hV₀
  refine ⟨a, V, hdim, fun p => ?_⟩
  exact (spatialDistance_mono a hle p).trans (spatialDistance_adjoint_le L b W p)

/-- Given `k ≤ d` and any ambient affine `k`-plane `(b, W)` in `Space D`, pulling back
by the spatial adjoint `L*` and enlarging to dimension `k` yields an affine `k`-plane
`(a, V)` in `Space d` with smaller or equal spatial distance along `linearChart L`. -/
theorem exists_spatialDistance_le_linearChart (L : Space d →ₗᵢ[ℝ] Space D)
    (hk : k ≤ d) (b : Space D) (W : Submodule ℝ (Space D))
    (hW : Module.finrank ℝ W = k) :
    ∃ (a : Space d) (V : Submodule ℝ (Space d)), Module.finrank ℝ V = k ∧
      ∀ p : Point d, spatialDistance a V p ≤ spatialDistance b W (linearChart L p) :=
  exists_spatialDistance_le_linearChart_of_le L hk b W hW.le

/-- `linearChart L` is a Euclidean isometry from `Point d` to `Point D`. -/
theorem isometry_linearChart (L : Space d →ₗᵢ[ℝ] Space D) :
    Isometry (linearChart L) := by
  apply Isometry.of_dist_eq
  intro p q
  simp [linearChart, Prod.dist_eq, L.isometry.dist_eq]

/-- Pushing a measure forward by `linearChart L` maps its topological support onto the
image of its support. -/
theorem support_map_linearChart (L : Space d →ₗᵢ[ℝ] Space D)
    (μ : Measure (Point d)) :
    (μ.map (linearChart L)).support = linearChart L '' μ.support := by
  let χ := linearChart L
  have hi : Isometry χ := isometry_linearChart L
  have hemb : MeasurableEmbedding χ := hi.isClosedEmbedding.measurableEmbedding
  apply Subset.antisymm
  · intro y hy
    by_contra hnot
    have hcl : IsClosed (χ '' μ.support) :=
      hi.isClosedEmbedding.isClosedMap _ Measure.isClosed_support
    have hnhds : (χ '' μ.support)ᶜ ∈ nhds y := hcl.isOpen_compl.mem_nhds hnot
    have hpos := (Measure.mem_support_iff_forall _).mp hy _ hnhds
    rw [hemb.map_apply] at hpos
    have hsub : χ ⁻¹' (χ '' μ.support)ᶜ ⊆ μ.supportᶜ :=
      fun x hx h => hx (mem_image_of_mem χ h)
    exact (measure_mono_null hsub Measure.measure_compl_support).not_gt hpos
  · rintro _ ⟨x, hx, rfl⟩
    apply (Measure.mem_support_iff_forall _).mpr
    intro V hV
    rw [hemb.map_apply]
    exact (Measure.mem_support_iff_forall _).mp hx _
      (hi.continuous.continuousAt.preimage_mem_nhds hV)

theorem PlaneMap.below_map_linearChart_iff {δ : Diff D} {L : Space d →ₗᵢ[ℝ] Space D}
    (h : PlaneMap δ (linearChart L)) (μ : Measure (Point d)) (r : ℝ) :
    Below δ (μ.map (linearChart L)) r ↔ Below par μ r := by
  unfold Below
  rw [support_map_linearChart]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hlt⟩
    rw [h.distance] at hlt
    exact ⟨x, hx, y, hy, hlt⟩
  · rintro ⟨x, hx, y, hy, hlt⟩
    refine ⟨linearChart L x, mem_image_of_mem _ hx,
      linearChart L y, mem_image_of_mem _ hy, ?_⟩
    rwa [h.distance]

/-- Change of variables for lower Lebesgue integrals on balls under any `PlaneMap`. -/
theorem PlaneMap.setLIntegral_ball_map {δ : Diff D} {χ : Point d → Point D}
    (h : PlaneMap δ χ) (μ : Measure (Point d)) (p : Point d) (r : ℝ)
    (f : Point D → ℝ≥0∞) :
    (∫⁻ q in ball δ (χ p) r, f q ∂(μ.map χ)) =
      ∫⁻ q in ball par p r, f (χ q) ∂μ := by
  rw [h.embed.restrict_map, h.local_ball, h.embed.lintegral_map]

/-- Forward inequality for the pushed-forward `betaSq` infimum: intrinsic vertical
`k`-planes push forward to ambient competitors of the same dimension and spatial
distance. -/
theorem betaSq_map_linearChart_le {δ : Diff D} {L : Space d →ₗᵢ[ℝ] Space D}
    (h : PlaneMap δ (linearChart L)) (μ : Measure (Point d)) (s : ℝ) (k : ℕ)
    (p : Point d) (r : ℝ) :
    betaSq δ (μ.map (linearChart L)) s k (linearChart L p) r ≤
      betaSq par μ s k p r := by
  unfold betaSq
  refine le_iInf fun a => le_iInf fun V => le_iInf fun hV => ?_
  refine iInf_le_of_le (L a) <| iInf_le_of_le (V.map L.toLinearMap) <|
    iInf_le_of_le ((finrank_map_linearIsometry L V).trans hV) ?_
  rw [h.setLIntegral_ball_map]
  simp_rw [spatialDistance_linearChart]
  exact le_rfl

/-- Reverse inequality for the pushed-forward `betaSq` infimum when `k ≤ d`, deduced
from the ambient affine plane pullback lemma `exists_spatialDistance_le_linearChart`. -/
theorem le_betaSq_map_linearChart {δ : Diff D} {L : Space d →ₗᵢ[ℝ] Space D}
    (h : PlaneMap δ (linearChart L)) (hk : k ≤ d) (μ : Measure (Point d))
    (s : ℝ) (p : Point d) (r : ℝ) :
    betaSq par μ s k p r ≤
      betaSq δ (μ.map (linearChart L)) s k (linearChart L p) r := by
  unfold betaSq
  refine le_iInf fun b => le_iInf fun W => le_iInf fun hW => ?_
  obtain ⟨a, V, hV, hdist⟩ := exists_spatialDistance_le_linearChart L hk b W hW
  refine iInf_le_of_le a <| iInf_le_of_le V <| iInf_le_of_le hV ?_
  rw [h.setLIntegral_ball_map]
  refine mul_le_mul_of_nonneg_left (lintegral_mono fun q => ?_) zero_le
  apply ENNReal.ofReal_le_ofReal
  exact pow_le_pow_left₀ Metric.infDist_nonneg (hdist q) 2

/-- For `k ≤ d`, the ambient `betaSq` infimum of the pushed-forward measure along a
`PlaneMap` `linearChart L` equals the intrinsic parabolic `betaSq` infimum. -/
theorem betaSq_map_linearChart {δ : Diff D} {L : Space d →ₗᵢ[ℝ] Space D}
    (h : PlaneMap δ (linearChart L)) (hk : k ≤ d) (μ : Measure (Point d))
    (s : ℝ) (p : Point d) (r : ℝ) :
    betaSq δ (μ.map (linearChart L)) s k (linearChart L p) r =
      betaSq par μ s k p r :=
  le_antisymm (betaSq_map_linearChart_le h μ s k p r)
    (le_betaSq_map_linearChart h hk μ s p r)

end Parabolic
