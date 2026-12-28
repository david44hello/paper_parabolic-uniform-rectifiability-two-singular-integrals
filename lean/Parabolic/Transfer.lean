-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.LocalProduct
public import Parabolic.ProductCoordinates
public import Parabolic.GroupTriangle

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic
variable {j d : ℕ} {δ : Diff d} {μ : Measure (Point d)} {s C R a M : ℝ}

/-- A measurable embedding preserving the two quantities appearing in the
truncated scalar integral. It need only preserve differences on its own domain. -/
structure PlaneMap (δ : Diff d) (χ : Point j → Point d) : Prop where
  embed : MeasurableEmbedding χ
  distance : ∀ x y, gauge (δ (χ x) (χ y)) = gauge (par x y)
  kernel : ∀ s x y, scalar s (δ (χ x) (χ y)) = scalar s (par x y)

theorem linearChart_plane {L : Space j →ₗᵢ[ℝ] Space d}
    (hd : ∀ p q, δ (linearChart L p) (linearChart L q) = linearChart L (par p q)) :
    PlaneMap δ (linearChart L) := by
  have hi : Isometry (linearChart L) := by
    apply Isometry.of_dist_eq
    intro p q
    simp [linearChart, Prod.dist_eq, L.isometry.dist_eq]
  refine ⟨hi.isClosedEmbedding.measurableEmbedding,?_,?_⟩
  · intro x y
    rw [hd]
    simp only [gauge, linearChart, L.norm_map]
  · intro s x y
    rw [hd]
    simp only [scalar, gauge, linearChart, L.norm_map]

theorem par_linearChart (L : Space j →ₗᵢ[ℝ] Space d) :
    PlaneMap par (linearChart L) :=
  linearChart_plane fun p q => by simp [linearChart, par, map_sub, Prod.mk_sub_mk]

theorem group_linearChart {n : ℕ} {L : Space j →ₗᵢ[ℝ] Space (n+n)}
    (hL : Isotropic (groupDiff n) L) : PlaneMap (groupDiff n) (linearChart L) := by
  apply linearChart_plane
  intro p q
  have he := hL p.1 q.1
  simp only [groupDiff] at he
  apply Prod.ext
  · simp [linearChart, par, groupDiff]
  · simp only [linearChart, groupDiff, par, Prod.snd_sub]
    linarith

variable {χ : Point j → Point d} {γ : Measure ℝ} [IsLocallyFiniteMeasure γ]

/-- Pull the indicator test back from the image cylinder. This keeps the strict
cutoffs intact, even if the measure assigns positive mass to their boundaries. -/
theorem PlaneMap.pull_test (h : PlaneMap δ χ) (hδ : Homogeneous δ)
    (p : Point j) (ν : Measure (Point j)) (B : Set (Point j)) (hB : MeasurableSet B)
    (he : μ.restrict (χ '' B) = (ν.map χ).restrict (χ '' B))
    (hint : IntegrableOn (fun q => (χ '' B).indicator (fun _ => (1:ℝ)) q •
      scalar s (δ (χ p) q)) {q | gauge (δ (χ p) q) ∈ Ioo a M} μ) :
    IntegrableOn (fun q => B.indicator (fun _ => (1:ℝ)) q • scalar s (par p q))
        {q | gauge (par p q) ∈ Ioo a M} ν ∧
    integralOn δ μ (scalar s) ((χ '' B).indicator fun _ => 1) (Ioo a M) (χ p) =
      integralOn par ν (scalar s) (B.indicator fun _ => 1) (Ioo a M) p := by
  let S := {q | gauge (δ (χ p) q) ∈ Ioo a M}
  let T := {q | gauge (par p q) ∈ Ioo a M}
  have him := h.embed.measurableSet_image' hB
  have hS : MeasurableSet S := measurableSet_gauge_mem hδ.continuous.measurable measurableSet_Ioo _
  have hT : MeasurableSet T := measurableSet_gauge_mem measurable_uncurry_par measurableSet_Ioo _
  have hpre : χ ⁻¹' S = T := by
    ext q
    change gauge (δ (χ p) (χ q)) ∈ Ioo a M ↔ gauge (par p q) ∈ Ioo a M
    rw [h.distance]
  have eq : (μ.restrict S).restrict (χ '' B) = ((ν.restrict T).restrict B).map χ := by
    rw [Measure.restrict_restrict him, inter_comm, ← Measure.restrict_restrict hS, he,
      Measure.restrict_map h.embed.measurable him, Measure.restrict_map h.embed.measurable hS,
      Set.preimage_image_eq _ h.embed.injective, hpre, Measure.restrict_restrict hT,
      Measure.restrict_restrict hB, inter_comm]
  let F := fun q => scalar s (δ (χ p) q)
  have e₁ : (fun q => (χ '' B).indicator (fun _ => (1:ℝ)) q • scalar s (δ (χ p) q)) =
      (χ '' B).indicator F := by
    ext q
    by_cases hq : q ∈ χ '' B <;> simp [hq,F]
  have e₂ : (fun q => B.indicator (fun _ => (1:ℝ)) q • scalar s (par p q)) =
      B.indicator (F ∘ χ) := by
    ext q
    by_cases hq : q ∈ B <;> simp [hq,F,h.kernel]
  constructor
  · rw [e₁, IntegrableOn, integrable_indicator_iff him, IntegrableOn, eq,
        h.embed.integrable_map_iff] at hint
    rw [e₂, IntegrableOn, integrable_indicator_iff hB]
    exact hint
  · unfold integralOn
    rw [e₁,e₂,integral_indicator him, integral_indicator hB, eq, h.embed.integral_map]
    rfl

theorem PlaneMap.local_ball (h : PlaneMap δ χ) (p : Point j) (r : ℝ) :
    χ ⁻¹' ball δ (χ p) r = ball par p r := by
  ext q
  change gauge (δ (χ p) (χ q)) < r ↔ gauge (par p q) < r
  rw [h.distance]

/-- The non-atomic product obstruction at a support center. It suffices to
assume growth for nearby support centers and small radii. -/
theorem PlaneMap.no_product (h : PlaneMap δ χ) (hδ : Homogeneous δ)
    (tri : ∀ x y z, gauge (δ x z) ≤ gauge (δ x y) + gauge (δ y z))
    (hs : (j:ℝ) < s) (hs' : s < (j:ℝ)+2)
    (hC : 0 < C) (hR : 0 < R) (hM : 0 < M)
    (hQ : Annular δ μ (scalar s) M) (hz : 0 ∈ γ.support)
    (he : μ.restrict (ball δ (χ 0) (10*R)) =
      ((volume.prod γ).map χ).restrict (ball δ (χ 0) (10*R)))
    (hg : ∀ p ∈ μ.support ∩ ball δ (χ 0) (3*R), ∀ r : ℝ, 0 < r → r < 5*R →
      ENNReal.ofReal (r ^ s / C) ≤ μ (ball δ p r) ∧
      μ (ball δ p r) ≤ ENNReal.ofReal (C * r ^ s)) : False := by
  let U := ball δ (χ 0) (10*R)
  let ν : Measure (Point j) := volume.prod γ
  let A := χ '' cylinder j R
  let B := χ '' cylinder j (2*R)
  have he' {T : Set (Point d)} (hT : T ⊆ U) :
      μ.restrict T = (ν.map χ).restrict T := by
    rw [← Measure.restrict_restrict_of_subset (μ := μ) hT, he,
      Measure.restrict_restrict_of_subset hT]
  have he'' {T : Set (Point d)} (hT : T ⊆ U) : μ T = ν (χ ⁻¹' T) := by
    rw [← Measure.restrict_apply_univ, he' hT, Measure.restrict_apply_univ, h.embed.map_apply]
  have hsub {r : ℝ} (hr : 0 < r) (hr' : 3*r ≤ 10*R) : χ '' cylinder j r ⊆ U := by
    rintro _ ⟨p,hp,rfl⟩
    change gauge (δ (χ 0) (χ p)) < 10*R
    rw [h.distance]
    exact lt_of_lt_of_le (cylinder_ball hr hp) hr'
  have hA : μ A = ν (cylinder j R) := by
    rw [he'' (hsub hR (by linarith)), Set.preimage_image_eq _ h.embed.injective]
  have hsubB : B ⊆ U := hsub (by positivity) (by linarith)
  have hB : μ B = ν (cylinder j (2*R)) := by
    rw [he'' hsubB, Set.preimage_image_eq _ h.embed.injective]
  have ha : 0 < μ A := by rw [hA]; exact cylinder_pos γ hz hR
  have hfa : μ A ≠ ∞ := by rw [hA]; exact cylinder_finite γ
  have hfb : μ B ≠ ∞ := by rw [hB]; exact cylinder_finite γ
  obtain ⟨L,_,hL⟩ := hQ.small_value hM
    (h.embed.measurableSet_image' measurable_cylinder)
    (h.embed.measurableSet_image' measurable_cylinder) ha hfa hfb
  obtain ⟨a,ha',haM,hlarge⟩ := large_slice_sum hs hs' hC hR γ L
  obtain ⟨_,⟨⟨p,hp,rfl⟩,hps⟩,hi,hl⟩ := hL a _ ha' haM
  obtain ⟨hpi,htest⟩ := h.pull_test hδ p ν _ measurable_cylinder (he' hsubB) hi
  obtain ⟨hfi,hint⟩ := cylinder_fubini (γ := γ) rfl hpi
  rw [htest,hint] at hl
  refine hl.not_ge (hlarge p hp ?_ hfi)
  intro r hr hrR
  have hx : gauge (δ (χ 0) (χ p)) < 3*R := by rw [h.distance]; exact cylinder_ball hR hp
  have hsmall : ball δ (χ p) r ⊆ U := by
    intro q hq
    have hy : gauge (δ (χ p) q) < r := hq
    change gauge (δ (χ 0) q) < 10*R
    linarith [tri (χ 0) (χ p) q]
  have hd := he'' hsmall
  rw [h.local_ball] at hd
  rw [← hd]
  exact hg _ ⟨hps,hx⟩ r hr hrR

/-- Local equality near the origin transfers the support condition to the
time factor, even if the product is only known on one neighborhood. -/
theorem linearChart_time_support {L : Space j →ₗᵢ[ℝ] Space d}
    (h : PlaneMap δ (linearChart L)) {U : Set (Point d)} (hU : U ∈ nhds (0 : Point d))
    (hz : 0 ∈ μ.support)
    (he : μ.restrict U = ((volume.prod γ).map (linearChart L)).restrict U) :
    0 ∈ γ.support := by
  apply (Measure.mem_support_iff_forall _).mpr
  intro V hV
  let S : Set (Point d) := U ∩ Prod.snd ⁻¹' V
  have hn : S ∈ nhds (0 : Point d) :=
    Filter.inter_mem hU (continuous_snd.continuousAt.preimage_mem_nhds hV)
  have hp := (Measure.mem_support_iff_forall _).mp hz S hn
  have hsub : S ⊆ U := inter_subset_left
  have hS : μ.restrict S = ((volume.prod γ).map (linearChart L)).restrict S := by
    rw [← Measure.restrict_restrict_of_subset (μ := μ) hsub, he,
      Measure.restrict_restrict_of_subset hsub]
  rw [← Measure.restrict_apply_univ, hS, Measure.restrict_apply_univ, h.embed.map_apply] at hp
  have hset : linearChart L ⁻¹' S ⊆ (univ : Set (Space j)) ×ˢ V :=
    fun _ hx => ⟨trivial,hx.2⟩
  have hpos := hp.trans_le (measure_mono hset)
  rw [Measure.prod_prod] at hpos
  by_contra! hzero
  rw [le_antisymm hzero zero_le, mul_zero] at hpos
  exact lt_irrefl _ hpos

/-- For a unit product limit, only growth in the inner half ball is needed.
The input measure may have arbitrary behavior outside the unit ball. -/
theorem no_unit_product {L : Space j →ₗᵢ[ℝ] Space d}
    (h : PlaneMap δ (linearChart L)) (hδ : Homogeneous δ)
    (hzero : ∀ p, δ p 0 = p)
    (tri : ∀ x y z, gauge (δ x z) ≤ gauge (δ x y) + gauge (δ y z))
    (hs : (j:ℝ) < s) (hs' : s < (j:ℝ)+2) (hC : 0 < C) (hM : 0 < M)
    (hQ : Annular δ μ (scalar s) M) (hz : 0 ∈ μ.support)
    (he : μ.restrict (ball δ 0 1) = (productModel δ 0 L γ).restrict (ball δ 0 1))
    (hg : ∀ p ∈ μ.support ∩ ball δ 0 (1/2), ∀ r : ℝ, 0 < r → r < 1/2 →
      ENNReal.ofReal (r ^ s / C) ≤ μ (ball δ p r) ∧
      μ (ball δ p r) ≤ ENNReal.ofReal (C * r ^ s)) : False := by
  have he' : μ.restrict (ball δ 0 1) =
      ((volume.prod γ).map (linearChart L)).restrict (ball δ 0 1) := by
    simp only [productModel, neg_zero, hzero] at he
    exact he
  have ht := linearChart_time_support h hδ.unit_nhds hz he'
  have hχ : linearChart L 0 = 0 := by simp [linearChart]
  refine h.no_product hδ tri hs hs' hC (by norm_num : (0:ℝ) < 1/10) hM hQ ht ?_ ?_
  · rw [hχ,show (10:ℝ)*(1/10) = 1 by norm_num]
    exact he'
  · rw [hχ]
    intro p hp r hr hlt
    have hb : gauge (δ 0 p) < 3*(1/10) := hp.2
    exact hg p ⟨hp.1, hb.trans (by norm_num : (3:ℝ)*(1/10) < 1/2)⟩ r hr (by linarith)

end Parabolic
