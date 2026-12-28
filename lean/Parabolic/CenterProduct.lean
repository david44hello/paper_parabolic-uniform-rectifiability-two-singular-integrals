-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.ProductCoordinates

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Parabolic

variable {d j n : ℕ} {δ : Diff d} {μ : Measure (Point d)}
  {L : Space j →ₗᵢ[ℝ] Space d} {g : Point d} {γ : Measure ℝ}

/-- If the translate meets the origin in its support, its spatial shift
belongs to the original direction space. -/
theorem productModel_shift_mem_range (hδ : Homogeneous δ)
    (hfst : ∀ x y, (δ x y).1 = x.1 - y.1)
    (hz : 0 ∈ (productModel δ g L γ).support) :
    ∃ a : Space j, L a = g.1 := by
  let V := LinearMap.range L.toLinearMap
  let S := {x : Point d | g.1 - x.1 ∈ V}
  have hc : IsClosed S :=
    V.isClosed_of_finiteDimensional.preimage (continuous_const.sub continuous_fst)
  have ha : S ∈ ae (productModel δ g L γ) := by
    change S ∈ ae ((volume.prod γ).map (chart δ g L))
    rw [mem_ae_map_iff (chart_continuous hδ g L).measurable.aemeasurable hc.measurableSet]
    refine Eventually.of_forall fun z => ?_
    change g.1 - (chart δ g L z).1 ∈ V
    refine ⟨-z.1,?_⟩
    change L (-z.1) = _
    rw [chart, hfst, Prod.fst_neg, map_neg]
    abel
  have h0 : g.1 - (0 : Point d).1 ∈ V := Measure.support_subset_of_isClosed hc ha hz
  rw [Prod.fst_zero, sub_zero] at h0
  exact h0

/-- Translating the two coordinates preserves spatial volume and translates
only the time factor of the product measure. -/
theorem product_volume_translate (a : Space j) (t : ℝ) (γ : Measure ℝ) [SFinite γ] :
    ((volume : Measure (Space j)).prod γ).map
      (Prod.map (fun v => v + a) (fun s => s + t)) =
      (volume : Measure (Space j)).prod (γ.map (fun s => s + t)) := by
  have hx : Measurable (fun v : Space j => v + a) := by fun_prop
  have ht : Measurable (fun s : ℝ => s + t) := by fun_prop
  rw [← Measure.map_prod_map _ _ hx ht, map_add_right_eq_self]

/-- Translate a chart along its own plane. The additive difference law
on the chart accounts for the group cross term. -/
theorem chart_translate_in_plane (hδ : Homogeneous δ)
    (hdiff : ∀ p q, δ (chart δ g L p) (chart δ g L q) = (L (p.1-q.1),p.2-q.2))
    {a : Space j} (ha : L a = g.1) :
    chart δ g L = chart δ 0 L ∘ Prod.map (fun v => v + a) (fun s => s + g.2) := by
  have hplane (p q : Point j) :
      δ (L p.1,p.2) (L q.1,q.2) = (L (p.1-q.1),p.2-q.2) :=
    (hδ.translate _ _ (-g)).symm.trans (hdiff p q)
  funext z
  have hshift : (L (-a),-g.2) = -g := by rw [map_neg,ha]; rfl
  have h₁ := hplane z (-a,-g.2)
  have h₂ := hplane (z.1+a,z.2+g.2) 0
  simp only [hshift, sub_neg_eq_add] at h₁
  simp only [Prod.fst_zero, Prod.snd_zero, map_zero, sub_zero] at h₂
  change δ (L z.1,z.2) (-g) = δ (L (z.1+a),z.2+g.2) (-0)
  rw [neg_zero]
  exact h₁.trans h₂.symm

/-- If the origin is in the support, the whole product can be centered
by translating the time measure, keeping the same spatial isometry. -/
theorem productModel_center (hδ : Homogeneous δ)
    (hfst : ∀ x y, (δ x y).1 = x.1 - y.1)
    (hdiff : ∀ p q, δ (chart δ g L p) (chart δ g L q) = (L (p.1-q.1),p.2-q.2))
    [SFinite γ] (hz : 0 ∈ (productModel δ g L γ).support) :
    productModel δ g L γ = productModel δ 0 L (γ.map (fun t => t + g.2)) := by
  obtain ⟨a,ha⟩ := productModel_shift_mem_range hδ hfst hz
  have hm : Measurable (Prod.map (fun v : Space j => v + a) (fun t : ℝ => t + g.2)) :=
    ((continuous_id.add continuous_const).prodMap
      (continuous_id.add continuous_const)).measurable
  change ((volume.prod γ).map (chart δ g L)) =
    (volume.prod (γ.map (fun t => t + g.2))).map (chart δ 0 L)
  rw [chart_translate_in_plane hδ hdiff ha,
    ← Measure.map_map (chart_continuous hδ 0 L).measurable hm,
    product_volume_translate]

/-- Agreement near the origin suffices for centering. The original test
region is retained, without any regularity assumption on μ. -/
theorem LocalProduct.center (hδ : Homogeneous δ)
    (hfst : ∀ x y, (δ x y).1 = x.1 - y.1)
    (hdiff : ∀ (L : Space j →ₗᵢ[ℝ] Space d), Isotropic δ L → ∀ (g : Point d) (p q : Point j),
      δ (chart δ g L p) (chart δ g L q) = (L (p.1-q.1),p.2-q.2))
    {B : Set (Point d)} (hB : B ∈ 𝓝 0) (hz : 0 ∈ μ.support) (hloc : LocalProduct δ j B μ) :
    ∃ (L : Space j →ₗᵢ[ℝ] Space d) (γ : Measure ℝ), Isotropic δ L ∧ γ.Regular ∧
      μ.restrict B = (productModel δ 0 L γ).restrict B := by
  obtain ⟨g,L,γ,hL,hγ,_,he⟩ := hloc
  have hz' : 0 ∈ (μ.restrict B).support :=
    Measure.interior_inter_support ⟨mem_interior_iff_mem_nhds.mpr hB,hz⟩
  rw [he] at hz'
  have hfull : 0 ∈ (productModel δ g L γ).support :=
    Measure.support_mono Measure.restrict_le_self hz'
  refine ⟨L,γ.map (fun t => t + g.2),hL,hγ.map (Homeomorph.addRight g.2),?_⟩
  rw [he, productModel_center hδ hfst (hdiff L hL g) hfull]

theorem center_product_par (hz : 0 ∈ μ.support) (hloc : LocalProduct par j (ball par 0 1) μ) :
    ∃ (L : Space j →ₗᵢ[ℝ] Space d) (γ : Measure ℝ), Isotropic par L ∧ γ.Regular ∧
      μ.restrict (ball par 0 1) = (productModel par 0 L γ).restrict (ball par 0 1) :=
  hloc.center par_homogeneous (fun _ _ => rfl) (fun L _ g => par_chart_diff g L)
    par_homogeneous.unit_nhds hz

theorem center_product_groupDiff {μ : Measure (Point (n+n))} (hz : 0 ∈ μ.support)
    (hloc : LocalProduct (groupDiff n) j (ball (groupDiff n) 0 1) μ) :
    ∃ (L : Space j →ₗᵢ[ℝ] Space (n+n)) (γ : Measure ℝ),
      Isotropic (groupDiff n) L ∧ γ.Regular ∧
      μ.restrict (ball (groupDiff n) 0 1) =
        (productModel (groupDiff n) 0 L γ).restrict (ball (groupDiff n) 0 1) :=
  hloc.center (group_homogeneous n) (fun _ _ => rfl) (fun _ hL g => product_difference hL g)
    (group_homogeneous n).unit_nhds hz

end Parabolic
