-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Atomic
public import Parabolic.LimitGrowth
public import Parabolic.ProductSequence

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic
variable {d : ℕ} {δ : Diff d} {μ : ℕ → Measure (Point d)} {ν : Measure (Point d)}

/-- For a sequence of normalized measures, proximity to higher-dimensional
products forces failure of the scalar bound on the limiting unit ball. -/
theorem product_limit_unbounded (hδ : Homogeneous δ)
    (h0 : ∀ p, gauge (δ 0 p) = gauge p) (hzero : ∀ p, δ p 0 = p)
    (tri : ∀ x y z, gauge (δ x z) ≤ gauge (δ x y) + gauge (δ y z))
    (hsym : ∀ x y, gauge (δ x y) = gauge (δ y x))
    {k m : ℕ} (hchart : ∀ L : Space m →ₗᵢ[ℝ] Space d, Isotropic δ L → PlaneMap δ (linearChart L))
    (hj : Inputs.ProductLimit δ) (hkm : k < m)
    {s C : ℝ} (hs : 0 < s) (hm : (m:ℝ) ≤ s) (hm' : s < (m:ℝ)+2) (hC : 0 < C)
    (hμ : ∀ j, ADR δ s C (μ j)) (hdiam : ∀ j, Below δ (μ j) 1)
    (hr : ν.Regular) (hz : 0 ∈ ν.support) (hw : Inputs.WeakOn μ ν (ball δ 0 3))
    (he : Tendsto (fun j => productError δ (μ j) s C m 0 1) atTop (𝓝 0)) :
    ¬ Bounded δ (ν.restrict (ball δ 0 1)) (scalar s) := by
  obtain ⟨L,γ,hi,hγ,_,hprod⟩ := unit_product_limit hj hkm hδ.unit_nhds
    (fun j => (hμ j).regular) hr hz hw he
  obtain ⟨C',hC',hg⟩ := weakOn_local_growth hδ h0 tri hsym hC hμ hdiam hr hw
  let B := ball δ (0 : Point d) 1
  have hB : MeasurableSet B := measurableSet_gauge_mem hδ.continuous.measurable measurableSet_Iio _
  have hz' : 0 ∈ (ν.restrict B).support := by
    apply (Measure.mem_support_iff_forall _).mpr
    intro U hU
    rw [Measure.restrict_apply' hB]
    exact (Measure.mem_support_iff_forall _).mp hz _ (inter_mem hU hδ.unit_nhds)
  have hprod' : (ν.restrict B).restrict B = (productModel δ 0 L γ).restrict B := by
    rw [Measure.restrict_restrict_of_subset Subset.rfl]
    exact hprod
  rintro ⟨M,hM,hQ⟩
  have : IsLocallyFiniteMeasure γ := by have := hγ; infer_instance
  refine no_normalized_product (hchart L hi) hδ hzero tri hs hm hm' hC' hM hQ hz' hprod' ?_
  intro p hp r hpos hlt
  have hpm : p ∈ ν.support := by
    apply (Measure.mem_support_iff_forall _).mpr
    intro U hU
    exact ((Measure.mem_support_iff_forall _).mp hp.1 _ hU).trans_le (Measure.restrict_le_self _)
  have hsub : ball δ p r ⊆ B := by
    intro q hq
    exact (tri 0 p q).trans_lt (by
      have h₁ : gauge (δ 0 p) < 1/2 := hp.2
      have h₂ : gauge (δ p q) < r := hq
      linarith)
  rw [Measure.restrict_apply' hB, inter_eq_left.mpr hsub]
  exact hg p ⟨hpm,hp.2⟩ r hpos hlt


/-- Uniform exclusion of products on normalized balls, with only the cited
local product-limit theorem as a hypothesis beyond the geometric data. -/
theorem uniform_unit_gap (hδ : Homogeneous δ)
    (h0 : ∀ p, gauge (δ 0 p) = gauge p) (hzero : ∀ p, δ p 0 = p)
    (tri : ∀ x y z, gauge (δ x z) ≤ gauge (δ x y) + gauge (δ y z))
    (hsym : ∀ x y, gauge (δ x y) = gauge (δ y x))
    {k m : ℕ} (hchart : ∀ L : Space m →ₗᵢ[ℝ] Space d, Isotropic δ L → PlaneMap δ (linearChart L))
    (hj : Inputs.ProductLimit δ) (hkm : k < m)
    {s C M : ℝ} (hs : 0 < s) (hm : (m:ℝ) ≤ s) (hm' : s < (m:ℝ)+2)
    (hC : 0 < C) (hM : 0 < M) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ρ : Measure (Point d), ADR δ s C ρ → 0 ∈ ρ.support →
      Below δ ρ 1 → Annular δ ρ (scalar s) M →
      ENNReal.ofReal ε ≤ productError δ ρ s C m 0 1 := by
  by_contra! hneg
  let e := fun j : ℕ => 1 / ((j : ℝ)+1)
  choose ρ hρ hz hd hQ he using fun j => hneg (e j) (by unfold e; positivity)
  obtain ⟨ν,φ,hφ,hν,hn,hw,hpass⟩ := normalized_subsequence_annular hδ h0 hs hC hρ hz hd
  have hl : Tendsto (fun j => productError δ (ρ j) s C m 0 1) atTop (𝓝 0) := by
    have ht : Tendsto (fun j => ENNReal.ofReal (e j)) atTop (𝓝 0) := by
      simpa [e] using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun _ => zero_le) (fun j => (he j).le)
  have hbad := product_limit_unbounded hδ h0 hzero tri hsym hchart hj hkm hs hm hm' hC
    (μ := ρ ∘ φ) (fun j => hρ (φ j)) (fun j => hd (φ j)) hν hn hw (hl.comp hφ.tendsto_atTop)
  have hB : MeasurableSet (ball δ 0 1) :=
    measurableSet_gauge_mem hδ.continuous.measurable measurableSet_Iio _
  exact hbad ⟨M,hM,(hpass M hM.le hQ).restrict hB⟩

end Parabolic
