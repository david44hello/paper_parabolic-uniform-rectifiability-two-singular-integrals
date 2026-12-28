-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.AveragePositive
public import Parabolic.CompactDensity
public import Parabolic.DensityError
public import Parabolic.TranslateMass
public import Parabolic.FlatProductLower
public import Parabolic.MetricData

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic
variable {d j : ℕ} {μ : Measure (Point d)} {s C : ℝ}
  {V : Submodule ℝ (Space d)} {T : Set ℝ}

/-- A product support need not carry a product measure. Averaging
translations produces a product dominated on the unit ball by the
original measure, so its density can be used to choose rescalings. -/
theorem dominated_plane_on_unit (hμ : ADR par s C μ) (_hz : 0 ∈ μ.support)
    (hd : ∀ R, Below par μ R) (hprod : μ.support = {p | p.1 ∈ V ∧ p.2 ∈ T})
    (L : Space j →ₗᵢ[ℝ] Space d) (hL : LinearMap.range L.toLinearMap = V) :
    ∃ A : ℝ, 0 < A ∧
      (productModel par 0 L (averageTime μ)).restrict (ball par 0 1) ≤ ENNReal.ofReal A • μ := by
  have := hμ.sigmaFinite
  have hsub : μ.support ⊆ {x | x.1 ∈ Set.range L} := by
    intro x hx
    rw [hprod] at hx
    change x.1 ∈ LinearMap.range L.toLinearMap
    rw [hL]
    exact hx.1
  have hdom (h : Space j) :
      μ.map (fun q => q + (L h,0)) ≤ ENNReal.ofReal (C^2) • μ := by
    have hh : L h ∈ V := by rw [← hL]; exact ⟨h,rfl⟩
    exact (hμ.translate_mass hd hprod hh).1
  have h := productModel_average_restrict_le hsub hdom
  let c := volume (Metric.ball (0 : Space j) 3) * ENNReal.ofReal (C^2)
  have hc : c ≠ ∞ := ENNReal.mul_ne_top measure_ball_lt_top.ne ENNReal.ofReal_ne_top
  refine ⟨c.toReal + 1,by positivity, h.trans ?_⟩
  refine Measure.le_iff.mpr fun U _ => ?_
  rw [smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
  exact mul_le_mul' ((ENNReal.ofReal_toReal hc).symm.trans_le
    (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one))) (Measure.restrict_le_self _)

theorem product_support_blowup (hs : 0 < s) (hμ : ADR par s C μ) (hz : 0 ∈ μ.support)
    (hd : ∀ R, Below par μ R) (hprod : μ.support = {p | p.1 ∈ V ∧ p.2 ∈ T})
    (L : Space j →ₗᵢ[ℝ] Space d) (hL : LinearMap.range L.toLinearMap = V) :
    ∃ (K : Set (Point d)) (x : ℕ → Point d) (t c : ℕ → ℝ), IsCompact K ∧
      K ⊆ μ.support ∩ ball par 0 1 ∧ (∀ i, x i ∈ K) ∧ (∀ i, 0 < t i) ∧
      (∀ i, 0 < c i) ∧ Tendsto t atTop (𝓝 0) ∧
      Tendsto (fun i => discrepancy par (normalizeMeasure par s μ (x i) (t i))
        (ENNReal.ofReal (c i) • normalizeMeasure par s
          ((productModel par 0 L (averageTime μ)).restrict (ball par 0 1)) (x i) (t i))
        (ball par 0 6)) atTop (𝓝 0) := by
  obtain ⟨A,hA,hdom⟩ := dominated_plane_on_unit hμ hz hd hprod L hL
  obtain ⟨hpos,hfin⟩ := averagePlane_ball_pos_lt_top L hμ.regular hz zero_lt_one
  have := hμ.regular
  have hm : MeasurableSet (ball par (0 : Point d) 1) :=
    measurableSet_gauge_mem measurable_uncurry_par measurableSet_Iio _
  have hf : μ (ball par 0 1) < ∞ :=
    (hμ.bounds _ hz _ zero_lt_one (hd 1)).2.trans_lt ENNReal.ofReal_lt_top
  obtain ⟨g,hg,hbound,he,c,hc,K,hsub,hK,hKpos,hcont,hl⟩ :=
    compact_density hμ.regular hm hpos hfin hf hA hdom
  obtain ⟨x,t,hx,ht,ht0,hlim⟩ := hμ.exists_density_discrepancy hs hK
    (hsub.trans inter_subset_left) hKpos hg hcont (fun z => (hbound z).1) (fun z => (hbound z).2) hc hl
  refine ⟨K,x,t,fun i => (g (x i))⁻¹,hK,hsub,hx,ht,fun i =>
    inv_pos.mpr (hc.trans_le (hl _ (hx i))),ht0,?_⟩
  rw [he]
  exact hlim

end Parabolic
