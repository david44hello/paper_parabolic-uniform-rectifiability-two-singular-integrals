-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.DetectionBase
public import Parabolic.WeakDiscrepancy
public import Parabolic.ProductInvariance
public import Parabolic.WindowPull

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d k : ℕ} {s C L ε c : ℝ} {μ : ℕ → Measure (Point d)} {ν : Measure (Point d)}

/-- Normalize both measures at radius L/4. The four-ball discrepancy
controls the original discrepancy by applying the inverse normalization. -/
theorem Inputs.WeakOn.tendsto_discrepancy_ball (hw : Inputs.WeakOn μ ν univ)
    (hs : 0 < s) (hC : 0 < C) (hμ : ∀ j, ADR par s C (μ j)) (hν : ν.Regular)
    (hL : 0 < L) :
    Tendsto (fun j => discrepancy par (μ j) ν (ball par 0 L)) atTop (𝓝 0) := by
  let r := L / 4
  have hr : 0 < r := by unfold r; positivity
  let N := fun ρ : Measure (Point d) => normalizeMeasure par s ρ 0 r
  have hN (j) : ADR par s C (N (μ j)) := (hμ j).normalize par_homogeneous 0 hr
  have hreg : (N ν).Regular := by
    have hmap : (ν.map (normalizeMap par 0 r)).Regular :=
      Measure.Regular.map (par_homogeneous.normalizeHomeomorph par_invertibleTranslations 0 hr)
    exact Measure.Regular.smul ENNReal.ofReal_ne_top
  have hw' : Inputs.WeakOn (fun j => N (μ j)) (N ν) (ball par 0 5) :=
    hw.normalize_fixed s 0 hr (subset_univ _)
  obtain ⟨A,_,hg⟩ := par_upper_growth_all_centers d hs hC
  have hmass (j) : N (μ j) (closedBall par 0 4) ≤ ENNReal.ofReal (A * 5^s) := by
    refine (measure_mono ?_).trans (hg _ (hN j) 0 5 (by norm_num))
    intro p hp
    exact (show gauge (par 0 p) ≤ 4 from hp).trans_lt (by norm_num : (4:ℝ) < 5)
  have ht := hw'.tendsto_discrepancy (fun j => (hN j).regular) hreg hmass
  have ht' := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal ((r⁻¹)^(-s-1))) ht
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at ht'
  have hinv (ρ : Measure (Point d)) : normalizeMeasure par s (N ρ) 0 r⁻¹ = ρ := by
    have he : scale r⁻¹ (-(0 : Point d)) = 0 := by simp [scale]
    simpa only [he] using normalizeMeasure_inverse par_homogeneous par_invertibleTranslations
      hr 0 s ρ
  have hscale : r⁻¹ * L = 4 := by unfold r; field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht'
    (fun _ => zero_le) ?_
  intro j
  have h : discrepancy par (normalizeMeasure par s (N (μ j)) 0 r⁻¹)
      (normalizeMeasure par s (N ν) 0 r⁻¹) (ball par (normalizeMap par 0 r⁻¹ 0) L) ≤
      ENNReal.ofReal ((r⁻¹)^(-s-1)) * discrepancy par (N (μ j)) (N ν) (ball par 0 (r⁻¹ * L)) :=
    discrepancy_scale_at par_homogeneous (inv_pos.mpr hr) s 0 0 L (N (μ j)) (N ν)
  rwa [hinv,hinv,par_homogeneous.normalizeMap_center,hscale] at h

/-- A discrepancy estimate tests any nonnegative Lipschitz bound B. If
the desired inequality failed, a strictly larger positive bound would still
violate it, so division by zero is never needed. -/
theorem integral_sub_le_of_discrepancy {ρ σ : Measure (Point d)} {S : Set (Point d)}
    (hε : 0 < ε) (hd : discrepancy par ρ σ S ≤ ENNReal.ofReal ε)
    {f : Point d → ℝ} (hsupp : tsupport f ⊆ S) {B : ℝ} (hB : 0 ≤ B)
    (hlip : ∀ p q, |f p - f q| ≤ B * gauge (par p q)) :
    |(∫ p, f p ∂ρ) - ∫ p, f p ∂σ| ≤ B * ε := by
  by_contra! hbad
  obtain ⟨D,hBD,hDerr⟩ := exists_between ((lt_div_iff₀ hε).mpr hbad)
  have hD := hB.trans_lt hBD
  let g := fun p => f p / D
  have hgs : tsupport g ⊆ S := by
    refine (closure_mono ?_).trans hsupp
    intro p hp
    exact fun h => hp (by change f p = 0 at h; simp [g,h])
  have hgl (p q) : |g p - g q| ≤ gauge (par p q) := by
    unfold g
    rw [← sub_div, abs_div, abs_of_pos hD, div_le_iff₀ hD, mul_comm]
    exact (hlip p q).trans (mul_le_mul_of_nonneg_right hBD.le (gauge_nonneg _))
  have htest : |(∫ p, g p ∂ρ) - ∫ p, g p ∂σ| ≤ ε := by
    apply (ENNReal.ofReal_le_ofReal_iff hε.le).mp
    refine le_trans ?_ hd
    unfold discrepancy
    exact le_iSup_of_le g (le_iSup_of_le hgs (le_iSup_of_le hgl le_rfl))
  unfold g at htest
  rw [integral_div, integral_div, ← sub_div, abs_div, abs_of_pos hD, div_le_iff₀ hD,
    mul_comm ε] at htest
  exact ((lt_div_iff₀ hε).mp hDerr).not_ge htest

/-- The same plane and density as in the weak limit work for every
sufficiently late measure at any fixed aperture. -/
theorem Inputs.WeakOn.eventually_flatApprox {U : Space k →ₗᵢ[ℝ] Space d}
    (hw : Inputs.WeakOn μ (ENNReal.ofReal c •
      (volume : Measure (Point k)).map (linearChart U)) univ)
    (hs : 0 < s) (hC : 0 < C) (hL : 0 < L) (hε : 0 < ε) (hc : 0 < c)
    (hμ : ∀ j, ADR par s C (μ j)) :
    ∀ᶠ j in atTop, FlatApprox (μ j) 0 U c L ε := by
  have ht := hw.tendsto_discrepancy_ball hs hC hμ (plane_measure_regular U c) hL
  filter_upwards [ht.eventually_lt_const (ENNReal.ofReal_pos.mpr hε)] with j hj
  intro f _ _ hsub B hB hlip
  have htest := integral_sub_le_of_discrepancy hε hj.le hsub hB hlip
  rw [integral_pull_linearChart U hc rfl] at htest
  simpa only [linearChart, zero_add] using htest

/-- A flat weak limit gives the intrinsic plane comparison at the unit scale. -/
theorem intrinsic_limit {d k : ℕ} {s C L ε c : ℝ} {μ : ℕ → Measure (Point d)}
    (hs : s = (k : ℝ) + 2) (hC : 0 < C) (hL : 0 < L) (hε : 0 < ε)
    (hμ : ∀ j, ADR par s C (μ j)) (U : Space k →ₗᵢ[ℝ] Space d) (hc : 0 < c)
    (hw : Inputs.WeakOn μ (ENNReal.ofReal c •
      (volume : Measure (Point k)).map (linearChart U)) univ) :
    ∀ᶠ j in atTop, PlaneComparison (μ j) k s 0 1 L ε := by
  have hs' : 0 < s := by rw [hs]; positivity
  filter_upwards [hw.eventually_flatApprox hs' hC hL hε hc hμ] with j hj
  refine ⟨0,U,c,hc.le,?_⟩
  simpa only [FlatApprox,MetricFlat, Real.one_rpow, one_mul] using hj

end Parabolic
