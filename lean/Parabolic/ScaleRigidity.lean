-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Smoothing
public import Parabolic.AffineJensen
public import Parabolic.ApproxWave
public import Parabolic.WeightedGrowth
public import Parabolic.WeightEnvelope

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

open scoped SchwartzMap ContDiff
variable {k : ℕ} {v : Point k → ℝ} {f : Point k → ℂ} {C γ s : ℝ}

/-- The equation with mean-zero Schwartz tests used after extending
the printed compactly supported test equation in Lemma 5.2. -/
def SchwartzHeatEquation (v : Point k → ℝ) : Prop :=
  ∀ ψ : 𝓢(Point k, ℂ), (∫ p, ψ p) = 0 →
    Integrable (fun p => (v p : ℂ) * heatOperator ψ p) volume ∧
    (∫ p, (v p : ℂ) * heatOperator ψ p) = 0

theorem weighted_height (hs : s = (k:ℝ)+2) (hc : 0 < C) (hγ : 0 < γ) (hγ' : γ < 1)
    (hm : Measurable v)
    (hg : ∀ R : ℝ, 1 ≤ R → (∫⁻ p in ball par 0 R, ENNReal.ofReal ((v p)^2) ∂volume) ≤
      ENNReal.ofReal (C*R^(s+2+2*γ))) :
    Integrable (fun p => |v p| * heightWeight k p) volume := by
  have he : -s-2 = -((k+4:ℕ):ℝ) := by push_cast; linarith
  simpa only [heightWeight,he] using weighted_height_integrable hs hc hγ hγ' hm hg

/-- Subtract two smooth frequency cutoffs that equal one near zero.
Their difference avoids zero frequency, so its inverse transform is
in the range of the heat operator on mean-zero Schwartz functions. -/
theorem smoothHeight_independent (heq : SchwartzHeatEquation v)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (hone : ∀ᶠ y in 𝓝 0, f y = 1)
    (hi : ∀ r : ℝ, 0 < r → ∀ p : Point k,
      Integrable (fun q => (v q : ℂ) * scaledProfile (packet f) r (par p q)) volume)
    {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (p : Point k) :
    smoothHeight v (packet f) r p = smoothHeight v (packet f) t p := by
  obtain ⟨g,hg,hgc,hg0,hge⟩ := bandKernel_sub_packet hr ht hf hc hone p
  have h := (annihilate_packet (v := fun q => (v q : ℂ)) heq hg hgc hg0).2
  simp_rw [hge,mul_sub] at h
  unfold smoothHeight
  rw [← sub_eq_zero,← integral_sub (hi r hr p) (hi t ht p)]
  exact h

/-- A fixed smoothed function is affine as soon as its large-scale time
increments and spatial second differences vanish in the limit. -/
theorem affine_smoothing {g : Point k → ℂ} (hc : Continuous (smoothHeight v g 1))
    (he : ∀ r : ℝ, 0 < r → ∀ p, smoothHeight v g r p = smoothHeight v g 1 p)
    (ht : ∀ p : Point k, ∀ t : ℝ, Tendsto
      (fun r => smoothHeight v g r (p+(0,t)) - smoothHeight v g r p) atTop (𝓝 0))
    (hs : ∀ p : Point k, ∀ h : Space k, Tendsto
      (fun r => smoothHeight v g r (p+(h,0)) - 2 * smoothHeight v g r p +
        smoothHeight v g r (p-(h,0))) atTop (𝓝 0)) :
    ∃ (L : Space k →L[ℝ] ℂ) (a : ℂ), ∀ p, smoothHeight v g 1 p = L p.1 + a := by
  apply affine_of_second_diff hc
  · intro p t
    apply sub_eq_zero.mp
    refine tendsto_nhds_unique tendsto_const_nhds ((ht p t).congr' ?_)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    rw [he r hr,he r hr]
  · intro p h
    refine tendsto_nhds_unique tendsto_const_nhds ((hs p h).congr' ?_)
    filter_upwards [eventually_gt_atTop (0:ℝ)] with r hr
    simp only [he r hr]


theorem weighted_locally_integrable (hm : Measurable v)
    (hv : Integrable (fun q => |v q| * heightWeight k q) volume) :
    LocallyIntegrable (fun q => (v q : ℂ)) volume := by
  intro p
  let c := heightWeight k p / 2
  have hc := half_pos (heightWeight_pos k p)
  have hw : Continuous (heightWeight k) :=
    (continuous_const.add continuous_gauge).rpow_const fun q =>
      Or.inl (add_pos_of_pos_of_nonneg zero_lt_one (gauge_nonneg q)).ne'
  have hmem : {q | c < heightWeight k q} ∈ 𝓝 p :=
    hw.continuousAt.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self (heightWeight_pos k p)))
  refine ⟨_,hmem,?_⟩
  have hs : MeasurableSet {q | c < heightWeight k q} :=
    measurableSet_lt measurable_const hw.measurable
  apply Integrable.mono' (hv.div_const c).integrableOn
    ((Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem hs] with q hq
  rw [Function.comp_apply,Complex.norm_real, Real.norm_eq_abs]
  exact (le_div_iff₀ hc).mpr (mul_le_mul_of_nonneg_left (le_of_lt hq) (abs_nonneg _))

/-- Identify a continuous representative by testing against compactly
supported smooth functions. Only the positive scales tending to zero
are needed, and the functions need agree only at those scales. -/
theorem height_representative {g : Point k → ℂ}
    (hm : Measurable v) (hv : Integrable (fun q => |v q| * heightWeight k q) volume)
    (hc : Continuous (smoothHeight v g 1))
    (he : ∀ r : ℝ, 0 < r → ∀ p, smoothHeight v g r p = smoothHeight v g 1 p)
    (hlim : ∀ φ : Point k → ℂ, Continuous φ → HasCompactSupport φ →
      Tendsto (fun r : ℝ => ∫ p, smoothHeight v g r p * φ p) (𝓝[>] 0)
        (𝓝 (∫ q, (v q : ℂ) * φ q))) :
    (fun q => (v q : ℂ)) =ᵐ[volume] smoothHeight v g 1 := by
  apply ae_eq_of_integral_contDiff_smul_eq (weighted_locally_integrable hm hv) hc.locallyIntegrable
  intro φ hφ hcomp
  let ψ := fun p => (φ p : ℂ)
  have hp : Continuous ψ := Complex.continuous_ofReal.comp hφ.continuous
  have hs : HasCompactSupport ψ := hcomp.comp_left (map_zero Complex.ofRealHom)
  have ht := hlim ψ hp hs
  have hconst : (∫ q, (v q : ℂ) * ψ q) = ∫ q, smoothHeight v g 1 q * ψ q := by
    refine tendsto_nhds_unique ht (tendsto_nhds_of_eventually_eq ?_)
    filter_upwards [self_mem_nhdsWithin] with r hr
    simp_rw [he r hr]
  simpa only [ψ,Complex.real_smul,mul_comm] using hconst

end Parabolic
