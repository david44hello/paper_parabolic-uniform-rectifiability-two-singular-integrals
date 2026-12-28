-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.PacketScale

@[expose] public section
open MeasureTheory Filter
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section
namespace Parabolic

variable {k : ℕ} {r t : ℝ} {f : Point k → ℂ}

/-- The anisotropically rescaled inverse Fourier kernel. -/
def bandKernel (f : Point k → ℂ) (r : ℝ) (p : Point k) : ℂ :=
  (↑(r ^ (-(k : ℝ) - 2)) : ℂ) * packet f (scale r⁻¹ p)

theorem bandKernel_eq_packet (f : Point k → ℂ) (hr : 0 < r) (p : Point k) :
    bandKernel f r p = packet (f ∘ scale r) p := (packet_scale f hr p).symm

namespace ApproxWave

theorem smooth_wave (p : Point k) : ContDiff ℝ ∞ (packetWave p) := by
  have hd : ContDiff ℝ ∞ (spatialTimeDot p) :=
    (contDiff_const.inner ℝ contDiff_fst).add (contDiff_const.mul contDiff_snd)
  have hp : ContDiff ℝ ∞ (fun y => 2 * Real.pi * spatialTimeDot p y) :=
    contDiff_const.mul hd
  exact ((Complex.ofRealCLM.contDiff.comp hp).mul contDiff_const).cexp

theorem smooth_scale (k : ℕ) (r : ℝ) : ContDiff ℝ ∞ (scale (d := k) r) := by
  unfold scale
  fun_prop

theorem compact_scale (hr : 0 < r) (hc : HasCompactSupport f) :
    HasCompactSupport (f ∘ scale r) := by
  have h := hc.comp_homeomorph
    (par_homogeneous.normalizeHomeomorph par_invertibleTranslations (0 : Point k) hr).symm
  change HasCompactSupport (f ∘ denormalizeMap par (0 : Point k) r) at h
  have he : denormalizeMap par (0 : Point k) r = scale r := by
    funext y
    simp [denormalizeMap, par]
  rwa [he] at h

theorem one_near_scale (r : ℝ) (hone : ∀ᶠ y in 𝓝 0, f y = 1) :
    ∀ᶠ y in 𝓝 0, (f ∘ scale r) y = 1 := by
  have ht := (smooth_scale k r).continuous.tendsto 0
  rw [show scale r (0 : Point k) = 0 by simp [scale]] at ht
  exact ht.eventually hone

private theorem wave_integrable (hf : Continuous f) (hc : HasCompactSupport f) (p : Point k) :
    Integrable (fun y => packetWave p y * f y) volume := by
  have hs : HasCompactSupport (packetWave p * f) := hc.mul_left
  exact ((smooth_wave p).continuous.mul hf).integrable_of_hasCompactSupport hs

theorem packet_sub {g : Point k → ℂ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hg : Continuous g) (hd : HasCompactSupport g) (p : Point k) :
    packet (f - g) p = packet f p - packet g p := by
  simp only [packet, Pi.sub_apply, mul_sub]
  exact integral_sub (wave_integrable hf hc p) (wave_integrable hg hd p)

end ApproxWave

open ApproxWave in
/-- A translated difference of two band kernels has a smooth compact
frequency test vanishing near zero. The scales need not be ordered. -/
theorem bandKernel_sub_packet (hr : 0 < r) (ht : 0 < t) (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (hone : ∀ᶠ y in 𝓝 0, f y = 1) (p : Point k) :
    ∃ g : Point k → ℂ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ 0 ∉ tsupport g ∧
      ∀ x, packet g x = bandKernel f r (par p x) - bandKernel f t (par p x) := by
  let F := (f ∘ scale r) - (f ∘ scale t)
  let g := fun y => packetWave p (-y) * F (-y)
  have hfr := hf.comp (smooth_scale k r)
  have hft := hf.comp (smooth_scale k t)
  have hcr := compact_scale hr hc
  have hct := compact_scale ht hc
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · exact ((smooth_wave p).mul (hfr.sub hft)).comp contDiff_id.neg
  · have hF : HasCompactSupport F := hcr.sub hct
    have hprod : HasCompactSupport (packetWave p * F) := hF.mul_left
    exact hprod.comp_homeomorph (Homeomorph.neg (Point k))
  · rw [notMem_tsupport_iff_eventuallyEq]
    have hn : Tendsto (fun y : Point k => -y) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_neg.tendsto (0 : Point k))
    filter_upwards [hn.eventually (one_near_scale r hone),
      hn.eventually (one_near_scale t hone)] with y hyr hyt
    change packetWave p (-y) * ((f ∘ scale r) (-y) - (f ∘ scale t) (-y)) = 0
    rw [hyr, hyt, sub_self, mul_zero]
  · intro x
    refine (packet_modulate_reflect F p x).trans ?_
    rw [bandKernel_eq_packet f hr, bandKernel_eq_packet f ht]
    exact packet_sub hfr.continuous hcr hft.continuous hct (p - x)

namespace ApproxWave

/-- A smooth cutoff in the squared Euclidean radius, avoiding the
non-smooth max norm of the product space. -/
def cutoff (y : Point k) : ℂ :=
  ↑(Real.smoothTransition (2 - (‖y.1‖ ^ 2 + y.2 ^ 2)))

private theorem radius_sq_smooth (k : ℕ) :
    ContDiff ℝ ∞ (fun y : Point k => ‖y.1‖ ^ 2 + y.2 ^ 2) :=
  (contDiff_fst.norm_sq ℝ).add (contDiff_snd.pow 2)

theorem cutoff_smooth (k : ℕ) : ContDiff ℝ ∞ (cutoff : Point k → ℂ) :=
  Complex.ofRealCLM.contDiff.comp
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (radius_sq_smooth k)))

theorem cutoff_compact (k : ℕ) : HasCompactSupport (cutoff : Point k → ℂ) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Point k) 2)
  intro y hy
  have h : ‖y.1‖ ^ 2 + y.2 ^ 2 ≤ 2 := by
    by_contra! hlt
    exact hy (by simp [cutoff, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hlt.le)])
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  constructor
  · apply le_of_sq_le_sq _ zero_le_two
    linarith [sq_nonneg y.2]
  · apply le_of_sq_le_sq _ zero_le_two
    rw [sq_abs]
    linarith [sq_nonneg ‖y.1‖]

theorem cutoff_one (k : ℕ) : ∀ᶠ y in 𝓝 (0 : Point k), cutoff y = 1 := by
  have h : ∀ᶠ y in 𝓝 (0 : Point k), ‖y.1‖ ^ 2 + y.2 ^ 2 < 1 :=
    ((radius_sq_smooth k).continuous.tendsto 0).eventually_lt_const (by simp)
  filter_upwards [h] with y hy
  rw [cutoff, Real.smoothTransition.one_of_one_le (by linarith), Complex.ofReal_one]

end ApproxWave

theorem exists_band_cutoff (k : ℕ) :
    ∃ f : Point k → ℂ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ ∀ᶠ y in 𝓝 0, f y = 1 :=
  ⟨ApproxWave.cutoff, ApproxWave.cutoff_smooth k, ApproxWave.cutoff_compact k,
    ApproxWave.cutoff_one k⟩

end Parabolic
