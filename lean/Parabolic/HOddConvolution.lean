-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HOddBase
public import Parabolic.OddResponse
public import Parabolic.TimeConvolution
public import Parabolic.LocalScalar
public import Parabolic.GroupTriangle

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic.Odd.Heis

variable {n : ℕ} {r : ℝ} {μ : Measure (Point (n+n))}
  {F G : Point (n+n) → ℝ}

section Convolution

variable [IsLocallyFiniteMeasure μ]

private theorem section_integrable (hf : Continuous F) (hk : HasCompactSupport F)
    (p : Point (n+n)) : Integrable (fun q => F (groupDiff n p q)) μ :=
  (hf.comp (group_right_closed p).continuous).integrable_of_hasCompactSupport
    (hk.comp_isClosedEmbedding (group_right_closed p))

private theorem local_domination (μ : Measure (Point (n+n))) [IsLocallyFiniteMeasure μ]
    (hf : Continuous F) (hk : HasCompactSupport F) (p : Point (n+n)) :
    ∃ b : Point (n+n) → ℝ, Integrable b μ ∧
      ∀ x ∈ Metric.closedBall p 1, ∀ y, ‖F (groupDiff n x y)‖ ≤ b y := by
  have hc : Continuous (fun x => gauge (groupDiff n p x)) :=
    continuous_gauge.comp (group_right_closed p).continuous
  obtain ⟨A, hA⟩ := (isCompact_closedBall p 1).bddAbove_image hc.continuousOn
  obtain ⟨R, hR⟩ := hk.isCompact.bddAbove_image continuous_gauge.continuousOn
  let S := closedBall (groupDiff n) p (max 1 (A + R))
  have hpos : 0 < max 1 (A + R) := zero_lt_one.trans_le (le_max_left _ _)
  have hs : IsCompact S := compact_group_ball p hpos
  obtain ⟨M, hM⟩ := hk.exists_bound_of_continuous hf
  refine ⟨S.indicator (fun _ => M), (integrable_indicator_iff hs.measurableSet).mpr
    (integrableOn_const hs.measure_lt_top.ne), ?_⟩
  intro x hx y
  by_cases hy : y ∈ S
  · rw [indicator_of_mem hy]
    exact hM _
  have he : F (groupDiff n x y) = 0 := by
    by_contra hn
    apply hy
    have hx' : gauge (groupDiff n p x) ≤ A := hA (mem_image_of_mem _ hx)
    have hy' : gauge (groupDiff n x y) ≤ R :=
      hR (mem_image_of_mem gauge (subset_tsupport F hn))
    change gauge (groupDiff n p y) ≤ max 1 (A + R)
    exact (group_triangle n p x y).trans
      ((add_le_add hx' hy').trans (le_max_right _ _))
  rw [indicator_of_notMem hy, he, norm_zero]

theorem continuous_conv (hf : Continuous F) (hk : HasCompactSupport F) :
    Continuous (conv μ F) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨b, hi, hb⟩ := local_domination μ hf hk p
  refine continuousAt_of_dominated (F := fun x y => F (groupDiff n x y))
    (Eventually.of_forall fun x => (section_integrable (μ := μ) hf hk x).aestronglyMeasurable)
    ?_ hi ?_
  · filter_upwards [Metric.closedBall_mem_nhds p zero_lt_one] with x hx
    exact Eventually.of_forall (hb x hx)
  · refine Eventually.of_forall fun q => Continuous.continuousAt ?_
    exact hf.comp ((group_homogeneous n).continuous.comp
      (continuous_id.prodMk continuous_const))

theorem conv_time_derivative (hf : Continuous F) (hf' : HasCompactSupport F)
    (hg : Continuous G) (hg' : HasCompactSupport G)
    (hd : ∀ x t, HasDerivAt (fun v => F (x, v)) (G (x, t)) t)
    (x : Space (n+n)) (t : ℝ) :
    HasDerivAt (fun v => conv μ F (x, v)) (conv μ G (x, t)) t := by
  simpa only [conv, groupConv] using
    derivative_groupConv (μ := μ) hf hf' hg hg' hd x t

theorem dilated_conv_deriv (s : ℝ) (hr : 0 < r)
    (hf : Continuous F) (hf' : HasCompactSupport F)
    (hg : Continuous G) (hg' : HasCompactSupport G)
    (hd : ∀ x t, HasDerivAt (fun v => F (x, v)) (G (x, t)) t)
    (x : Space (n+n)) (t : ℝ) :
    HasDerivAt (fun v => conv μ (dilated s r F) (x, v))
      (conv μ (dilated s r G) (x, t) / r ^ 2) t := by
  have hp (y : Space (n+n)) (u : ℝ) :
      HasDerivAt (fun v => dilated s r F (y, v)) (dilated s r G (y, u) / r ^ 2) u := by
    have h := ((hd (r⁻¹ • y) (r⁻¹ ^ 2 * u)).comp u
      ((hasDerivAt_id' u).const_mul (r⁻¹ ^ 2))).const_mul (r ^ (-s))
    simpa only [Function.comp_def, dilated, scale, div_eq_mul_inv, inv_pow, mul_one,
      mul_assoc] using h
  have h := conv_time_derivative (μ := μ) (G := fun z => dilated s r G z / r ^ 2)
    (continuous_dilated s r hf) (compact_dilated s hr hf')
    ((continuous_dilated s r hg).div_const _)
    ((compact_dilated s hr hg').comp_left (g := fun v : ℝ => v / r ^ 2) (zero_div _))
    hp x t
  simpa only [conv, integral_div] using h

end Convolution

end Parabolic.Odd.Heis
