-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.PlaneZero

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic
variable {n : ℕ} {μ : Measure (Point (n+n))} [IsLocallyFiniteMeasure μ]
  {F G : Point (n+n) → ℝ}

def groupConv (μ : Measure (Point (n+n))) (H : Point (n+n) → ℝ) (p : Point (n+n)) : ℝ :=
  ∫ q, H (groupDiff n p q) ∂μ

theorem group_section_integrable (hf : Continuous F) (hs : HasCompactSupport F)
    (p : Point (n+n)) : Integrable (fun q => F (groupDiff n p q)) μ :=
  (hf.comp (group_right_closed p).continuous).integrable_of_hasCompactSupport
    (hs.comp_isClosedEmbedding (group_right_closed p))

/-- A compact family of translates has a common integrable majorant. -/
theorem group_local_domination (μ : Measure (Point (n+n))) [IsLocallyFiniteMeasure μ]
    (hf : Continuous F) (hs : HasCompactSupport F) (p : Point (n+n)) :
    ∃ b : Point (n+n) → ℝ, Integrable b μ ∧
      ∀ x ∈ Metric.closedBall p 1, ∀ y, ‖F (groupDiff n x y)‖ ≤ b y := by
  let T := fun z : Point (n+n) × Point (n+n) => groupDiff n (-z.1) (-z.2)
  let S := T '' ((tsupport F) ×ˢ Metric.closedBall p 1)
  have hT : Continuous T :=
    (group_homogeneous n).continuous.comp (continuous_fst.neg.prodMk continuous_snd.neg)
  have hS : IsCompact S := ((show IsCompact (tsupport F) from hs).prod
    (isCompact_closedBall p 1)).image hT
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuous hf
  refine ⟨S.indicator (fun _ => M), (integrable_indicator_iff hS.measurableSet).mpr
    (integrableOn_const hS.measure_lt_top.ne), ?_⟩
  intro x hx y
  by_cases hy : y ∈ S
  · rw [indicator_of_mem hy]
    exact hM _
  rw [indicator_of_notMem hy]
  have he : F (groupDiff n x y) = 0 := by
    by_contra hn
    apply hy
    refine ⟨(groupDiff n x y,x),⟨subset_tsupport F hn,hx⟩,?_⟩
    change groupDiff n (-(groupDiff n x y)) (-x) = y
    rw [← groupDiff_comm_neg y x]
    exact group_invertibleTranslations n y x
  rw [he, norm_zero]

theorem continuous_groupConv (hf : Continuous F) (hs : HasCompactSupport F) :
    Continuous (groupConv μ F) := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨b,hi,hb⟩ := group_local_domination μ hf hs p
  refine continuousAt_of_dominated (F := fun x y => F (groupDiff n x y))
    (Eventually.of_forall fun x => (group_section_integrable (μ := μ) hf hs x).aestronglyMeasurable)
    ?_ hi ?_
  · filter_upwards [Metric.closedBall_mem_nhds p zero_lt_one] with x hx
    exact Eventually.of_forall (hb x hx)
  · refine Eventually.of_forall fun q => Continuous.continuousAt ?_
    exact hf.comp ((group_homogeneous n).continuous.comp (continuous_id.prodMk continuous_const))

/-- Differentiation in the central variable commutes with convolution
for compactly supported continuous functions and derivatives. -/
theorem derivative_groupConv (hf : Continuous F) (hs : HasCompactSupport F)
    (hg : Continuous G) (ht : HasCompactSupport G)
    (hd : ∀ x t, HasDerivAt (fun u => F (x,u)) (G (x,t)) t)
    (x : Space (n+n)) (t : ℝ) :
    HasDerivAt (fun u => groupConv μ F (x,u)) (groupConv μ G (x,t)) t := by
  obtain ⟨b,hi,hb⟩ := group_local_domination μ hg ht (x,t)
  let U := (fun u : ℝ => (x,u)) ⁻¹' Metric.closedBall (x,t) 1
  have hU : U ∈ 𝓝 t := (continuous_const.prodMk continuous_id).continuousAt.preimage_mem_nhds
    (Metric.closedBall_mem_nhds _ zero_lt_one)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun u y => F (groupDiff n (x,u) y))
    (F' := fun u y => G (groupDiff n (x,u) y)) hU
    (Eventually.of_forall fun u => (group_section_integrable hf hs (x,u)).aestronglyMeasurable)
    (group_section_integrable hf hs _)
    (group_section_integrable hg ht _).aestronglyMeasurable
    (Eventually.of_forall fun y u hu => hb (x,u) hu y) hi ?_).2
  refine Eventually.of_forall fun y u _ => ?_
  let c := inner ℝ (rotate y.1) x / 2
  have h := (hd (x-y.1) (u-y.2-c)).comp u
    (((hasDerivAt_id' u).sub_const y.2).sub_const c)
  simpa only [Function.comp_def, groupDiff, mul_one, c] using h

end Parabolic
