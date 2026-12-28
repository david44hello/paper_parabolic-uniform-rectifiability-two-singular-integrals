-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.EmbedBeta

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Parabolic

variable {k d : ℕ}

/-- The unit operator ball is compact. The limit still preserves every
norm, including when the source space is zero-dimensional. -/
theorem linearIsometry_subsequence_opNorm (L : ℕ → Space k →ₗᵢ[ℝ] Space d) :
    ∃ (φ : ℕ → ℕ) (U : Space k →ₗᵢ[ℝ] Space d), StrictMono φ ∧
      Tendsto (fun j => (L (φ j)).toContinuousLinearMap) atTop (𝓝 U.toContinuousLinearMap) := by
  let T := fun j => (L j).toContinuousLinearMap
  have hb (j) : T j ∈ Metric.closedBall (0 : Space k →L[ℝ] Space d) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (L j).norm_toContinuousLinearMap_le
  obtain ⟨P, _, φ, hφ, ht⟩ := (isCompact_closedBall (0 : Space k →L[ℝ] Space d) 1).isSeqCompact hb
  have hn (y : Space k) : ‖P y‖ = ‖y‖ := by
    have hy : Tendsto (fun j => L (φ j) y) atTop (𝓝 (P y)) :=
      ((ContinuousLinearMap.apply ℝ (Space d) y).continuous.tendsto P).comp ht
    refine tendsto_nhds_unique hy.norm ?_
    simp only [LinearIsometry.norm_map]
    exact tendsto_const_nhds
  let U : Space k →ₗᵢ[ℝ] Space d := { P.toLinearMap with norm_map' := hn }
  exact ⟨φ, U, hφ, ht⟩

theorem linearIsometry_subsequence (L : ℕ → Space k →ₗᵢ[ℝ] Space d) :
    ∃ (φ : ℕ → ℕ) (U : Space k →ₗᵢ[ℝ] Space d), StrictMono φ ∧
      ∀ y, Tendsto (fun j => L (φ j) y) atTop (𝓝 (U y)) := by
  obtain ⟨φ, U, hφ, ht⟩ := linearIsometry_subsequence_opNorm L
  refine ⟨φ, U, hφ, fun y => ?_⟩
  exact ((ContinuousLinearMap.apply ℝ (Space d) y).continuous.tendsto U.toContinuousLinearMap).comp ht

variable {L : ℕ → Space k →ₗᵢ[ℝ] Space d} {U : Space k →ₗᵢ[ℝ] Space d}
  {a : ℕ → Space d}

/-- All translated pullbacks of a fixed compact set fit in one ball
of the parameter space, independently of the isometries. -/
theorem translated_chart_bound (ha : Tendsto a atTop (𝓝 0))
    {K : Set (Point d)} (hK : IsCompact K) :
    ∃ R : ℝ, ∀ j (V : Space k →ₗᵢ[ℝ] Space d) (z : Point k),
      (a j + V z.1, z.2) ∈ K → z ∈ Metric.closedBall (0 : Point k) R := by
  let b := fun j => ((a j, 0) : Point d)
  have hb : Tendsto b atTop (𝓝 0) := ha.prodMk_nhds tendsto_const_nhds
  obtain ⟨A, hA⟩ := hb.isCompact_insert_range.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn continuous_id.continuousOn
  refine ⟨B + A, ?_⟩
  intro j V z hz
  have hj : ‖b j‖ ≤ A := hA _ (mem_insert_of_mem _ (mem_range_self j))
  have he : (a j + V z.1, z.2) - b j = linearChart V z := by
    simp [b, linearChart, Prod.mk_sub_mk]
  rw [Metric.mem_closedBall, ← (isometry_linearChart V).dist_eq,
    show linearChart V 0 = 0 by simp [linearChart], dist_zero_right, ← he]
  exact (norm_sub_le _ _).trans (add_le_add (hB _ hz) hj)

/-- Convergence against compactly supported continuous tests for varying
isometric charts with translations tending to zero. -/
theorem tendsto_plane_integral
    (hL : ∀ y, Tendsto (fun j => L j y) atTop (𝓝 (U y)))
    (ha : Tendsto a atTop (𝓝 0)) (f : Point d → ℝ)
    (hf : Continuous f) (hc : HasCompactSupport f) :
    Tendsto (fun j => ∫ z : Point k, f (a j + L j z.1, z.2)) atTop
      (𝓝 (∫ z : Point k, f (U z.1, z.2))) := by
  obtain ⟨R, hR⟩ := translated_chart_bound (k := k) ha (show IsCompact (tsupport f) from hc)
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuous hf
  let S := Metric.closedBall (0 : Point k) R
  have hS : IsCompact S := isCompact_closedBall _ _
  have hi : Integrable (S.indicator fun _ => M) volume :=
    (integrable_indicator_iff hS.measurableSet).mpr (integrableOn_const hS.measure_lt_top.ne)
  refine tendsto_integral_of_dominated_convergence _ ?_ hi ?_ ?_
  · intro j
    exact (hf.comp ((continuous_const.add ((L j).continuous.comp continuous_fst)).prodMk
      continuous_snd)).aestronglyMeasurable
  · intro j
    refine Eventually.of_forall fun z => ?_
    by_cases hz : z ∈ S
    · rw [indicator_of_mem hz]
      exact hM _
    have he : f (a j + L j z.1, z.2) = 0 :=
      by_contra fun hn => hz (hR j (L j) z (subset_tsupport f hn))
    rw [indicator_of_notMem hz, he, norm_zero]
  · refine Eventually.of_forall fun z => ?_
    have ht : Tendsto (fun j => a j + L j z.1) atTop (𝓝 (U z.1)) := by
      simpa only [zero_add] using ha.add (hL z.1)
    exact (hf.tendsto (U z.1, z.2)).comp (ht.prodMk_nhds tendsto_const_nhds)

end Parabolic
