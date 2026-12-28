-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Inputs.Published
public import Parabolic.ProjectionLimit

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ : ℕ → Measure (Point d)} {ν : Measure (Point d)}

/-- A continuous compact test equal to one on the sphere, with arbitrarily
small integral against a regular measure giving that sphere zero mass. -/
private theorem boundary_majorant (hν : ν.Regular)
    (hbound : ν {p | gauge (par 0 p) = 1} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ ψ : Point d → ℝ, Continuous ψ ∧ HasCompactSupport ψ ∧
      (∀ p, ψ p ∈ Icc (0 : ℝ) 1) ∧ (∀ p ∈ frontier (ball par 0 1), ψ p = 1) ∧
      (∫ p, ψ p ∂ν) < ε := by
  let S := {p : Point d | gauge (par 0 p) = 1}
  have hg : Continuous (fun p : Point d => gauge (par 0 p)) :=
    continuous_gauge.comp (continuous_const.sub continuous_id)
  have hs : IsCompact S := by
    refine (isCompact_closedBall_par (0 : Point d) 1).of_isClosed_subset
      (isClosed_eq hg continuous_const) ?_
    intro p hp
    exact (show gauge (par 0 p) = 1 from hp).le
  have hf : frontier (ball par (0 : Point d) 1) ⊆ S :=
    frontier_lt_subset_eq hg continuous_const
  obtain ⟨U, hSU, ho, hsmall⟩ := Set.exists_isOpen_lt_of_lt S (ENNReal.ofReal ε)
    (hbound.trans_lt (ENNReal.ofReal_pos.mpr hε))
  obtain ⟨ψ, h1, hc, hsub, h01⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hs ho hSU
  refine ⟨ψ, ψ.continuous, hc, h01, fun p hp => h1 (hf hp), ?_⟩
  have hz : ∀ p ∉ U, ψ p = 0 :=
    fun p hp => Function.notMem_support.mp fun hn => hp (hsub (subset_tsupport ψ hn))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  calc
    _ ≤ ‖∫ p in U, ψ p ∂ν‖ := le_trans (le_abs_self _) (Real.norm_eq_abs _).symm.le
    _ ≤ 1 * ν.real U := by
      apply norm_setIntegral_le_of_norm_le_const (hsmall.trans ENNReal.ofReal_lt_top)
      intro p _
      rw [Real.norm_of_nonneg (h01 p).1]
      exact (h01 p).2
    _ < ε := by rw [one_mul]; exact ENNReal.toReal_lt_of_lt_ofReal hsmall

/-- Cutting off inside the unit ball is continuous because the defining
function vanishes on the frontier. The squared error is at most ψ. -/
private theorem boundary_inner_test {ψ : Point d → ℝ} (hc : Continuous ψ)
    (h01 : ∀ p, ψ p ∈ Icc (0 : ℝ) 1) (h1 : ∀ p ∈ frontier (ball par 0 1), ψ p = 1) :
    ∃ χ : Point d → ℝ, Continuous χ ∧ HasCompactSupport χ ∧
      Function.support χ ⊆ ball par 0 2 ∧
      ∀ p, ((ball par 0 1).indicator (fun _ => (1 : ℝ)) p - χ p) ^ 2 ≤ ψ p := by
  let B := ball par (0 : Point d) 1
  let χ := B.indicator (fun p => 1 - ψ p)
  have hs : Function.support χ ⊆ B := by
    intro p hp
    exact by_contra fun h => hp (indicator_of_notMem h _)
  refine ⟨χ, ?_, ?_, ?_, ?_⟩
  · apply continuous_indicator _ (continuous_const.sub hc).continuousOn
    intro p hp
    exact sub_eq_zero.mpr (h1 p hp).symm
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall_par (0 : Point d) 1) ?_
    exact fun p hp => (show gauge (par 0 p) < 1 from hs hp).le
  · exact fun p hp => (show gauge (par 0 p) < 1 from hs hp).trans one_lt_two
  · intro p
    change (B.indicator (fun _ => (1 : ℝ)) p - B.indicator (fun p => 1 - ψ p) p) ^ 2 ≤ ψ p
    by_cases hp : p ∈ B
    · rw [indicator_of_mem hp, indicator_of_mem hp, sub_sub_cancel, sq]
      exact mul_le_of_le_one_right (h01 p).1 (h01 p).2
    · simpa only [indicator_of_notMem hp, sub_zero, zero_pow (by decide : 2 ≠ 0)] using
        (h01 p).1

/-- A single continuous compact test approximates the unit ball indicator
in squared L² error for the limit and eventually for every measure of the
sequence. The only boundary hypothesis is on the limit measure. -/
theorem boundary_approx (hμ : ∀ j, (μ j).Regular) (hν : ν.Regular)
    (hw : Inputs.WeakOn μ ν univ) (hbound : ν {p | gauge (par 0 p) = 1} = 0) :
    ∀ ε : ℝ, 0 < ε → ∃ χ : Point d → ℝ, Continuous χ ∧ HasCompactSupport χ ∧
      Function.support χ ⊆ ball par 0 2 ∧
      (∫ p in ball par 0 2, ((ball par 0 1).indicator (fun _ => (1 : ℝ)) p - χ p) ^ 2 ∂ν) ≤ ε ∧
      ∀ᶠ j in atTop, (∫ p in ball par 0 2,
        ((ball par 0 1).indicator (fun _ => (1 : ℝ)) p - χ p) ^ 2 ∂μ j) ≤ ε := by
  intro ε hε
  obtain ⟨ψ, hc, hcomp, h01, h1, hsmall⟩ := boundary_majorant hν hbound hε
  obtain ⟨χ, hχ, hχc, hχs, hle⟩ := boundary_inner_test hc h01 h1
  let E := fun p : Point d => ((ball par 0 1).indicator (fun _ => (1 : ℝ)) p - χ p) ^ 2
  have hB : MeasurableSet (ball par (0 : Point d) 1) :=
    measurableSet_gauge_mem measurable_uncurry_par measurableSet_Iio _
  have hm : Measurable E :=
    ((measurable_const.indicator hB).sub hχ.measurable).pow_const (2 : ℕ)
  have hn (p) : 0 ≤ E p := sq_nonneg _
  have herr (ρ : Measure (Point d)) (hρ : ρ.Regular) :
      (∫ p in ball par 0 2, E p ∂ρ) ≤ ∫ p, ψ p ∂ρ := by
    have hi : Integrable ψ ρ := hc.integrable_of_hasCompactSupport hcomp
    have hE : Integrable E ρ := by
      refine hi.mono' hm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
      rw [Real.norm_of_nonneg (hn p)]
      exact hle p
    exact (setIntegral_le_integral hE (Eventually.of_forall hn)).trans
      (integral_mono hE hi hle)
  refine ⟨χ, hχ, hχc, hχs, (herr ν hν).trans hsmall.le, ?_⟩
  filter_upwards [(hw ψ hc hcomp (subset_univ _)).eventually_lt_const hsmall] with j hj
  exact (herr (μ j) (hμ j)).trans hj.le

end Parabolic
