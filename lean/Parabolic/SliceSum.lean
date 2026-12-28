-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Slice
public import Parabolic.TimeShells

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Parabolic

/-- For every target L choose one lower radius a, valid for all evaluation
points of the inner cylinder where the local growth bounds hold. -/
theorem large_slice_sum {j : ℕ} {s C R : ℝ} (hs : (j:ℝ) < s)
    (hs' : s < (j:ℝ)+2) (hC : 0 < C) (hR : 0 < R)
    (γ : Measure ℝ) [IsLocallyFiniteMeasure γ] (L : ℝ) :
    ∃ a : ℝ, 0 < a ∧ a < 10*R ∧ ∀ p ∈ cylinder j R,
      (∀ r : ℝ, 0 < r → r < 5*R →
        ENNReal.ofReal (r ^ s / C) ≤ (volume.prod γ) (ball par p r) ∧
        (volume.prod γ) (ball par p r) ≤ ENNReal.ofReal (C * r ^ s)) →
      Integrable (slice s R a p) (γ.restrict (times (2*R))) →
      L ≤ ∫ u in times (2*R), slice s R a p u ∂γ := by
  obtain ⟨C',hc',hg⟩ := time_box_estimate hs.le hC
  obtain ⟨A,c,hA,hc,hprof⟩ := slice_bounds hs hs'
  let α := (s - (j:ℝ))/2
  have hα : 0 < α := by unfold α; linarith
  let ν := γ.restrict (times (2*R))
  have hfin : IsFiniteMeasure ν := by
    constructor
    rw [show ν = γ.restrict (times (2*R)) from rfl, Measure.restrict_apply_univ]
    exact (measure_mono Ioo_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top
  let E := A * R ^ ((j:ℝ)-s)
  have hE : 0 ≤ E := by unfold E; positivity
  obtain ⟨a,ha,haR,h⟩ := uniform_time_shells (s := s) (j := j) (V := ν.real univ)
    hα (by unfold α; ring) hc' (sq_pos_of_pos hR) hc hE hA.le L
  have hsmall : a < 10*R := by nlinarith
  refine ⟨a,ha,hsmall,?_⟩
  intro p hp hball hi
  have hb := hg γ R hR p.1 p.2 hp.2 hball
  refine h ν le_rfl p.2 _ hi hb ?_ ?_
  · filter_upwards [ae_restrict_mem (μ := γ) (show MeasurableSet (times (2*R)) from measurableSet_Ioo)]
      with u hu
    intro _
    exact (hprof R a hR ha p hp u hu).1
  · filter_upwards [ae_restrict_mem (μ := γ) (show MeasurableSet (times (2*R)) from measurableSet_Ioo)]
      with u hu
    exact (hprof R a hR ha p hp u hu).2
end Parabolic
