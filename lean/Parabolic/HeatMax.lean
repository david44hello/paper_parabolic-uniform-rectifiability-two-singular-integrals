-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeatSmooth
public import Parabolic.ParScalar

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic
variable {d : ℕ} {s B M C : ℝ} {μ : Measure (Point d)}

theorem evenHeat_group_bounds (d : ℕ) (s : ℝ) :
    ∃ B : ℝ, 0 < B ∧ GroupKernelBounds d s (evenHeat s) B := by
  apply group_kernel_bounds_of_homogeneous
  · intro z hz
    exact contDiffAt_one_evenHeat s (mt (gauge_eq_zero_iff z).mpr hz.ne')
  · intro a ha z
    exact evenHeat_scale s ha z

theorem evenHeat_standard (h : GroupKernelBounds d s (evenHeat s) B) (i : Fin (d+d)) :
    Inputs.StandardKernel (groupDiff d) s B (fun z => evenHeat s z i) := by
  refine ⟨(PiLp.continuous_apply 2 _ i).measurable.comp (measurable_evenHeat s),?_⟩
  intro x y z hxy hnear
  obtain ⟨h₁,h₂,h₃⟩ := h x y z hxy hnear
  refine ⟨(PiLp.norm_apply_le _ i).trans h₁, ?_, ?_⟩
  · exact (PiLp.norm_apply_le (_ - _) i).trans h₂
  · exact (PiLp.norm_apply_le (_ - _) i).trans h₃

/-- The time-even heat kernel needs only the annular estimate for the
qualitative maximal conclusion. No geometric square bound is used. -/
theorem evenHeat_maximal (hh : Inputs.HLYY11i (groupDiff d)) (hd : 0 < d)
    (hs : 0 < s) (hM : 0 < M) (hμ : ADR par s C μ) (h : Annular par μ (evenHeat s) M) :
    ∃ L : ℝ, 0 < L ∧ MaxBound par μ (evenHeat s) L := by
  obtain ⟨N,hn⟩ := group_metricData d
  obtain ⟨B,hB,hK⟩ := evenHeat_group_bounds d s
  have h' : Annular (groupDiff d) (lifted μ) (evenHeat s) M := by
    rw [lifted,subgroup,annular_map_linearChart_iff (L := firstBlock d) subgroup_diff,
      evenHeat_comp_linearChart,annular_linearIsometry_comp_iff]
    exact h
  obtain ⟨L,hL,hl⟩ := vector_max_of_annular (group_homogeneous d) hn hh hs hμ.lifted
    hB hM (show 0 < d+d by omega) (measurable_evenHeat s) (evenHeat_standard hK) h'
  exact ⟨L,hL,MaxBound.evenHeat_of_map_linearChart (L := firstBlock d) hl subgroup_diff⟩

end Parabolic
