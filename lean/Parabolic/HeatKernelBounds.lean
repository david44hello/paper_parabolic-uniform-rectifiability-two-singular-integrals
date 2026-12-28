-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeatMax
public import Parabolic.OddHeat

@[expose] public section
namespace Parabolic

variable {d : ℕ} {s B : ℝ}

/-- Restrict the group estimates to the first spatial block. Both the
gauge of the difference and the norm of the output are preserved, so
each real component inherits the same constant in both regularity bounds. -/
theorem GroupKernelBounds.par_standard_of_firstBlock
    {K : Point (d+d) → Space (d+d)} {k : Point d → Space d}
    (hK : GroupKernelBounds d s K B)
    (hcomp : K ∘ linearChart (firstBlock d) = firstBlock d ∘ k)
    (hm : Measurable k) (i : Fin d) :
    Inputs.StandardKernel par s B (fun z : Point d => k z i) := by
  have hpull (w : Point d) : K (subgroup d w) = firstBlock d (k w) :=
    congrFun hcomp w
  refine ⟨(PiLp.continuous_apply 2 _ i).measurable.comp hm, ?_⟩
  intro x y z hxy hnear
  have h := hK (subgroup d x) (subgroup d y) (subgroup d z)
  simp only [subgroup_diff, gauge_subgroup, hpull] at h
  obtain ⟨h₁, h₂, h₃⟩ := h hxy hnear
  rw [(firstBlock d).norm_map] at h₁
  rw [← map_sub, (firstBlock d).norm_map] at h₂ h₃
  refine ⟨(PiLp.norm_apply_le _ i).trans h₁, ?_, ?_⟩
  · exact (PiLp.norm_apply_le (_ - _) i).trans h₂
  · exact (PiLp.norm_apply_le (_ - _) i).trans h₃

/-- A single standard kernel constant for all time-even heat coordinates. -/
theorem evenHeat_par_standard (d : ℕ) (s : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ i : Fin d,
      Inputs.StandardKernel par s B (fun z : Point d => evenHeat s z i) := by
  obtain ⟨B, hB, hK⟩ := evenHeat_group_bounds d s
  exact ⟨B, hB, hK.par_standard_of_firstBlock (evenHeat_comp_linearChart (firstBlock d) s)
    (measurable_evenHeat s)⟩

/-- The common group estimate applies also to the smooth one-sided kernel. -/
theorem forwardHeat_group_bounds (d : ℕ) (s : ℝ) :
    ∃ B : ℝ, 0 < B ∧ GroupKernelBounds d s (forwardHeat s) B :=
  group_kernel_bounds_of_homogeneous
    (fun z hz => contDiffAt_one_forwardHeat s (mt (gauge_eq_zero_iff z).mpr hz.ne'))
    (fun _ ha => forwardHeat_scale s ha)

theorem forwardHeat_par_standard (d : ℕ) (s : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ i : Fin d,
      Inputs.StandardKernel par s B (fun z : Point d => forwardHeat s z i) := by
  obtain ⟨B, hB, hK⟩ := forwardHeat_group_bounds d s
  exact ⟨B, hB, hK.par_standard_of_firstBlock (forwardHeat_comp_linearChart (firstBlock d) s)
    (measurable_forwardHeat s)⟩

end Parabolic
