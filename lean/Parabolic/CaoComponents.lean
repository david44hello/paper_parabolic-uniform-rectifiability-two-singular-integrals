-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Subgroup
public import Parabolic.EmbedOps
public import Parabolic.VectorMax

@[expose] public section
open MeasureTheory Set
noncomputable section
namespace Parabolic

variable {d k : ℕ} {s C M : ℝ} {μ : Measure (Point d)}

def caoA (s : ℝ) (z : Point d) : Space d :=
  (‖z.1‖ ^ 2 / gauge z ^ (s + 3)) • z.1

def caoB (s : ℝ) (z : Point d) : Space d :=
  (4 * z.2 / gauge z ^ (s + 3)) • z.1

/-- On the subgroup, the spatial vector occupies the first block and
its rotation occupies the second block with positive sign. -/
theorem horizontal_subgroup_components (s : ℝ) (z : Point d) (i : Fin d) :
    horizontal s (subgroup d z) (Fin.castAdd d i) = caoA s z i ∧
    horizontal s (subgroup d z) (Fin.natAdd d i) = caoB s z i := by
  have hl : firstBlock d z.1 (Fin.castAdd d i) = z.1 i := by
    simp only [firstBlock, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp, Fin.addCases_left]
  have hr : firstBlock d z.1 (Fin.natAdd d i) = 0 := by
    simp only [firstBlock, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      WithLp.ofLp_toLp, Fin.addCases_right]
  simp only [horizontal, gauge_subgroup]
  simp only [caoA, caoB, subgroup, linearChart,
    LinearIsometry.norm_map, PiLp.smul_apply, PiLp.add_apply, rotate_left, rotate_right,
    hl, hr, smul_eq_mul, div_eq_mul_inv]
  constructor <;> ring

theorem Annular.cao_components_subgroup_pull
    (h : Annular (groupDiff d) (lifted μ) (horizontal s) M) (i : Fin d) :
    Annular par μ (fun z => caoA s z i) M ∧ Annular par μ (fun z => caoB s z i) M := by
  have hp : Annular par μ (horizontal s ∘ subgroup d) M :=
    Annular.of_map_linearChart (L := firstBlock d) h subgroup_diff
  constructor
  · simpa only [Function.comp_apply, fun z => (horizontal_subgroup_components s z i).1]
      using hp.coord (Fin.castAdd d i)
  · simpa only [Function.comp_apply, fun z => (horizontal_subgroup_components s z i).2]
      using hp.coord (Fin.natAdd d i)

/-- A single Cao bound on lifted measures controls both families of
real kernels with the same constant for every coordinate. -/
theorem square_to_cao_components (hc : Inputs.CaoForwardOn d k (range (lifted (d := d))))
    (hk : k < d) (hC : 0 < C) (hM : 0 < M) :
    let s := (k : ℝ) + 2
    ∃ P : ℝ, 0 < P ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      Square par μ s k M → ∀ i : Fin d,
        Annular par μ (fun z => caoA s z i) P ∧ Annular par μ (fun z => caoB s z i) P := by
  intro s
  obtain ⟨P, hP, h⟩ := hc C M hC hM (by omega) (by omega)
  refine ⟨P, hP, ?_⟩
  intro μ hμ hsq
  exact (h (lifted μ) ⟨μ, rfl⟩ hμ.lifted hsq.lifted).cao_components_subgroup_pull

end Parabolic
