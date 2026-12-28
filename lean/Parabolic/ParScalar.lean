-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Subgroup
public import Parabolic.EmbedOps

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic
variable {d k : ℕ} {s M C : ℝ} {μ : Measure (Point d)}

theorem Annular.scalar_subgroup_pull (h : Annular (groupDiff d) (lifted μ) (scalar s) M) :
    Annular par μ (scalar s) M :=
  Annular.scalar_of_map_linearChart (L := firstBlock d) h subgroup_diff

theorem MaxBound.scalar_subgroup_pull (h : MaxBound (groupDiff d) (lifted μ) (scalar s) M) :
    MaxBound par μ (scalar s) M :=
  MaxBound.scalar_of_map_linearChart (L := firstBlock d) h subgroup_diff

/-- Geometric to scalar implication. Only the uniform comparisons and
testing theorem on lifted measures are required. -/
theorem square_to_scalar (hc : Inputs.Cao43_44On d k (range (lifted (d := d))))
    (ha : Inputs.AH123On d (range (lifted (d := d)))) (hk : k < d)
    (hC : 0 < C) (hM : 0 < M) :
    let s := (k:ℝ)+2
    ∃ P : ℝ, 0 < P ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      Square par μ s k M → Annular par μ (scalar s) P := by
  intro s
  obtain ⟨P,hP,h⟩ := uniform_group_scalar hc ha (by omega) (by omega)
    (show s = (k:ℝ)+2 from rfl) hC hM
  exact ⟨P,hP,fun μ hμ hsq => (h (lifted μ) ⟨μ,rfl⟩ hμ.lifted hsq.lifted).scalar_subgroup_pull⟩

theorem square_to_hsdc (hc : Inputs.Cao43_44On d k (range (lifted (d := d))))
    (ha : Inputs.AH123On d (range (lifted (d := d)))) (hj : Inputs.ProductLimit (par : Diff d))
    (hk : k < d) (hC : 0 < C) (hM : 0 < M) :
    let s := (k:ℝ)+2
    ∃ ε G : ℝ, 0 < ε ∧ 0 < G ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      Square par μ s k M → HSDC par μ s C k ε G := by
  intro s
  obtain ⟨P,hP,h⟩ := square_to_scalar hc ha hk hC hM
  obtain ⟨ε,G,hε,hG,hq⟩ := par_hsdc_of_scalar hj k hC hP
  exact ⟨ε,G,hε,hG,fun μ hμ hsq => hq μ hμ (h μ hμ hsq)⟩

end Parabolic
