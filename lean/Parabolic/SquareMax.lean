-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.ParScalar
public import Parabolic.ForwardMax

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

namespace SquareMax
variable {s M : ℝ}
theorem group_upgrade {n : ℕ} {C : ℝ} (hl : Inputs.HLYY11i (groupDiff n))
    (hs : 0 < s) (hC : 0 < C) (hM : 0 < M) :
    ∃ P : ℝ, 0 < P ∧ ∀ μ : Measure (Point (n+n)), ADR (groupDiff n) s C μ →
      Annular (groupDiff n) μ (scalar s) M → MaxBound (groupDiff n) μ (scalar s) P := by
  obtain ⟨N,hm⟩ := group_metricData n
  obtain ⟨B,hB,hscalar⟩ := scalar_group_kernel_bounds n s
  obtain ⟨z,hsep⟩ := ForwardMax.group_centers n
  have hneg : ∀ p, groupDiff n 0 p = -p := by
    intro p
    apply Prod.ext <;> simp [groupDiff]
  exact ForwardMax.scalar_uniform (group_homogeneous n) groupDiff_zero_right hneg hm hl z hsep
    hs hC hB hM ⟨measurable_scalar s,hscalar⟩ (fun _ ha => scalar_scale s ha)

end SquareMax
/-- Uniform maximal version of the group square-to-scalar implication. -/
theorem uniform_group_scalar_max {n k : ℕ} {s C M : ℝ} {S : Set (Measure (Point (n+n)))}
    (hc : Inputs.Cao43_44On n k S) (ha : Inputs.AH123On n S)
    (hl : Inputs.HLYY11i (groupDiff n)) (hn : 0 < n) (hk : k < n+n)
    (hs : s = (k:ℝ)+2) (hC : 0 < C) (hM : 0 < M) :
    ∃ P : ℝ, 0 < P ∧ ∀ μ ∈ S, ADR (groupDiff n) s C μ →
      Square (groupDiff n) μ s k M → MaxBound (groupDiff n) μ (scalar s) P := by
  have hp : 0 < s := by rw [hs]; positivity
  obtain ⟨L,hL,hann⟩ := uniform_group_scalar hc ha hn hk hs hC hM
  obtain ⟨P,hP,hmax⟩ := SquareMax.group_upgrade hl hp hC hL
  exact ⟨P,hP,fun μ hmem hμ hsq => hmax μ hμ (hann μ hmem hμ hsq)⟩

/-- The parabolic maximal estimate with the same constant as on the lifted family. -/
theorem square_to_scalar_max {d k : ℕ} {C M : ℝ}
    (hc : Inputs.Cao43_44On d k (range (lifted (d := d))))
    (ha : Inputs.AH123On d (range (lifted (d := d))))
    (hl : Inputs.HLYY11i (groupDiff d)) (hk : k < d) (hC : 0 < C) (hM : 0 < M) :
    let s := (k:ℝ)+2
    ∃ P : ℝ, 0 < P ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      Square par μ s k M → MaxBound par μ (scalar s) P := by
  intro s
  obtain ⟨P,hP,h⟩ := uniform_group_scalar_max hc ha hl (by omega) (by omega)
    (show s = (k:ℝ)+2 from rfl) hC hM
  exact ⟨P,hP,fun μ hμ hsq => (h (lifted μ) ⟨μ,rfl⟩ hμ.lifted hsq.lifted).scalar_subgroup_pull⟩


end Parabolic
