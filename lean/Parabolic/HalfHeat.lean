-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddHeat
public import Parabolic.Upgrade

@[expose] public section
open MeasureTheory
noncomputable section
namespace Parabolic

variable {d : ℕ} {C : ℝ}

/-- The scalar odd-kernel hypothesis gives an annular bound for the full
time-even heat kernel. The component maxima may have different bounds. -/
theorem even_of_odd (μ : Measure (Point d)) (s : ℝ) (hs : 0 < s) (hμ : ADR par s C μ)
    (h : ∀ (B : ℕ → ℝ) (K : Point d → ℝ), OddClass s B K →
      ∃ M : ℝ, 0 < M ∧ MaxBound par μ K M) :
    ∃ P : ℝ, 0 < P ∧ Annular par μ (evenHeat s) P := by
  obtain ⟨B, _, he, _⟩ := exists_heat_oddClass d s
  choose M hM hm using fun i => h B _ (he i)
  let L := ∑ i, M i
  have hcoord (i : Fin d) : MaxBound par μ (fun z => evenHeat s z i) L :=
    (hm i).mono (Finset.single_le_sum (f := M) (fun j _ => (hM j).le) (Finset.mem_univ i))
  have := hμ.sigmaFinite
  have hv := MaxBound.of_coord measurable_uncurry_par (measurable_evenHeat (d := d) s) hcoord
  refine ⟨2 * max s (d * L), mul_pos zero_lt_two (lt_max_of_lt_left hs), ?_⟩
  exact max_to_annular measurable_uncurry_par (measurable_evenHeat s)
    (hv.mono (le_max_right _ _))

end Parabolic
