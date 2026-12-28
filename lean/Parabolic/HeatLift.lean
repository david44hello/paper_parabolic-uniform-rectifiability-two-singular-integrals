-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeatRemainder

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

open scoped ContDiff
namespace Meridian
variable {d k : ℕ} {s C M : ℝ}

theorem block_coordinate (i : Fin d) (x : Space d) :
    firstBlock d x (Fin.castAdd d i) = x i := by
  simp only [firstBlock, LinearIsometry.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    WithLp.ofLp_toLp, Fin.addCases_left]

theorem lift_remainderA (s c : ℝ) (i : Fin d) :
    remainderA s c (Fin.castAdd d i) ∘ subgroup d = remainderA s c i := by
  funext z
  simp only [Function.comp_apply, remainderA, caoA, evenHeat, PiLp.smul_apply, gauge,
    subgroup, linearChart, LinearIsometry.norm_map, block_coordinate, heat]

theorem lift_remainderB (s c : ℝ) (i : Fin d) :
    remainderB s c (Fin.castAdd d i) ∘ subgroup d = remainderB s c i := by
  funext z
  simp only [Function.comp_apply, remainderB, caoB, forwardHeat, evenHeat, PiLp.smul_apply,
    gauge, subgroup, linearChart, LinearIsometry.norm_map, block_coordinate, heat]
  by_cases ht : 0 < z.2 <;> simp only [ht, ite_true, ite_false, PiLp.smul_apply, block_coordinate, PiLp.zero_apply]

/-- The lifted family gives one positive bound for all coordinates at once. -/
theorem lift_uniform (hk : k < d)
    (K : Fin d → Point d → ℝ) (H : Fin (d+d) → Point (d+d) → ℝ)
    (he : ∀ i, H (Fin.castAdd d i) ∘ subgroup d = K i)
    (hu : ∀ i : Fin (d+d), ∃ P : ℝ, 0 < P ∧ ∀ ν ∈ range (lifted (d := d)),
      ADR (groupDiff d) s C ν → Square (groupDiff d) ν s k M →
      Annular (groupDiff d) ν (H i) P) :
    ∃ P : ℝ, 0 < P ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      Square par μ s k M → ∀ i : Fin d, Annular par μ (K i) P := by
  choose p hp hb using hu
  let g := fun i : Fin d => p (Fin.castAdd d i)
  have hpos (i) : 0 ≤ g i := (hp _).le
  have : Nonempty (Fin d) := ⟨⟨k,hk⟩⟩
  refine ⟨∑ i, g i, Finset.sum_pos (fun _ _ => hp _) Finset.univ_nonempty, ?_⟩
  intro μ hμ hs i
  have hh := hb (Fin.castAdd d i) (lifted μ) ⟨μ,rfl⟩ hμ.lifted hs.lifted
  have ht := Annular.of_map_linearChart (L := firstBlock d) hh subgroup_diff
  rw [← he i]
  exact ht.increase (Finset.single_le_sum (f := g) (fun j _ => hpos j) (Finset.mem_univ i))

theorem even_remainder (hc : Inputs.Cao43_44On d k (range (lifted (d := d))))
    (ha : Inputs.AH123On d (range (lifted (d := d))))
    (hb : Inputs.AH123AntiOn d (range (lifted (d := d))))
    (hk : k < d) (hC : 0 < C) (hM : 0 < M) :
    let s := (k:ℝ)+2
    ∃ P : ℝ, 0 < P ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      Square par μ s k M → ∀ i : Fin d, Annular par μ (remainderA s (coefficient k s) i) P := by
  intro s
  exact lift_uniform hk _ _ (lift_remainderA s (coefficient k s))
    (even_remainder_group hc ha hb hk hC hM)

end Meridian

end Parabolic
