-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.MainResult
public import Parabolic.OddHeat
public import Parabolic.Upgrade

@[expose] public section
open MeasureTheory Set
noncomputable section
namespace Parabolic

/-- One odd-class bound applies to all coordinates of both heat kernels.
Assembling coordinates costs a factor d, and annuli cost a factor two. -/
theorem heat_from_odd {d k : ℕ} {C M : ℝ} (ha : Inputs.AHPar d)
    (hc : Inputs.CaoBestOn d k (range (lifted (d := d)))) (hu : Inputs.HLYYUniform d)
    (hk : k < d) (hC : 0 < C) (hM : 0 < M) :
    let s : ℝ := (k : ℝ) + 2
    ∃ P : ℝ, 0 < P ∧ ∀ μ : Measure (Point d), ADR par s C μ → Square par μ s k M →
      Annular par μ (forwardHeat s) P ∧ Annular par μ (evenHeat s) P ∧
      MaxBound par μ (forwardHeat s) P ∧ MaxBound par μ (evenHeat s) P := by
  intro s
  obtain ⟨B, _, heven, hforward⟩ := exists_heat_oddClass d s
  obtain ⟨L, hL, hodd⟩ := square_to_odd ha hc hu hk hC hM B
  have hd : 0 < d := by omega
  refine ⟨2 * ((d : ℝ) * L), by positivity, ?_⟩
  intro μ hμ hsq
  have := hμ.sigmaFinite
  have hf : MaxBound par μ (forwardHeat s) ((d : ℝ) * L) :=
    MaxBound.of_coord measurable_uncurry_par (measurable_forwardHeat s)
      (fun i => hodd μ hμ hsq _ (hforward i))
  have he : MaxBound par μ (evenHeat s) ((d : ℝ) * L) :=
    MaxBound.of_coord measurable_uncurry_par (measurable_evenHeat s)
      (fun i => hodd μ hμ hsq _ (heven i))
  have hle : (d : ℝ) * L ≤ 2 * ((d : ℝ) * L) :=
    le_mul_of_one_le_left (by positivity) one_le_two
  exact ⟨max_to_annular measurable_uncurry_par (measurable_forwardHeat s) hf,
    max_to_annular measurable_uncurry_par (measurable_evenHeat s) he,
    hf.mono hle, he.mono hle⟩

end Parabolic
