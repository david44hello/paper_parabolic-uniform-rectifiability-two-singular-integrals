-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.LowCodimension

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d : ℕ} {s C M : ℝ}

/-- All three annular bounds in Theorem 1.1 follow from each criterion,
with a single bound also for the three maximal truncations. The time
projection conclusion and general smooth class are separate questions. -/
theorem criterion_operators (hh : Inputs.HLYY11i (groupDiff d))
    (hj : Inputs.ProductLimit (par : Diff d)) (hg : ∀ k < d, Inputs.Cao31 d k)
    (hr : ∀ k < d, Inputs.CaoForwardOn d k (range (lifted (d := d))))
    (hc : ∀ k < d, Inputs.Cao43_44On d k (range (lifted (d := d))))
    (ha : Inputs.AH123On d (range (lifted (d := d))))
    (hb : Inputs.AH123AntiOn d (range (lifted (d := d))))
    (hd : 0 < d) (hs : 0 < s) (hs' : s < (d:ℝ)+2) (hC : 0 < C) (hM : 0 < M) :
    ∃ N : ℝ, 0 < N ∧ ∀ μ : Measure (Point d), ADR par s C μ → Criterion μ s M →
      Geometric μ s N ∧ Annular par μ (forwardHeat s) N ∧ Annular par μ (evenHeat s) N ∧
      Annular par μ (scalar s) N ∧ MaxBound par μ (scalar s) N ∧
      MaxBound par μ (forwardHeat s) N ∧ MaxBound par μ (evenHeat s) N := by
  obtain ⟨G,hG,hgeom⟩ := criterion_geometric hh hj hg hd hs hs' hC hM
  by_cases hex : ∃ k : ℕ, k < d ∧ s = (k:ℝ)+2
  · obtain ⟨k,hk,rfl⟩ := hex
    obtain ⟨H,hH,hheat⟩ := square_to_heat (hr k hk) (hc k hk) ha hb hk hC hG
    obtain ⟨S,hS,hscalar⟩ := square_to_scalar (hc k hk) ha hk hC hG
    obtain ⟨L,hL,hmax⟩ := square_to_scalar_max (hc k hk) ha hh hk hC hG
    obtain ⟨P,hP,hp⟩ := forwardHeat_maximal hh hd hs hC hH
    obtain ⟨Q,hQ,hq⟩ := evenHeat_maximal_uniform hh hd hs hC hH
    let N := G + H + S + L + P + Q
    refine ⟨N,by unfold N; positivity,?_⟩
    intro μ hμ h
    obtain ⟨j,_,hj',hSq⟩ := hgeom μ hμ h
    have heq : j = k := by exact_mod_cast (by linarith : (j:ℝ) = k)
    subst j
    obtain ⟨hf,he⟩ := hheat μ hμ hSq
    have hu := hscalar μ hμ hSq
    have hm := hmax μ hμ hSq
    have hHN : H ≤ N := by unfold N; linarith
    exact ⟨⟨k,hk,rfl,hSq.increase (by unfold N; linarith)⟩,hf.increase hHN,he.increase hHN,
      hu.increase (by unfold N; linarith),hm.mono (by unfold N; linarith),
      (hp μ hμ hf).mono (by unfold N; linarith),(hq μ hμ he).mono (by unfold N; linarith)⟩
  exact ⟨1,one_pos,fun _ hμ h => (hex (criterion_dimension hh hj hd hs hs' hM hμ h)).elim⟩

end Parabolic
