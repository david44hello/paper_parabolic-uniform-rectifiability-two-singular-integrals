-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.JointBounds
public import Parabolic.TentPower
public import Parabolic.PowerProjection

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d : ℕ} {s C M : ℝ}

theorem Power.increase {μ : Measure (Point d)} {N θ : ℝ}
    (h : Power μ s M θ) (hle : M ≤ N) : Power μ s N θ := by
  intro p hp r hr hd U hu
  exact (h p hp r hr hd U hu).trans (mul_le_mul_of_nonneg_right
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hr.le _))) zero_le)

/-- All three equivalent criteria of Theorem 1.1, the substitution of
time-even heat, the three named maximal operators and the power estimate.
This declaration does not assert the maximal estimate for arbitrary kernels. -/
theorem characterization (hh : Inputs.HLYY11i (groupDiff d))
    (hj : Inputs.ProductLimit (par : Diff d)) (hg : ∀ k < d, Inputs.Cao31 d k)
    (hr : ∀ k < d, Inputs.CaoForwardOn d k (range (lifted (d := d))))
    (hc : ∀ k < d, Inputs.Cao43_44On d k (range (lifted (d := d))))
    (ha : Inputs.AH123On d (range (lifted (d := d))))
    (hb : Inputs.AH123AntiOn d (range (lifted (d := d))))
    (hd : 0 < d) (hs : 0 < s) (hs' : s < (d:ℝ)+2) (hC : 0 < C) (hM : 0 < M) :
    ∃ N c θ : ℝ, 0 < N ∧ 0 < c ∧ 0 < θ ∧
      ∀ μ : Measure (Point d), ADR par s C μ → Criterion μ s M →
        Geometric μ s N ∧ Annular par μ (forwardHeat s) N ∧ Annular par μ (evenHeat s) N ∧
        Annular par μ (scalar s) N ∧ Projection μ c ∧ MaxBound par μ (scalar s) N ∧
        MaxBound par μ (forwardHeat s) N ∧ MaxBound par μ (evenHeat s) N ∧ Power μ s N θ := by
  obtain ⟨P,hP,h⟩ := criterion_operators hh hj hg hr hc ha hb hd hs hs' hC hM
  by_cases hex : ∃ k : ℕ, k < d ∧ s = (k:ℝ)+2
  · obtain ⟨k,hk,rfl⟩ := hex
    obtain ⟨W,θ,hW,hθ,hpower⟩ := square_to_power (hc k hk) hk hC hP
    refine ⟨max P W, (C*W)⁻¹ ^ θ⁻¹, θ, lt_max_of_lt_left hP, projection_constant_pos hC hW,
      hθ, ?_⟩
    intro μ hμ htest
    obtain ⟨⟨j,_,hj',hS⟩,hf,he,hq,hQ,hF,hE⟩ := h μ hμ htest
    have heq : j = k := by exact_mod_cast (by linarith : (j:ℝ) = k)
    subst j
    have hu := hpower μ hμ hS
    have hle := le_max_left P W
    exact ⟨⟨k,hk,rfl,hS.increase hle⟩,hf.increase hle,he.increase hle,hq.increase hle,
      projection_of_power hμ hW hθ hu,hQ.mono hle,hF.mono hle,hE.mono hle,
      hu.increase (le_max_right _ _)⟩
  exact ⟨1,1,1,one_pos,one_pos,one_pos,
    fun _ hμ htest => (hex (criterion_dimension hh hj hd hs hs' hM hμ htest)).elim⟩

end Parabolic
