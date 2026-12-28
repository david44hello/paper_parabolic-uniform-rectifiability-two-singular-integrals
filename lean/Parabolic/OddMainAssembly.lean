-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Targets
public import Parabolic.Characterization
public import Parabolic.OddSharp
public import Parabolic.OddTOne

@[expose] public section
open MeasureTheory Set
noncomputable section
namespace Parabolic.Odd

variable {d : ℕ} {s C M : ℝ}

/-- Uniform maximal bounds for the entire odd class under the geometric
criterion. The exponent determines the plane dimension whenever it exists. -/
theorem geometric_odd_max (hu : Inputs.HLYYUniform d)
    (hi : ∀ k < d, ∀ C M : ℝ, 0 < C → 0 < M →
      IntervalBounds d k ((k : ℝ) + 2) C M)
    (hs : 0 < s) (hC : 0 < C) (hM : 0 < M) (B : ℕ → ℝ) :
    ∃ L : ℝ, 0 < L ∧
      ∀ μ : Measure (Point d), ADR par s C μ → Geometric μ s M →
        ∀ K : Point d → ℝ, OddClass s B K → MaxBound par μ K L := by
  by_cases hex : ∃ k : ℕ, k < d ∧ s = (k : ℝ) + 2
  · obtain ⟨k, hk, rfl⟩ := hex
    obtain ⟨P, hP, hann⟩ := (hi k hk C M hC hM).annular hs hC B
    obtain ⟨L, hL, hmax⟩ := odd_max_of_annular hu hC hs B hP
    refine ⟨L, hL, ?_⟩
    intro μ hμ hgeom K hK
    obtain ⟨j, _, hj, hsq⟩ := hgeom
    have heq : j = k := by
      exact_mod_cast (by linarith only [hj] : (j : ℝ) = (k : ℝ))
    subst j
    exact hmax μ hμ K hK (hann μ hμ hsq K hK)
  · refine ⟨1, one_pos, ?_⟩
    intro μ _ hgeom
    obtain ⟨k, hk, he, _⟩ := hgeom
    exact (hex ⟨k, hk, he⟩).elim

/-- Theorem 1.1 from the uniform interval estimates and the external
hypotheses of the characterization and maximal truncation theorems. -/
theorem main_of_interval_bounds
    (hi : ∀ d k : ℕ, k < d → ∀ C M : ℝ, 0 < C → 0 < M →
      IntervalBounds d k ((k : ℝ) + 2) C M)
    (hh : ∀ d, 0 < d → Inputs.HLYY11i (groupDiff d))
    (hj : ∀ d, 0 < d → Inputs.ProductLimit (par : Diff d))
    (hg : ∀ d k, k < d → Inputs.Cao31 d k)
    (hr : ∀ d k, k < d → Inputs.CaoForwardOn d k (range (lifted (d := d))))
    (hc : ∀ d k, k < d → Inputs.Cao43_44On d k (range (lifted (d := d))))
    (ha : ∀ d, 0 < d → Inputs.AH123On d (range (lifted (d := d))))
    (hb : ∀ d, 0 < d → Inputs.AH123AntiOn d (range (lifted (d := d))))
    (hu : ∀ d, 0 < d → Inputs.HLYYUniform d) :
    MainTarget := by
  intro d hd s hs hs' C M hC hM
  obtain ⟨N, c, θ, hN, hc₀, hθ, hmain⟩ :=
    characterization (hh d hd) (hj d hd) (hg d) (hr d) (hc d)
      (ha d hd) (hb d hd) hd hs hs' hC hM
  refine ⟨N, c, θ, hN, hc₀, hθ, hmain, ?_⟩
  intro B
  obtain ⟨L, hL, hmax⟩ := geometric_odd_max (hu d hd) (hi d) hs hC hN B
  refine ⟨L, hL, ?_⟩
  intro μ hμ htest
  exact hmax μ hμ (hmain μ hμ htest).1

end Parabolic.Odd
