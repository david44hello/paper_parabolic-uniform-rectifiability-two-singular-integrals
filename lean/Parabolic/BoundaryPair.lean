-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.BoundaryApprox
public import Parabolic.BoundaryError

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

private theorem boundary_pair_triangle {a b c d ε : ℝ}
    (hab : |a - b| ≤ ε / 3) (hbc : dist b c < ε / 3) (hdc : |d - c| ≤ ε / 3) :
    dist a d < ε := by
  rw [Real.dist_eq] at hbc ⊢
  rw [abs_sub_comm] at hdc
  linarith only [hab, hbc, hdc, abs_sub_le a b d, abs_sub_le b c d]

/-- Convergence on compact continuous tests passes to continuous tests
restricted to the unit ball when the limiting sphere has zero mass.
Only an eventual local L² bound along the chosen filter is required. -/
theorem boundary_pair {d : ℕ} {l : Filter ℕ} {μ : ℕ → Measure (Point d)}
    {ν : Measure (Point d)} {v : ℕ → Point d → ℝ} {w : Point d → ℝ} {A : ℝ}
    (hl : l ≤ atTop) (hμ : ∀ j, (μ j).Regular) (hν : ν.Regular)
    (hw : Inputs.WeakOn μ ν univ) (hbound : ν {p | gauge (par 0 p) = 1} = 0)
    (hmv : ∀ j, Measurable (v j)) (hmw : Measurable w) (hA : 0 < A)
    (hv : ∀ᶠ j in l, eLpNorm (v j) 2 ((μ j).restrict (ball par 0 2)) ≤ ENNReal.ofReal A)
    (hw₂ : eLpNorm w 2 (ν.restrict (ball par 0 2)) ≤ ENNReal.ofReal A)
    (ht : ∀ f : Point d → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun j => ∫ p, f p * v j p ∂μ j) l (𝓝 (∫ p, f p * w p ∂ν))) :
    ∀ g : Point d → ℝ, Continuous g →
      Tendsto (fun j => ∫ p in ball par 0 1, g p * v j p ∂μ j) l
        (𝓝 (∫ p in ball par 0 1, g p * w p ∂ν)) := by
  intro g hg
  obtain ⟨B, hB⟩ := (isCompact_closedBall_par (0 : Point d) 2).exists_bound_of_continuousOn
    hg.continuousOn
  let G := max 1 B
  have hG : 0 < G := lt_max_of_lt_left zero_lt_one
  have hgb (p) (hp : p ∈ ball par 0 2) : |g p| ≤ G := by
    rw [← Real.norm_eq_abs]
    exact (hB p (show gauge (par 0 p) < 2 from hp).le).trans (le_max_right _ _)
  have hwi : MemLp w 2 (ν.restrict (ball par 0 2)) :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr (hw₂.trans_lt ENNReal.ofReal_lt_top)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let δ := ε / 3 / A / G
  have hδ : 0 < δ := by unfold δ; positivity
  have he : δ * G * A = ε / 3 := by
    unfold δ
    rw [div_mul_cancel₀ _ hG.ne', div_mul_cancel₀ _ hA.ne']
  obtain ⟨χ, hc, hcomp, hs, hlim, hseq⟩ :=
    boundary_approx hμ hν hw hbound (δ ^ 2) (sq_pos_of_pos hδ)
  have hcut := ht (fun p => χ p * g p) (hc.mul hg) hcomp.mul_right
  have herr := boundary_error hν hmw hwi hA hw₂ hg hc hG hgb hs hδ hlim
  rw [he] at herr
  filter_upwards [hv, hseq.filter_mono hl,
    Metric.tendsto_nhds.mp hcut (ε / 3) (by positivity)] with j hj happ hmid
  have hvi : MemLp (v j) 2 ((μ j).restrict (ball par 0 2)) :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr (hj.trans_lt ENNReal.ofReal_lt_top)
  have herr' := boundary_error (hμ j) (hmv j) hvi hA hj hg hc hG hgb hs hδ happ
  rw [he] at herr'
  exact boundary_pair_triangle herr' hmid herr

end Parabolic
