-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.GridCenters
public import Parabolic.GridCoefficients
public import Parabolic.GridDominance
public import Parabolic.NetBudget
public import Parabolic.TreeBounds

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d k : ℕ} {μ : Measure (Point d)} {S : Set (Point d)}
  {s C A Q R c J h M L a b τ W : ℝ}

/-- Apply the location-wise detection alternative to the cell itself.
Its positive mass permits division, and the net budget prevents the
extended test cost from becoming infinite before taking real parts. -/
theorem Lattice.detects (G : Lattice μ S Q R c J)
    (hkd : k ≤ d) (hs : 0 < s) (hμ : ADR par s C μ)
    (hQ : 2 ≤ Q) (hR : 0 < R) (hc : 0 < c) (hc' : c ≤ 1)
    (hJ : 1 ≤ J) (hh : 2 * J ≤ h) (hD : Below par μ (h * R))
    (hA : 0 < A) (hu : ∀ x r, 0 < r → μ (ball par x r) ≤ ENNReal.ofReal (A * r^s))
    (T : Fin d → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (hL : 1 < L)
    (hn : NetBudget μ s Q c W (thetaMass hu T L))
    (hdet : ∀ x ∈ μ.support, ∀ r δ : ℝ, 0 < r → 0 < δ → δ ≤ τ →
      DominantBall μ k s M Q x (h*r) δ → ∀ S' ⊆ ball par x (h*r),
        ENNReal.ofReal ((b*δ)^2) * μ S' ≤ thetaMass hu T L r x ∨
        ENNReal.ofReal a ≤ alphaError μ k s x r L) :
    StopGrid.Detects S (G.beta k s h) (G.alpha k s L) (G.theta hu T L)
      (Q^(-1/4 : ℝ)) M a b τ := by
  intro p hp i t hpos hsmall htop hanc
  have hdom := G.dominant_ball hkd hs hμ hQ hR hJ hh hD hp i t htop hanc
  let j := i + t
  let r := R / Q^j
  have hr : 0 < r := div_pos hR (pow_pos (zero_lt_two.trans_le hQ) _)
  have hDR : Below par μ R :=
    hD.mono (le_mul_of_one_le_left hR.le (by linarith only [hJ, hh]))
  have hd : Below par μ r :=
    hDR.mono (div_le_self hR.le (one_le_pow₀ (one_le_two.trans hQ)))
  have hcenter := G.center_support j hp
  have hsub : G.cell j p ⊆ ball par (G.center j p) (h*r) := by
    intro q hq
    have hdist : gauge (par (G.center j p) q) < J*r := G.outer j p hp hq
    exact hdist.trans_le (mul_le_mul_of_nonneg_right (by linarith only [hJ, hh] : J ≤ h) hr.le)
  rcases hdet _ hcenter r _ hr hpos hsmall hdom _ hsub with hθ | hα
  · left
    have hfinite := hn.finite hcenter hr hd
    have hmass := G.cell_mass_pos hμ hQ hR hc hc' hDR j hp
    have hreal := ENNReal.toReal_mono hfinite.ne hθ
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at hreal
    rw [Lattice.theta, indicator_of_mem hp]
    exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hmass).mpr hreal)
  · right
    have hfinite := alphaError_lt_top hkd hA.le hu (G.center j p) hr (zero_lt_one.trans hL)
    rw [Lattice.alpha, indicator_of_mem hp]
    exact (ENNReal.ofReal_le_iff_le_toReal hfinite.ne).mp hα

end Parabolic
