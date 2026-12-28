-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddDescent
public import Parabolic.PlaneAlpha

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d k : ℕ} {μ : Measure (Point d)} {x y : Point d}
  {s r u L H K : ℝ}

/-- Inclusion of the test balls transfers a plane comparison at the
cost of the ratio of the two normalizations. -/
theorem alphaError_include (μ : Measure (Point d)) (k : ℕ) (hs : 0 < s)
    (hr : 0 < r) (hu : 0 < u) (_hL : 0 < L) (_hH : 0 < H) (hK : 0 < K)
    (hur : u ≤ K * r) (hinc : gauge (par y x) + r * L ≤ u * H) :
    alphaError μ k s x r L ≤ ENNReal.ofReal (K ^ (s + 1)) * alphaError μ k s y u H := by
  have hsub : ball par x (r * L) ⊆ ball par y (u * H) := by
    intro p hp
    refine (par_triangle y x p).trans_lt ?_
    linarith only [hinc, show gauge (par x p) < r * L from hp]
  have hp : 0 < K ^ (s + 1) := Real.rpow_pos_of_pos hK _
  have hpow : u ^ (s + 1) ≤ r ^ (s + 1) * K ^ (s + 1) := by
    rw [← Real.mul_rpow hr.le hK.le, mul_comm r K]
    exact Real.rpow_le_rpow hu.le hur (by positivity)
  unfold alphaError
  simp_rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top]
  refine le_iInf fun ε => le_iInf fun hε => le_iInf fun hc => ?_
  rw [← ENNReal.ofReal_mul hp.le]
  have hcomp : PlaneComparison μ k s x r L (K ^ (s + 1) * ε) := by
    obtain ⟨a, U, c, hc, htest⟩ := hc
    refine ⟨a, U, c, hc, ?_⟩
    intro f hf hk hsupp B hB hlip
    refine (htest f hf hk (hsupp.trans hsub) B hB hlip).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ hB
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hpow hε
  exact hcomp.alphaError_le (mul_nonneg hp.le hε)

/-- The test discrepancy in an intrinsic fit bounds the alpha error
at the same center, scale and aperture. -/
theorem Odd.Fits.alphaError_le {B e c : ℝ} {a : Space d}
    {P : Space k →ₗᵢ[ℝ] Space d} (h : Odd.Fits par μ s x r H B e a P c)
    (he : 0 ≤ e) : alphaError μ k s x r H ≤ ENNReal.ofReal e := by
  obtain ⟨hc, _, _, htest⟩ := h
  refine PlaneComparison.alphaError_le ?_ he
  refine ⟨a, P, c, hc, ?_⟩
  intro f hf hk hsupp M hM hlip
  rw [mul_comm r H] at hsupp
  have hplane : (∫ z : Point k, f (a + P z.1, z.2)) =
      ∫ q, f q ∂verticalVolume a P := by
    have hchart := (affineChart_isometry a P).isClosedEmbedding
    rw [vertical_integral a P hf hk, Measure.volume_eq_prod]
    exact integral_prod _ ((hf.comp hchart.continuous).integrable_of_hasCompactSupport
      (hk.comp_isClosedEmbedding hchart))
  rw [hplane, mul_comm M]
  exact htest f hf hsupp M hM hlip

end Parabolic
