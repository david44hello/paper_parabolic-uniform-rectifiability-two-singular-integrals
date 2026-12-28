-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.CutoffLipschitz
public import Parabolic.CutoffLocal
public import Parabolic.CutoffMean
public import Parabolic.HeightSelection

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

/-- The heat energy depends only on pairwise differences of the height. -/
theorem heatEnergy_sub_const {d : ℕ} (μ : Measure (Point d)) (s : ℝ) (U : Set (Point d))
    (v : Point d → ℝ) (m : ℝ) :
    heatEnergy μ s U (fun p => v p - m) = heatEnergy μ s U v := by
  simp only [heatEnergy, sub_sub_sub_cancel_right]

/-- The squared tent times the centered height is a mean-zero test.
The norm and both energy errors are uniform in the scale parameter δ,
the height, its tail constant B and the Lipschitz constant of the test. -/
theorem local_energy_test (d : ℕ) {s C h A : ℝ} (hs : 0 < s) (hC : 0 < C)
    (hh : 1 ≤ h) (hA : 0 < A) :
    ∃ D : ℝ, 0 < D ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      0 ∈ μ.support → Below par μ h → ∀ δ : ℝ, 0 < δ → 32 * h ≤ (δ⁻¹) ^ 2 →
      ∀ (B : ℝ) (v : Point d → ℝ), HeightBounds μ s δ A B v →
      ∃ (g : Point d → ℝ) (L : ℝ), 0 < L ∧ Continuous g ∧
        Function.support g ⊆ ball par 0 (2 * h) ∧ (∫ p, g p ∂μ) = 0 ∧
        (∀ p q, |g p - g q| ≤ L * gauge (par p q)) ∧
        eLpNorm g 2 μ ≤ ENNReal.ofReal D ∧
        heatEnergy μ s univ g ≤ ENNReal.ofReal (2 * |outerPair μ s g v (16 * h)| + D) ∧
        heatEnergy μ s (ball par 0 h) v ≤ ENNReal.ofReal (|outerPair μ s g v (16 * h)| + D) := by
  have hh' := zero_lt_one.trans_le hh
  obtain ⟨G, hG, hupper⟩ := par_upper_growth_all_centers d hs hC
  obtain ⟨K, hK, hcut⟩ := cutoff_local d hs hG hh
  obtain ⟨M, hM, hmean⟩ := cutoff_mean d hs hC hh'
    (by positivity : 0 < A * (32 * h) ^ (s + 2 + 1 / 2))
  refine ⟨max (Real.sqrt M) (K * M), (mul_pos hK hM).trans_le (le_max_right _ _), ?_⟩
  intro μ hμ h0 hd δ hδ hr B v hv
  obtain ⟨m, hz, hm⟩ := hmean μ hμ h0 hd v hv.cont (hv.growth (32 * h) (by linarith) hr)
  let w := fun p => v p - m
  let χ := zetaTent par (0 : Point d) h
  let g := fun p => χ p ^ 2 * w p
  have hw : Continuous w := hv.cont.sub continuous_const
  have hwLip (p q : Point d) : |w p - w q| ≤ δ⁻¹ * gauge (par p q) := by
    rw [show w p - w q = v p - v q from sub_sub_sub_cancel_right _ _ _]
    exact hv.lip p q
  obtain ⟨L, hL, hgLip⟩ := cutoff_lipschitz (inv_pos.mpr hδ) hh' hwLip
  have hχ : Continuous χ := continuous_zetaTent par_homogeneous 0 h
  have hg : Continuous g := (hχ.pow 2).mul hw
  have hsub : Function.support g ⊆ ball par 0 (2 * h) := by
    intro p hp
    have hn : χ p ≠ 0 := fun he => hp (by simp [g, he])
    exact (zetaTent_support_eq_ball par 0 hh').subset hn
  obtain ⟨hloc, hglob, hnorm⟩ := hcut μ hμ.regular (hupper μ hμ) w hw
    δ⁻¹ L (inv_pos.mpr hδ) hL hwLip hgLip M hM hm
  have hpair : outerPair μ s g w (16 * h) = outerPair μ s g v (16 * h) :=
    outerPair_sub_const μ s g v m (16 * h)
  have hshift : heatEnergy μ s (ball par 0 h) w = heatEnergy μ s (ball par 0 h) v :=
    heatEnergy_sub_const μ s (ball par 0 h) v m
  rw [hpair] at hglob
  rw [hshift, hpair] at hloc
  refine ⟨g, L, hL, hg, hsub, hz, hgLip, ?_, ?_, ?_⟩
  · exact hnorm.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  · exact hglob.trans (ENNReal.ofReal_le_ofReal (add_le_add le_rfl (le_max_right _ _)))
  · exact hloc.trans (ENNReal.ofReal_le_ofReal (add_le_add le_rfl (le_max_right _ _)))

end Parabolic
