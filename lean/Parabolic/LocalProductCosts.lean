-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeightSelection
public import Parabolic.HeightWeak

@[expose] public section
open MeasureTheory
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Parabolic

private theorem local_abs_product_bound {d : ℕ} {m : Measure (Point d)} {P D : ℝ}
    {f g : Point d → ℝ} (hP : 0 < P) (hD : 0 < D)
    (hf : Measurable f) (hf₂ : (∫⁻ p, ENNReal.ofReal ((f p)^2) ∂m) ≤ ENNReal.ofReal (P^2))
    (hg : Continuous g) (hg₂ : eLpNorm g 2 m ≤ ENNReal.ofReal D) :
    (∫ p, |g p| * |f p| ∂m) ≤ D * P := by
  obtain ⟨hfi,hfn⟩ := height_memLp hf hP hf₂
  have hgi : MemLp g 2 m := (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr
    (hg₂.trans_lt ENNReal.ofReal_lt_top)
  have hf' : ‖hfi.norm.toLp (fun p => ‖f p‖)‖ ≤ P := by
    rw [Lp.norm_toLp, eLpNorm_norm f hfi.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hP.le hfn
  have hg' : ‖hgi.norm.toLp (fun p => ‖g p‖)‖ ≤ D := by
    rw [Lp.norm_toLp, eLpNorm_norm g hg.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal hD.le hg₂
  simp_rw [← Real.norm_eq_abs]
  rw [← LimitKernel.inner_eq hfi.norm hgi.norm, mul_comm D]
  exact (real_inner_le_norm _ _).trans (mul_le_mul hf' hg' (norm_nonneg _) hP.le)

/-- At a fixed admissible radius, one uniform cost controls the absolute
pairing with the height and with the constant one. -/
theorem local_product_costs (d : ℕ) {s C A h : ℝ}
    (hs : 0 < s) (hC : 0 < C) (hA : 0 < A) (hh : 1 ≤ h) :
    ∃ P : ℝ, 0 < P ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      ∀ δ : ℝ, 0 < δ → ∀ (B : ℝ) (f : Point d → ℝ), HeightBounds μ s δ A B f →
      h ≤ (δ⁻¹)^2 → ∀ D : ℝ, 0 < D → ∀ g : Point d → ℝ, Continuous g →
      eLpNorm g 2 μ ≤ ENNReal.ofReal D →
      (∫ p in ball par 0 h, |g p| * |f p| ∂μ) ≤ D * P ∧
      (∫ p in ball par 0 h, |g p| ∂μ) ≤ D * P := by
  obtain ⟨G,hG,hgrowth⟩ := par_upper_growth_all_centers d hs hC
  have hh₀ := zero_lt_one.trans_le hh
  let P := Real.sqrt (max (A * h^(s+2+1/2)) (G * h^s))
  have hP : 0 < P := by unfold P; positivity
  have hsq : P^2 = max (A * h^(s+2+1/2)) (G * h^s) := Real.sq_sqrt (by positivity)
  refine ⟨P,hP,?_⟩
  intro μ hμ δ _ B f hf hδ D hD g hg hgn
  let S := ball par (0 : Point d) h
  have hlocal : eLpNorm g 2 (μ.restrict S) ≤ ENNReal.ofReal D :=
    (eLpNorm_restrict_le g 2 μ S).trans hgn
  constructor
  · refine local_abs_product_bound hP hD hf.cont.measurable ?_ hg hlocal
    rw [hsq]
    exact (hf.growth h hh hδ).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  · have hone : (∫⁻ _p in S, ENNReal.ofReal ((1 : ℝ)^2) ∂μ) ≤ ENNReal.ofReal (P^2) := by
      rw [one_pow, ENNReal.ofReal_one, setLIntegral_one, hsq]
      exact (hgrowth μ hμ 0 h hh₀).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
    simpa only [abs_one, mul_one] using
      local_abs_product_bound (f := fun _ => 1) hP hD measurable_const hone hg hlocal

end Parabolic
