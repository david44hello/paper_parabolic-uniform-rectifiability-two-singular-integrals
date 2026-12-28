-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Growth

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic
variable {d : ℕ} {δ : Diff d}

/-- Continuity of the gauge along the diagonal makes every discrepancy
test continuous in the ambient topology. -/
private theorem discrepancy_test_continuous (hδ : Homogeneous δ) {f : Point d → ℝ}
    (hf : ∀ x y, |f x - f y| ≤ gauge (δ x y)) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hd : Continuous (fun y => gauge (δ y x)) :=
    continuous_gauge.comp (hδ.continuous.comp (continuous_id.prodMk continuous_const))
  have hx : gauge (δ x x) < ε := by simpa [hδ.diag, gauge] using hε
  filter_upwards [(hd.tendsto x).eventually_lt_const hx] with y hy
  rw [Real.dist_eq]
  exact (hf y x).trans_lt hy

/-- Normalizing at `p` on scale `r` costs a factor `r^(-s)` in mass and
another `r⁻¹` in the Lipschitz tests. -/
theorem discrepancy_scale_at (hδ : Homogeneous δ) {r : ℝ} (hr : 0 < r)
    (s : ℝ) (p w : Point d) (R : ℝ) (μ σ : Measure (Point d)) :
    discrepancy δ
      (ENNReal.ofReal (r ^ (-s)) • μ.map (fun q => scale r⁻¹ (δ q p)))
      (ENNReal.ofReal (r ^ (-s)) • σ.map (fun q => scale r⁻¹ (δ q p)))
      (ball δ (scale r⁻¹ (δ w p)) R) ≤
    ENNReal.ofReal (r ^ (-s - 1)) * discrepancy δ μ σ (ball δ w (r*R)) := by
  let F := fun q => scale r⁻¹ (δ q p)
  have hF : Continuous F := by
    have hd : Continuous (fun q => δ q p) :=
      hδ.continuous.comp (continuous_id.prodMk continuous_const)
    have hc : Continuous (fun _ : Point d => r⁻¹) := continuous_const
    exact (hc.smul hd.fst).prodMk ((hc.pow 2).mul hd.snd)
  have hscale (x y) : gauge (δ (F x) (F y)) = r⁻¹ * gauge (δ x y) := by
    unfold F
    rw [hδ.dilate, hδ.translate, gauge_scale (by positivity)]
  unfold discrepancy
  refine iSup_le fun f => iSup_le fun hs => iSup_le fun hl => ?_
  let g := fun x => r * f (F x)
  have hg : tsupport g ⊆ ball δ w (r*R) := by
    have hpre : tsupport g ⊆ F ⁻¹' tsupport f := by
      refine closure_minimal ?_ ((isClosed_tsupport f).preimage hF)
      intro x hx
      exact subset_tsupport f (show f (F x) ≠ 0 from fun h => hx (by simp [g,h]))
    intro x hx
    have h : gauge (δ (F w) (F x)) < R := hs (hpre hx)
    rw [hscale, inv_mul_lt_iff₀ hr] at h
    exact h
  have hgl (x y) : |g x - g y| ≤ gauge (δ x y) := by
    unfold g
    rw [← mul_sub, abs_mul, abs_of_pos hr]
    apply (mul_le_mul_of_nonneg_left (hl (F x) (F y)) hr.le).trans
    rw [hscale, mul_inv_cancel_left₀ hr.ne']
  have hf := discrepancy_test_continuous hδ hl
  have hi (ρ : Measure (Point d)) :
      (∫ x, f x ∂(ENNReal.ofReal (r ^ (-s)) • ρ.map F)) =
        r ^ (-s - 1) * ∫ x, g x ∂ρ := by
    unfold g
    rw [integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
      integral_map hF.measurable.aemeasurable hf.aestronglyMeasurable,
      integral_const_mul, Real.rpow_sub_one hr.ne', ← mul_assoc, div_mul_cancel₀ _ hr.ne']
  rw [hi μ, hi σ, ← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _),
    ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_of_nonneg_left
    (le_iSup_of_le g (le_iSup_of_le hg (le_iSup_of_le hgl le_rfl))) zero_le

theorem discrepancy_scale (hδ : Homogeneous δ) {r : ℝ} (hr : 0 < r)
    (s : ℝ) (p : Point d) (μ σ : Measure (Point d)) :
    discrepancy δ
      (ENNReal.ofReal (r ^ (-s)) • μ.map (fun q => scale r⁻¹ (δ q p)))
      (ENNReal.ofReal (r ^ (-s)) • σ.map (fun q => scale r⁻¹ (δ q p)))
      (ball δ 0 3) ≤
    ENNReal.ofReal (r ^ (-s - 1)) * discrepancy δ μ σ (ball δ p (3*r)) := by
  have h := discrepancy_scale_at hδ hr s p p 3 μ σ
  rwa [hδ.diag, show scale r⁻¹ (0 : Point d) = 0 by simp [scale], mul_comm r 3] at h

end Parabolic
