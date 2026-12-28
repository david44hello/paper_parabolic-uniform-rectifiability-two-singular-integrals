-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.PlaneBounds

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Parabolic
variable {d : ℕ}

private theorem cutoff_majorant {j : ℕ} {s a t : ℝ} (hs : 0 < s) (ha : 0 < a)
    (x : Space j) (hx : a < gauge (x,t)) :
    ‖scalar s (x,t)‖ ≤ (1+s/2) * (a/2)^(-s) * (1 + ‖a⁻¹ • x‖)^(-s) := by
  have hg : 0 < gauge (x,t) := ha.trans hx
  have hb : ‖scalar s (x,t)‖ ≤ (1+s/2)*gauge (x,t)^(-s) := by
    by_cases ht : t = 0
    · subst t
      have he : scalar s (x,0) = gauge (x,0)^(-s) := by simp [scalar]
      rw [he, Real.norm_of_nonneg (Real.rpow_nonneg hg.le _)]
      exact le_mul_of_one_le_left (Real.rpow_nonneg hg.le _) (by linarith)
    exact scalar_size hs x ht
  have hc : a/2 * (1+‖a⁻¹ • x‖) ≤ gauge (x,t) := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ a⁻¹)]
    have he : a/2 * (1 + a⁻¹ * ‖x‖) = (a+‖x‖)/2 := by field_simp
    rw [he]
    have : ‖x‖ ≤ gauge (x,t) := spatial_le_gauge (x,t)
    linarith
  rw [mul_assoc, ← Real.mul_rpow (by positivity : 0 ≤ a/2) (by positivity : 0 ≤ 1 + ‖a⁻¹ • x‖)]
  exact hb.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (by positivity) hc (neg_nonpos.mpr hs.le)) (by positivity))

/-- Uniform in time, including t = 0. This is the absolute contribution of
the part of a horizontal slice outside the lower truncation radius. -/
theorem truncated_plane_bound {j : ℕ} {s : ℝ} (hs : (j:ℝ) < s) :
    ∃ A : ℝ, 0 < A ∧ ∀ a : ℝ, 0 < a → ∀ t : ℝ,
      IntegrableOn (fun x : Space j => scalar s (x,t)) {x | a < gauge (x,t)} volume ∧
      (∫ x : Space j in {x | a < gauge (x,t)}, |scalar s (x,t)|) ≤ A * a^((j:ℝ)-s) := by
  have hp : 0 < s := (Nat.cast_nonneg j).trans_lt hs
  let f := fun x : Space j => (1 + ‖x‖)^(-s)
  have hi : Integrable f volume :=
    integrable_one_add_norm (E := Space j) (μ := volume) (r := s) (by simpa [Space] using hs)
  have hn (x : Space j) : 0 ≤ f x := Real.rpow_nonneg (by positivity) _
  let A := (1+s/2) / (2:ℝ)^(-s) * ∫ x, f x
  have hA : 0 ≤ A := mul_nonneg (by positivity) (integral_nonneg hn)
  refine ⟨A+1,by positivity,?_⟩
  intro a ha t
  let S := {x : Space j | a < gauge (x,t)}
  let g := fun x : Space j => (1+s/2) * (a/2)^(-s) * f (a⁻¹ • x)
  have hg : Integrable g volume := (hi.comp_smul (inv_ne_zero ha.ne')).const_mul _
  have hm : MeasurableSet S := measurableSet_lt measurable_const
    (measurable_gauge.comp (measurable_id.prodMk measurable_const))
  have he : ∀ᵐ x ∂(volume.restrict S), ‖scalar s (x,t)‖ ≤ g x := by
    filter_upwards [ae_restrict_mem hm] with x hx
    exact cutoff_majorant hp ha x hx
  have hq : IntegrableOn (fun x : Space j => scalar s (x,t)) S volume :=
    (hg.integrableOn (s := S)).mono'
      ((measurable_scalar s).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable he
  refine ⟨hq,?_⟩
  have hscale : (∫ x, f (a⁻¹ • x)) = a^j * ∫ x, f x := by
    rw [Measure.integral_comp_smul, smul_eq_mul, inv_pow, inv_inv,
      abs_of_pos (by positivity : 0 < a ^ Module.finrank ℝ (Space j))]
    simp [Space]
  calc
    _ ≤ ∫ x in S, g x := by
      apply integral_mono_ae hq.abs hg.integrableOn
      filter_upwards [he] with x hx
      exact (Real.norm_eq_abs _).symm.le.trans hx
    _ ≤ ∫ x, g x := setIntegral_le_integral hg
      (Eventually.of_forall fun x => mul_nonneg
        (by positivity : 0 ≤ (1+s/2) * (a/2)^(-s)) (hn (a⁻¹ • x)))
    _ = A * a^((j:ℝ)-s) := by
      unfold g A
      rw [integral_const_mul, hscale, Real.div_rpow ha.le (by norm_num),
        sub_eq_add_neg (j : ℝ) s, Real.rpow_add ha, Real.rpow_natCast]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (Real.rpow_nonneg ha.le _)
end Parabolic
