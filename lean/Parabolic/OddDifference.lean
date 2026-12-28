-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddAlgebra
public import Parabolic.OddFit
public import Parabolic.FitComparison

@[expose] public section
open MeasureTheory Set
open scoped ContDiff
noncomputable section
namespace Parabolic.Odd

variable {d k : ℕ} {B s r A e c : ℝ} {H : Point d → ℝ}

/-- For short increments the gauge dominates the product norm. For long
increments two copies of the uniform bound suffice. -/
private theorem par_norm_lip {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point d → E} (hd : Differentiable ℝ f)
    (hf : ∀ z, ‖f z‖ ≤ B) (hf' : ∀ z, ‖fderiv ℝ f z‖ ≤ B) (x y : Point d) :
    ‖f x - f y‖ ≤ 2 * B * gauge (par x y) := by
  have hB := (norm_nonneg _).trans (hf x)
  have hg := gauge_nonneg (par x y)
  rcases le_total (gauge (par x y)) 1 with h | h
  · have hnorm : ‖x - y‖ ≤ gauge (par x y) := by
      change ‖par x y‖ ≤ _
      rw [Prod.norm_def, Real.norm_eq_abs]
      refine max_le (spatial_le_gauge _) ?_
      nlinarith only [four_mul_abs_snd_le_gauge_sq (par x y), h, hg]
    have hv : Convex ℝ (univ : Set (Point d)) := convex_univ
    have hm := hv.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hd z) (fun z _ => hf' z) (mem_univ y) (mem_univ x)
    exact hm.trans (mul_le_mul (by linarith) hnorm (norm_nonneg _) (by positivity))
  · calc
      _ ≤ ‖f x‖ + ‖f y‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add (hf x) (hf y)
      _ = 2 * B := (two_mul B).symm
      _ ≤ _ := le_mul_of_one_le_right (by positivity) h

theorem SmoothBlock.par_lip (h : SmoothBlock B H) (x y : Point d) :
    |H x - H y| ≤ 2 * B * gauge (par x y) := by
  rw [← Real.norm_eq_abs]
  exact par_norm_lip (h.smooth.differentiable (by simp))
    (fun z => by rw [Real.norm_eq_abs]; exact h.bound z) h.first x y

/-- Uniform mixed differences in both parabolic variables. The difference
of two translates and its derivative both gain the first displacement. -/
theorem SmoothBlock.par_mixed (h : SmoothBlock B H) (x y p q : Point d) :
    |(H (par x p) - H (par y p)) - (H (par x q) - H (par y q))| ≤
      4 * B * gauge (par x y) * gauge (par p q) := by
  let F : Point d → ℝ := (fun z => H (x + z)) - (fun z => H (y + z))
  have hd := h.smooth.differentiable (by simp)
  have hd' := (h.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have ht (a : Point d) : Differentiable ℝ (fun z => H (a + z)) :=
    hd.comp (by fun_prop : Differentiable ℝ (fun z : Point d => a + z))
  have hf (z : Point d) : ‖F z‖ ≤ 2 * B * gauge (par x y) := by
    simpa only [F, Pi.sub_apply, Real.norm_eq_abs, par, add_sub_add_right_eq_sub] using
      h.par_lip (x + z) (y + z)
  have hf' (z : Point d) : ‖fderiv ℝ F z‖ ≤ 2 * B * gauge (par x y) := by
    unfold F
    rw [fderiv_sub (ht x z) (ht y z),
      fderiv_comp_add_left, fderiv_comp_add_left]
    simpa only [par, add_sub_add_right_eq_sub] using
      par_norm_lip hd' h.first h.second (x + z) (y + z)
  have hm := par_norm_lip ((ht x).sub (ht y)) hf hf' (-p) (-q)
  have hneg : par (-p) (-q) = -par p q := by unfold par; abel
  rw [hneg, gauge_neg, Real.norm_eq_abs] at hm
  refine hm.trans_eq ?_
  ring

/-- The two Lipschitz estimates after dilation. In the second one the
increment of the output variable is measured relative to the scale. -/
theorem SmoothBlock.dilated_lip (h : SmoothBlock B H) (s : ℝ) (hr : 0 < r) :
    let F := fun x p => dilated s r H (par x p)
    (∀ x p q, |F x p - F x q| ≤ (r ^ (-s) * r⁻¹ * (4 * B)) * gauge (par p q)) ∧
    ∀ x y p q, |(F x p - F y p) - (F x q - F y q)| ≤
      (r ^ (-s) * r⁻¹ * (4 * B) * (gauge (par x y) / r)) * gauge (par p q) := by
  intro F
  let T := scale r⁻¹ (d := d)
  have he (x p) : F x p = r ^ (-s) * H (par (T x) (T p)) := by
    unfold F dilated T
    rw [par_homogeneous.dilate]
  have ht (p q) : gauge (par (T p) (T q)) = r⁻¹ * gauge (par p q) := by
    unfold T
    rw [par_homogeneous.dilate, gauge_scale (inv_pos.mpr hr)]
  constructor
  · intro x p q
    have hj := h.par_lip (par (T x) (T p)) (par (T x) (T q))
    have hid : par (par (T x) (T p)) (par (T x) (T q)) = par (T q) (T p) := by
      unfold par
      abel
    rw [hid, gauge_par_comm (T q), ht] at hj
    have hb : 2 * B ≤ 4 * B := by linarith [h.nonneg]
    have hg := gauge_nonneg (par p q)
    rw [he, he, ← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _)]
    refine (mul_le_mul_of_nonneg_left
      (hj.trans (mul_le_mul_of_nonneg_right hb (by positivity)))
      (Real.rpow_nonneg hr.le _)).trans_eq ?_
    ring
  · intro x y p q
    simp only [he, ← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr (-s))]
    refine (mul_le_mul_of_nonneg_left (h.par_mixed (T x) (T y) (T p) (T q))
      (Real.rpow_nonneg hr.le _)).trans_eq ?_
    rw [ht, ht]
    ring

/-- The error of convolution relative to the weighted plane measure. -/
def discrepancyConv (μ : Measure (Point d)) (a : Space d)
    (L : Space k →ₗᵢ[ℝ] Space d) (c : ℝ) (H : Point d → ℝ) (p : Point d) : ℝ :=
  (∫ q, H (par p q) ∂μ) - c * ∫ q, H (par p q) ∂verticalVolume a L

private theorem section_support (hs : ∀ z, 4 ≤ gauge z → H z = 0) (s : ℝ) (hr : 0 < r)
    {U x : Point d} (hx : x ∈ closedBall par U (10 * r)) :
    tsupport (fun q => dilated s r H (par x q)) ⊆ ball par U (90 * r) := by
  have hc : Continuous (fun q => gauge (par x q)) :=
    continuous_gauge.comp (continuous_const.sub continuous_id)
  have hsub : tsupport (fun q => dilated s r H (par x q)) ⊆
      {q | gauge (par x q) ≤ 4 * r} := by
    apply closure_minimal _ (isClosed_Iic.preimage hc)
    intro q hq
    apply le_of_not_gt
    intro hlt
    have hfar : 4 ≤ gauge (scale r⁻¹ (par x q)) := by
      rw [gauge_scale (inv_pos.mpr hr), le_inv_mul_iff₀ hr]
      linarith
    apply hq
    change dilated s r H (par x q) = 0
    rw [dilated, hs _ hfar, mul_zero]
  intro q hq
  exact (par_triangle U x q).trans_lt (by
    linarith only [hr, show gauge (par U x) ≤ 10 * r from hx,
      show gauge (par x q) ≤ 4 * r from hsub hq])

/-- The same plane tests both translates, so their difference can be
estimated before taking either integral. -/
theorem Fits.discrepancyConv_le {μ : Measure (Point d)} [IsLocallyFiniteMeasure μ]
    {U : Point d} {a : Space d} {L : Space k →ₗᵢ[ℝ] Space d}
    (hfit : Fits par μ s U r 90 A e a L c)
    (h : SmoothBlock B H) (hs : ∀ z, 4 ≤ gauge z → H z = 0) (hr : 0 < r) :
    let D := discrepancyConv μ a L c (dilated s r H)
    (∀ x ∈ closedBall par U (10 * r), |D x| ≤ 4 * B * e) ∧
    ∀ x ∈ closedBall par U (10 * r), ∀ y ∈ closedBall par U (10 * r),
      |D x - D y| ≤ 4 * B * e / r * gauge (par x y) := by
  intro D
  let f (x q : Point d) := dilated s r H (par x q)
  have hB := h.nonneg
  have hc (x) : Continuous (f x) := by
    have hscale : Continuous (scale r⁻¹ : Point d → Point d) := by unfold scale; fun_prop
    exact continuous_const.mul (h.smooth.continuous.comp
      (hscale.comp (continuous_const.sub continuous_id)))
  have ht (x) (hx : x ∈ closedBall par U (10 * r)) :
      tsupport (f x) ⊆ ball par U (90 * r) := section_support hs s hr hx
  have hi (ν : Measure (Point d)) [IsLocallyFiniteMeasure ν]
      (x) (hx : x ∈ closedBall par U (10 * r)) : Integrable (f x) ν := by
    apply (hc x).integrable_of_hasCompactSupport
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall U (90 * r + (90 * r) ^ 2))
    exact ((subset_tsupport (f x)).trans (ht x hx)).trans
      (ball_subset_metric_closedBall U (by positivity))
  obtain ⟨hl, hm⟩ := h.dilated_lip s hr
  have htest := hfit.2.2.2
  constructor
  · intro x hx
    exact (htest (f x) (hc x) (ht x hx) (r ^ (-s) * r⁻¹ * (4 * B))
      (by positivity) (hl x)).trans_eq
      (cancel_radial_factors s hr e (4 * B))
  · intro x hx y hy
    have ht' : tsupport (fun q => f x q - f y q) ⊆ ball par U (90 * r) :=
      (tsupport_sub _ _).trans (union_subset (ht x hx) (ht y hy))
    have hg := gauge_nonneg (par x y)
    have hh := htest (fun q => f x q - f y q) ((hc x).sub (hc y)) ht'
      (r ^ (-s) * r⁻¹ * (4 * B) * (gauge (par x y) / r)) (by positivity) (hm x y)
    rw [integral_sub (hi μ x hx) (hi μ y hy),
      integral_sub (hi (verticalVolume a L) x hx) (hi _ y hy),
      ← mul_assoc, cancel_radial_factors s hr] at hh
    change |((∫ q, f x q ∂μ) - c * ∫ q, f x q ∂verticalVolume a L) -
      ((∫ q, f y q ∂μ) - c * ∫ q, f y q ∂verticalVolume a L)| ≤ _
    refine le_trans (le_of_eq ?_) (hh.trans_eq (by ring))
    congr 1
    ring

/-- A common amplitude and Lipschitz constant for all fitted planes and scales. -/
theorem discrepancyConv_bound (hB : 0 < B) :
    ∃ T : ℝ, 0 < T ∧ ∀ {d k : ℕ} {H : Point d → ℝ}, SmoothBlock B H →
      (∀ z, 4 ≤ gauge z → H z = 0) →
      ∀ {μ : Measure (Point d)} [IsLocallyFiniteMeasure μ] {s r A e c : ℝ}
        {U : Point d} {a : Space d} {L : Space k →ₗᵢ[ℝ] Space d},
        0 < r → 0 ≤ e → Fits par μ s U r 90 A e a L c →
        let D := discrepancyConv μ a L c (dilated s r H)
        (∀ x ∈ closedBall par U (10 * r), |D x| ≤ T * e) ∧
        ∀ x ∈ closedBall par U (10 * r), ∀ y ∈ closedBall par U (10 * r),
          |D x - D y| ≤ T * e / r * gauge (par x y) := by
  refine ⟨4 * B, by positivity, ?_⟩
  intro d k H h hs μ _ s r A e c U a L hr _ hfit
  exact hfit.discrepancyConv_le h hs hr

end Parabolic.Odd
