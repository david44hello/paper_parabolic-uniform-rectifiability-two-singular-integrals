-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HOddBase

@[expose] public section
open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace Parabolic.Odd.Heis

variable {n k : ℕ} {B s r A e c : ℝ} {H : Point (n+n) → ℝ}

section Ordinary

variable {d : ℕ}

private theorem norm_lip {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point d → E} (hd : Differentiable ℝ f)
    (hb : ∀ z, ‖fderiv ℝ f z‖ ≤ B) (x y : Point d) :
    ‖f x - f y‖ ≤ B * ‖x - y‖ := by
  have hv : Convex ℝ (univ : Set (Point d)) := convex_univ
  exact hv.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hd z) (fun z _ => hb z) (mem_univ y) (mem_univ x)

theorem norm_first {f : Point d → ℝ} (h : SmoothBlock B f) (x y : Point d) :
    |f x - f y| ≤ B * ‖x - y‖ := by
  rw [← Real.norm_eq_abs]
  exact norm_lip (h.smooth.differentiable (by simp)) h.first x y

/-- Compare the four points with the parallelogram whose fourth vertex is
z + (y - x). Only the defect of that vertex needs a first derivative. -/
theorem norm_mixed {f : Point d → ℝ} (h : SmoothBlock B f) (x y z w : Point d) :
    |(f x - f y) - (f z - f w)| ≤
      B * ‖x - y‖ * ‖x - z‖ + B * ‖(x - y) - (z - w)‖ := by
  let F := f - (fun a => f (a + (y - x)))
  have hd := h.smooth.differentiable (by simp)
  have hd' := (h.smooth.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have ht : Differentiable ℝ (fun a => f (a + (y - x))) :=
    hd.comp (by fun_prop : Differentiable ℝ (fun a : Point d => a + (y - x)))
  have hb (a : Point d) : ‖fderiv ℝ F a‖ ≤ B * ‖x - y‖ := by
    unfold F
    rw [fderiv_sub (hd a) (ht a), fderiv_comp_add_right]
    have hm := norm_lip hd' h.second a (a + (y - x))
    rwa [show a - (a + (y - x)) = x - y by abel] at hm
  have hm := norm_lip (hd.sub ht) hb x z
  simp only [Pi.sub_apply, show x + (y - x) = y by abel, Real.norm_eq_abs] at hm
  refine (abs_sub_le _ (f z - f (z + (y - x))) _).trans (add_le_add hm ?_)
  rw [sub_sub_sub_cancel_left]
  refine (norm_first h w (z + (y - x))).trans_eq ?_
  rw [show w - (z + (y - x)) = (x - y) - (z - w) by abel]

end Ordinary

private theorem rotation_norm (x : Space (n+n)) : ‖rotate x‖ = ‖x‖ := by
  have h : rotate (rotate x) = -x := by
    ext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;>
      simp only [rotate_left, rotate_right, PiLp.neg_apply]
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp
  rw [← real_inner_self_eq_norm_sq, rotate_skew, h, inner_neg_left, neg_neg,
    real_inner_self_eq_norm_sq]

/-- On a bounded coordinate patch the shear in a short group increment
is controlled by its spatial increment. -/
theorem norm_sub_le_of_short {x y : Point (n+n)} (hy : gauge y ≤ 6)
    (hd : gauge (groupDiff n x y) ≤ 1) : ‖x - y‖ ≤ 4 * gauge (groupDiff n x y) := by
  have hn := gauge_nonneg (groupDiff n x y)
  have hx : ‖x.1 - y.1‖ ≤ gauge (groupDiff n x y) := spatial_le_gauge (groupDiff n x y)
  have hi : |inner ℝ (rotate y.1) x.1| ≤ 6 * gauge (groupDiff n x y) := by
    have h := abs_real_inner_le_norm (rotate y.1) (x.1 - y.1)
    rw [inner_sub_right, rotate_orthogonal, sub_zero, rotation_norm] at h
    exact h.trans (mul_le_mul ((spatial_le_gauge y).trans hy) hx (norm_nonneg _) (by norm_num))
  have ht := (four_mul_abs_snd_le_gauge_sq (groupDiff n x y)).trans
    (show gauge (groupDiff n x y) ^ 2 ≤ gauge (groupDiff n x y) by nlinarith)
  change 4 * |x.2 - y.2 - inner ℝ (rotate y.1) x.1 / 2| ≤ _ at ht
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, max_le_iff]
  obtain ⟨hi₁, hi₂⟩ := abs_le.mp hi
  refine ⟨by linarith only [hx, hn], abs_le.mpr ⟨?_, ?_⟩⟩
  · linarith only [hn, ht, hi₁, neg_le_abs (x.2 - y.2 - inner ℝ (rotate y.1) x.1 / 2)]
  · linarith only [hn, ht, hi₂, le_abs_self (x.2 - y.2 - inner ℝ (rotate y.1) x.1 / 2)]

/-- The four group differences form a parallelogram up to a purely
vertical error, bilinear in the two spatial displacements. -/
theorem groupDiff_defect (x y p q : Point (n+n)) :
    ‖(groupDiff n x p - groupDiff n y p) - (groupDiff n x q - groupDiff n y q)‖ ≤
      gauge (groupDiff n x y) * gauge (groupDiff n p q) := by
  have he : (groupDiff n x p - groupDiff n y p) - (groupDiff n x q - groupDiff n y q) =
      (0, -inner ℝ (rotate (p.1 - q.1)) (x.1 - y.1) / 2) := by
    apply Prod.ext
    · simp only [groupDiff, Prod.fst_sub]
      abel
    · simp only [groupDiff, Prod.snd_sub, rotate_sub, inner_sub_left, inner_sub_right]
      ring
  have hb : |inner ℝ (rotate (p.1 - q.1)) (x.1 - y.1)| ≤
      gauge (groupDiff n x y) * gauge (groupDiff n p q) := by
    have h := abs_real_inner_le_norm (rotate (p.1 - q.1)) (x.1 - y.1)
    rw [rotation_norm, mul_comm] at h
    exact h.trans (mul_le_mul (spatial_le_gauge (groupDiff n x y))
      (spatial_le_gauge (groupDiff n p q)) (norm_nonneg _) (gauge_nonneg _))
  rw [he, Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_div, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact max_le (mul_nonneg (gauge_nonneg _) (gauge_nonneg _))
    ((div_le_self (abs_nonneg _) one_le_two).trans hb)

/-- Uniform first differences for a profile supported in gauge four. -/
theorem SmoothBlock.group_lip (h : SmoothBlock B H) (hs : ∀ z, 4 ≤ gauge z → H z = 0)
    (x y : Point (n+n)) :
    |H x - H y| ≤ 4 * B * gauge (groupDiff n x y) := by
  have hB := h.nonneg
  have hg := gauge_nonneg (groupDiff n x y)
  rcases le_total (gauge (groupDiff n x y)) 1 with hd | hd
  · by_cases hy : gauge y ≤ 6
    · refine (norm_first h x y).trans ((mul_le_mul_of_nonneg_left
        (norm_sub_le_of_short hy hd) hB).trans_eq ?_)
      ring
    have ht := group_triangle n y x 0
    rw [groupDiff_zero_right, groupDiff_zero_right, gauge_groupDiff_comm y x] at ht
    rw [hs x (by linarith), hs y (by linarith), sub_zero, abs_zero]
    positivity
  · refine (abs_sub _ _).trans ((add_le_add (h.bound x) (h.bound y)).trans ?_)
    exact (show B + B ≤ 4 * B by linarith).trans (le_mul_of_one_le_right (by positivity) hd)

/-- Translation handles the output variable. Inversion exchanges the two
arguments and preserves the ordinary derivative bounds. -/
theorem first_differences (h : SmoothBlock B H) (hs : ∀ z, 4 ≤ gauge z → H z = 0) :
    (∀ x y p, |H (groupDiff n x p) - H (groupDiff n y p)| ≤
      4 * B * gauge (groupDiff n x y)) ∧
    ∀ x p q, |H (groupDiff n x p) - H (groupDiff n x q)| ≤
      4 * B * gauge (groupDiff n p q) := by
  constructor
  · intro x y p
    have hf := SmoothBlock.group_lip h hs (groupDiff n x p) (groupDiff n y p)
    rwa [(group_homogeneous n).translate] at hf
  · intro x p q
    have hf := SmoothBlock.group_lip h.neg_comp (fun z hz => hs _ (by rwa [gauge_neg]))
      (groupDiff n p x) (groupDiff n q x)
    rw [groupDiff_comm_neg x p, groupDiff_comm_neg x q]
    rwa [(group_homogeneous n).translate] at hf

private theorem short_mixed (h : SmoothBlock B H) (hs : ∀ z, 4 ≤ gauge z → H z = 0)
    (x y p q : Point (n+n)) (hxy : gauge (groupDiff n x y) ≤ 1)
    (hpq : gauge (groupDiff n p q) ≤ 1) :
    |(H (groupDiff n x p) - H (groupDiff n y p)) -
      (H (groupDiff n x q) - H (groupDiff n y q))| ≤
      17 * B * gauge (groupDiff n x y) * gauge (groupDiff n p q) := by
  have hB := h.nonneg
  have hu := gauge_nonneg (groupDiff n x y)
  have hv := gauge_nonneg (groupDiff n p q)
  by_cases hx : gauge (groupDiff n x p) ≤ 6
  · have h₁ : ‖groupDiff n x p - groupDiff n y p‖ ≤ 4 * gauge (groupDiff n x y) := by
      have hd : gauge (groupDiff n (groupDiff n y p) (groupDiff n x p)) ≤ 1 := by
        rwa [(group_homogeneous n).translate, gauge_groupDiff_comm y x]
      have hn := norm_sub_le_of_short hx hd
      rwa [(group_homogeneous n).translate, gauge_groupDiff_comm y x, norm_sub_rev] at hn
    have h₂ : ‖groupDiff n x p - groupDiff n x q‖ ≤ 4 * gauge (groupDiff n p q) := by
      have hd : gauge (groupDiff n (groupDiff n q x) (groupDiff n p x)) ≤ 1 := by
        rwa [(group_homogeneous n).translate, gauge_groupDiff_comm q p]
      have hn := norm_sub_le_of_short (show gauge (groupDiff n p x) ≤ 6 by
        rwa [gauge_groupDiff_comm p x]) hd
      rw [(group_homogeneous n).translate, gauge_groupDiff_comm q p] at hn
      rw [groupDiff_comm_neg x p, groupDiff_comm_neg x q, neg_sub_neg]
      exact hn
    refine (norm_mixed h _ _ _ _).trans ?_
    refine (add_le_add
      (mul_le_mul (mul_le_mul_of_nonneg_left h₁ hB) h₂ (norm_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_left (groupDiff_defect x y p q) hB)).trans_eq ?_
    ring
  · have hqp : gauge (groupDiff n q p) ≤ 1 := by rwa [gauge_groupDiff_comm q p]
    have hyp : 5 ≤ gauge (groupDiff n y p) := by
      linarith only [hx, hxy, group_triangle n x y p]
    have hxq : 4 ≤ gauge (groupDiff n x q) := by
      linarith only [hx, hqp, group_triangle n x q p]
    have hyq : 4 ≤ gauge (groupDiff n y q) := by
      linarith only [hyp, hqp, group_triangle n y q p]
    rw [hs _ (show 4 ≤ gauge (groupDiff n x p) by linarith only [hx]),
      hs _ (show 4 ≤ gauge (groupDiff n y p) by linarith only [hyp]), hs _ hxq, hs _ hyq]
    simp only [sub_self, abs_zero]
    positivity

private theorem long_mixed {a b u v : ℝ} (hB : 0 ≤ B) (hu : 0 ≤ u) (hv : 1 ≤ v)
    (ha : |a| ≤ 4 * B * u) (hb : |b| ≤ 4 * B * u) :
    |a - b| ≤ 17 * B * u * v := by
  refine (abs_sub a b).trans ((add_le_add ha hb).trans ?_)
  exact (show 4 * B * u + 4 * B * u ≤ 17 * B * u by
    linarith only [mul_nonneg hB hu]).trans (le_mul_of_one_le_right (by positivity) hv)

/-- Global mixed bound. The short-increment contribution is 16 times the
second derivative bound plus one copy of the first derivative bound. -/
theorem SmoothBlock.group_mixed (h : SmoothBlock B H) (hs : ∀ z, 4 ≤ gauge z → H z = 0)
    (x y p q : Point (n+n)) :
    |(H (groupDiff n x p) - H (groupDiff n y p)) -
      (H (groupDiff n x q) - H (groupDiff n y q))| ≤
      17 * B * gauge (groupDiff n x y) * gauge (groupDiff n p q) := by
  obtain ⟨h₁, h₂⟩ := first_differences h hs
  rcases le_total (gauge (groupDiff n p q)) 1 with hpq | hpq
  · rcases le_total (gauge (groupDiff n x y)) 1 with hxy | hxy
    · exact short_mixed h hs x y p q hxy hpq
    · rw [sub_sub_sub_comm, mul_right_comm (17 * B)]
      exact long_mixed h.nonneg (gauge_nonneg _) hxy (h₂ x p q) (h₂ y p q)
  · exact long_mixed h.nonneg (gauge_nonneg _) hpq (h₁ x y p) (h₁ x y q)

/-- Uniform bounds for the two tests used by a fit after rescaling.
The output displacement in the second estimate is in units of r. -/
theorem SmoothBlock.dilated_lip (h : SmoothBlock B H) (hs : ∀ z, 4 ≤ gauge z → H z = 0)
    (s : ℝ) (hr : 0 < r) :
    let F := fun x p => dilated s r H (groupDiff n x p)
    (∀ x p q, |F x p - F x q| ≤ (r ^ (-s) * r⁻¹ * (17 * B)) * gauge (groupDiff n p q)) ∧
    ∀ x y p q, |(F x p - F y p) - (F x q - F y q)| ≤
      (r ^ (-s) * r⁻¹ * (17 * B) * (gauge (groupDiff n x y) / r)) *
        gauge (groupDiff n p q) := by
  intro F
  let T := scale r⁻¹ (d := n+n)
  have he (x p) : F x p = r ^ (-s) * H (groupDiff n (T x) (T p)) := by
    unfold F dilated T
    rw [(group_homogeneous n).dilate]
  have ht (p q) : gauge (groupDiff n (T p) (T q)) = r⁻¹ * gauge (groupDiff n p q) := by
    unfold T
    rw [(group_homogeneous n).dilate, gauge_scale (inv_pos.mpr hr)]
  constructor
  · intro x p q
    have hj := (first_differences h hs).2 (T x) (T p) (T q)
    have hb : 4 * B ≤ 17 * B := by linarith [h.nonneg]
    rw [he, he, ← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _)]
    refine (mul_le_mul_of_nonneg_left
      (hj.trans (mul_le_mul_of_nonneg_right hb (gauge_nonneg _)))
      (Real.rpow_nonneg hr.le _)).trans_eq ?_
    rw [ht]
    ring
  · intro x y p q
    simp only [he, ← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr (-s))]
    refine (mul_le_mul_of_nonneg_left (SmoothBlock.group_mixed h hs (T x) (T y) (T p) (T q))
      (Real.rpow_nonneg hr.le _)).trans_eq ?_
    rw [ht, ht]
    ring

/-- Error of the group convolution relative to the weighted vertical plane. -/
def discrepancyConv (μ : Measure (Point (n+n))) (a : Space (n+n))
    (L : Space k →ₗᵢ[ℝ] Space (n+n)) (c : ℝ) (H : Point (n+n) → ℝ) :
    Point (n+n) → ℝ :=
  fun p => conv μ H p - c * conv (verticalVolume a L) H p

private theorem section_support (hs : ∀ z, 4 ≤ gauge z → H z = 0) (s : ℝ) (hr : 0 < r)
    {U x : Point (n+n)} (hx : x ∈ closedBall (groupDiff n) U (10 * r)) :
    tsupport (fun q => dilated s r H (groupDiff n x q)) ⊆ ball (groupDiff n) U (90 * r) := by
  have hc : Continuous (fun q => gauge (groupDiff n x q)) :=
    continuous_gauge.comp (group_right_closed x).continuous
  have hsub : tsupport (fun q => dilated s r H (groupDiff n x q)) ⊆
      {q | gauge (groupDiff n x q) ≤ 4 * r} := by
    apply closure_minimal _ (isClosed_Iic.preimage hc)
    intro q hq
    apply le_of_not_gt
    intro hlt
    have hfar : 4 ≤ gauge (scale r⁻¹ (groupDiff n x q)) := by
      rw [gauge_scale (inv_pos.mpr hr), le_inv_mul_iff₀ hr]
      linarith
    apply hq
    change dilated s r H (groupDiff n x q) = 0
    rw [dilated, hs _ hfar, mul_zero]
  intro q hq
  exact (group_triangle n U x q).trans_lt (by
    linarith only [hr, show gauge (groupDiff n U x) ≤ 10 * r from hx,
      show gauge (groupDiff n x q) ≤ 4 * r from hsub hq])

/-- Test the same fitted plane against a translate and against the
difference of two translates of the dilated profile. -/
theorem discrepancyConv_le {μ : Measure (Point (n+n))} [IsLocallyFiniteMeasure μ]
    {U : Point (n+n)} {a : Space (n+n)} {L : Space k →ₗᵢ[ℝ] Space (n+n)}
    (hfit : Fits (groupDiff n) μ s U r 90 A e a L c)
    (h : SmoothBlock B H) (hs : ∀ z, 4 ≤ gauge z → H z = 0) (hr : 0 < r) :
    let D := discrepancyConv μ a L c (dilated s r H)
    (∀ x ∈ closedBall (groupDiff n) U (10 * r), |D x| ≤ 17 * B * e) ∧
    ∀ x ∈ closedBall (groupDiff n) U (10 * r), ∀ y ∈ closedBall (groupDiff n) U (10 * r),
      |D x - D y| ≤ 17 * B * e / r * gauge (groupDiff n x y) := by
  intro D
  let f (x q : Point (n+n)) := dilated s r H (groupDiff n x q)
  have hB := h.nonneg
  have hc (x) : Continuous (f x) :=
    (continuous_dilated s r h.smooth.continuous).comp (group_right_closed x).continuous
  have ht (x) (hx : x ∈ closedBall (groupDiff n) U (10 * r)) :
      tsupport (f x) ⊆ ball (groupDiff n) U (90 * r) := section_support hs s hr hx
  have hi (ν : Measure (Point (n+n))) [IsLocallyFiniteMeasure ν] (x) : Integrable (f x) ν :=
    (hc x).integrable_of_hasCompactSupport
      ((compact_dilated s hr (compact_of_gauge_support hs)).comp_isClosedEmbedding
        (group_right_closed x))
  obtain ⟨hl, hm⟩ := SmoothBlock.dilated_lip h hs s hr
  have htest := hfit.2.2.2
  constructor
  · intro x hx
    exact (htest (f x) (hc x) (ht x hx) (r ^ (-s) * r⁻¹ * (17 * B))
      (by positivity) (hl x)).trans_eq (cancel_radial_factors s hr e (17 * B))
  · intro x hx y hy
    have ht' : tsupport (fun q => f x q - f y q) ⊆ ball (groupDiff n) U (90 * r) :=
      (tsupport_sub _ _).trans (union_subset (ht x hx) (ht y hy))
    have hg := gauge_nonneg (groupDiff n x y)
    have hh := htest (fun q => f x q - f y q) ((hc x).sub (hc y)) ht'
      (r ^ (-s) * r⁻¹ * (17 * B) * (gauge (groupDiff n x y) / r))
      (by positivity) (hm x y)
    rw [integral_sub (hi μ x) (hi μ y),
      integral_sub (hi (verticalVolume a L) x) (hi _ y),
      ← mul_assoc, cancel_radial_factors s hr] at hh
    change |((∫ q, f x q ∂μ) - c * ∫ q, f x q ∂verticalVolume a L) -
      ((∫ q, f y q ∂μ) - c * ∫ q, f y q ∂verticalVolume a L)| ≤ _
    refine le_trans (le_of_eq ?_) (hh.trans_eq (by ring))
    congr 1
    ring

/-- The bound is uniform in both dimensions, all scales and all fits. -/
theorem discrepancyConv_bound (hB : 0 < B) :
    ∃ T : ℝ, 0 < T ∧ ∀ {n k : ℕ} {H : Point (n+n) → ℝ}, SmoothBlock B H →
      (∀ z, 4 ≤ gauge z → H z = 0) →
      ∀ {μ : Measure (Point (n+n))} [IsLocallyFiniteMeasure μ] {s r A e c : ℝ}
        {U : Point (n+n)} {a : Space (n+n)} {L : Space k →ₗᵢ[ℝ] Space (n+n)},
        0 < r → 0 ≤ e → Fits (groupDiff n) μ s U r 90 A e a L c →
        let D := discrepancyConv μ a L c (dilated s r H)
        (∀ x ∈ closedBall (groupDiff n) U (10 * r), |D x| ≤ T * e) ∧
        ∀ x ∈ closedBall (groupDiff n) U (10 * r), ∀ y ∈ closedBall (groupDiff n) U (10 * r),
          |D x - D y| ≤ T * e / r * gauge (groupDiff n x y) := by
  refine ⟨17 * B, by positivity, ?_⟩
  intro n k H h hs μ _ s r A e c U a L hr _ hfit
  exact discrepancyConv_le hfit h hs hr

end Parabolic.Odd.Heis
