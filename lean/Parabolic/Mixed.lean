-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.BumpCut
public import Parabolic.GroupTriangle
public import Parabolic.ScalarPiece

@[expose] public section
open Set
open scoped ContDiff RealInnerProductSpace
noncomputable section
namespace Parabolic

namespace Mixed

/-- On a compact convex set, the second-variable derivative is uniformly
Lipschitz in the first variable. Apply the mean value theorem in the second. -/
theorem on_compact {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : IsCompact S) (hv : Convex ℝ S) {F : E → E → ℝ}
    (hF : ContDiff ℝ ∞ (Function.uncurry F)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ p ∈ S, ∀ p' ∈ S, ∀ y ∈ S, ∀ y' ∈ S,
      |(F p y - F p' y) - (F p y' - F p' y')| ≤ L * dist p p' * dist y y' := by
  let D := fun z : E × E => fderiv ℝ (F z.1) z.2
  have hD : ContDiff ℝ ∞ D := by
    have h : ContDiff ℝ ∞ (Function.uncurry fun z : E × E => F z.1) :=
      hF.comp (contDiff_fst.fst.prodMk contDiff_snd)
    exact h.fderiv contDiff_snd (by simp)
  obtain ⟨L, hL⟩ := hD.contDiffOn.exists_lipschitzOnWith (by simp) (hv.prod hv) (hS.prod hS)
  have hd (p : E) : Differentiable ℝ (F p) := by
    have h : ContDiff ℝ ∞ (F p) := hF.comp (contDiff_const.prodMk contDiff_id)
    exact h.differentiable (by simp)
  refine ⟨L, L.coe_nonneg, ?_⟩
  intro p hp p' hp' y hy y' hy'
  have hb (z : E) (hz : z ∈ S) :
      ‖fderiv ℝ (F p - F p') z‖ ≤ (L : ℝ) * dist p p' := by
    rw [fderiv_sub (hd p z) (hd p' z), ← dist_eq_norm]
    have h := hL.dist_le_mul (p, z) ⟨hp, hz⟩ (p', z) ⟨hp', hz⟩
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg] at h
    exact h
  have hm := hv.norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (hd p z).sub (hd p' z)) hb hy' hy
  simpa only [Pi.sub_apply, Real.norm_eq_abs, dist_eq_norm] using hm

variable {n : ℕ}

private theorem smooth_rotate : ContDiff ℝ ∞ (rotate (n := n)) := by
  let J : Space (n+n) →ₗ[ℝ] Space (n+n) :=
    { toFun := rotate
      map_add' := by
        intro x y
        apply sub_eq_iff_eq_add.mp
        rw [← rotate_sub, add_sub_cancel_right]
      map_smul' := rotate_smul }
  exact J.toContinuousLinearMap.contDiff

theorem smooth_groupDiff (n : ℕ) : ContDiff ℝ ∞ (Function.uncurry (groupDiff n)) := by
  have hi : ContDiff ℝ ∞ (fun z : Point (n+n) × Point (n+n) =>
      inner ℝ (rotate z.2.1) z.1.1) :=
    (smooth_rotate.comp contDiff_snd.fst).inner ℝ contDiff_fst.fst
  unfold Function.uncurry groupDiff
  fun_prop

private theorem swap (x y : Point (n+n)) : groupDiff n x y = -groupDiff n y x := by
  apply Prod.ext
  · simp [groupDiff]
  · simp only [groupDiff, Prod.snd_neg, rotate_skew y.1 x.1]
    ring

private theorem gauge_comm (x y : Point (n+n)) :
    gauge (groupDiff n x y) = gauge (groupDiff n y x) := by
  rw [swap, gauge_neg]

private theorem rotation_norm (x : Space (n+n)) : ‖rotate x‖ = ‖x‖ := by
  have h : rotate (rotate x) = -x := by
    ext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;>
      simp only [rotate_left, rotate_right, PiLp.neg_apply]
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp
  rw [← real_inner_self_eq_norm_sq, rotate_skew, h, inner_neg_left, neg_neg,
    real_inner_self_eq_norm_sq]

private theorem box {x : Point (n+n)} (hx : gauge x ≤ 5) :
    x ∈ Metric.closedBall (0 : Point (n+n)) 7 := by
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
  have ht := (four_mul_abs_snd_le_gauge_sq x).trans (pow_le_pow_left₀ (gauge_nonneg x) hx 2)
  exact max_le (by linarith only [spatial_le_gauge x, hx]) (by linarith only [ht])

private theorem shear {a b D : ℝ} (h₀ : 0 ≤ D) (hd : D ≤ 1)
    (hi : |b| ≤ 5 * D) (ht : 4 * |a - b / 2| ≤ D ^ 2) : |a| ≤ 3 * D := by
  have hab : 4 * |a - b / 2| ≤ D := ht.trans (by nlinarith)
  obtain ⟨hi₁, hi₂⟩ := abs_le.mp hi
  exact abs_le.mpr ⟨by linarith [neg_le_abs (a - b / 2)], by linarith [le_abs_self (a - b / 2)]⟩

private theorem dist_bound {x y : Point (n+n)} (hy : gauge y ≤ 5)
    (hd : gauge (groupDiff n x y) ≤ 1) : dist x y ≤ 3 * gauge (groupDiff n x y) := by
  have hx : ‖x.1 - y.1‖ ≤ gauge (groupDiff n x y) := spatial_le_gauge (groupDiff n x y)
  have hi : |inner ℝ (rotate y.1) x.1| ≤ 5 * gauge (groupDiff n x y) := by
    have h := abs_real_inner_le_norm (rotate y.1) (x.1 - y.1)
    rw [inner_sub_right, rotate_orthogonal, sub_zero, rotation_norm] at h
    exact h.trans (mul_le_mul ((spatial_le_gauge y).trans hy) hx (norm_nonneg _) (by norm_num))
  rw [Prod.dist_eq, max_le_iff]
  constructor
  · rw [dist_eq_norm]
    exact hx.trans (le_mul_of_one_le_left (gauge_nonneg _) (by norm_num))
  · rw [Real.dist_eq]
    exact shear (a := x.2 - y.2) (gauge_nonneg _) hd hi
      (four_mul_abs_snd_le_gauge_sq (groupDiff n x y))

variable {H : Point (n+n) → ℝ}

/-- Compact estimate for two short increments. -/
theorem on_ball (hs : ContDiff ℝ ∞ H) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ p p' y y' : Point (n+n),
      gauge p ≤ 5 → gauge p' ≤ 5 → gauge y ≤ 5 → gauge y' ≤ 5 →
      gauge (groupDiff n p p') ≤ 1 → gauge (groupDiff n y y') ≤ 1 →
      |(H (groupDiff n p y) - H (groupDiff n p' y)) -
        (H (groupDiff n p y') - H (groupDiff n p' y'))| ≤
        L * gauge (groupDiff n p p') * gauge (groupDiff n y y') := by
  let F := fun p y => H (groupDiff n p y)
  have hF : ContDiff ℝ ∞ (Function.uncurry F) := hs.comp (smooth_groupDiff n)
  obtain ⟨L, hL, hh⟩ := on_compact (isCompact_closedBall (0 : Point (n+n)) 7)
    (convex_closedBall _ _) hF
  refine ⟨9 * L, by positivity, ?_⟩
  intro p p' y y' hp hp' hy hy' hpp hyy
  refine (hh p (box hp) p' (box hp') y (box hy) y' (box hy')).trans ?_
  calc
    _ ≤ L * (3 * gauge (groupDiff n p p')) * (3 * gauge (groupDiff n y y')) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (dist_bound hp' hpp) hL)
        (dist_bound hy' hyy) dist_nonneg (mul_nonneg hL (mul_nonneg (by norm_num) (gauge_nonneg _)))
    _ = _ := by ring

/-- Translate by y before applying the compact estimate. If the first
separation exceeds four, all four evaluations already vanish. -/
theorem short_increments (hs : ContDiff ℝ ∞ H) (hz : ∀ z, 2 ≤ gauge z → H z = 0) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ p p' y y' : Point (n+n),
      gauge (groupDiff n p p') ≤ 1 → gauge (groupDiff n y y') ≤ 1 →
      |(H (groupDiff n p y) - H (groupDiff n p' y)) -
        (H (groupDiff n p y') - H (groupDiff n p' y'))| ≤
        L * gauge (groupDiff n p p') * gauge (groupDiff n y y') := by
  obtain ⟨L, hL, hb⟩ := on_ball hs
  refine ⟨L, hL, ?_⟩
  intro p p' y y' hpp hyy
  have hy' : gauge (groupDiff n y' y) ≤ 1 := by rwa [gauge_comm]
  by_cases h : gauge (groupDiff n p y) ≤ 4
  · have hp' : gauge (groupDiff n p' y) ≤ 5 := by
      have hp : gauge (groupDiff n p' p) ≤ 1 := by rwa [gauge_comm]
      linarith only [group_triangle n p' p y, hp, h]
    have hd := (group_homogeneous n).translate
    have he := hb (groupDiff n p y) (groupDiff n p' y) (groupDiff n y y) (groupDiff n y' y)
      (h.trans (by norm_num)) hp' (by simp [(group_homogeneous n).diag])
      (hy'.trans (by norm_num)) (by rwa [hd]) (by rwa [hd])
    simpa only [hd] using he
  have hp' : 3 ≤ gauge (groupDiff n p' y) := by
    linarith only [h, hpp, group_triangle n p p' y]
  have hy : 2 ≤ gauge (groupDiff n p y') := by
    linarith only [h, hy', group_triangle n p y' y]
  have hpy : 2 ≤ gauge (groupDiff n p' y') := by
    linarith only [hp', hy', group_triangle n p' y' y]
  rw [hz _ (show 2 ≤ gauge (groupDiff n p y) by linarith only [h]),
    hz _ (le_trans (by norm_num) hp'), hz _ hy, hz _ hpy]
  simp only [sub_self, abs_zero]
  exact mul_nonneg (mul_nonneg hL (gauge_nonneg _)) (gauge_nonneg _)

/-- The first differences in each variable are controlled globally.
For the second variable, reflect the profile before translating. -/
theorem first_differences (hs : ContDiff ℝ ∞ H) (hz : ∀ z, 2 ≤ gauge z → H z = 0) :
    ∃ A : ℝ, 0 < A ∧
      (∀ p p' y, |H (groupDiff n p y) - H (groupDiff n p' y)| ≤ A * gauge (groupDiff n p p')) ∧
      (∀ p y y', |H (groupDiff n p y) - H (groupDiff n p y')| ≤ A * gauge (groupDiff n y y')) := by
  obtain ⟨C, hC, _, h₁⟩ := BumpCut.profile_bounds H hs hz
  obtain ⟨D, _, _, h₂⟩ := BumpCut.profile_bounds (fun z => H (-z)) (hs.comp contDiff_id.neg)
    (fun z h => hz _ (by rwa [gauge_neg]))
  refine ⟨max C D, lt_max_of_lt_left hC, ?_, ?_⟩
  · intro p p' y
    have h := h₁ (groupDiff n p y) (groupDiff n p' y)
    rw [(group_homogeneous n).translate] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (gauge_nonneg _))
  · intro p y y'
    have h := h₂ (groupDiff n y p) (groupDiff n y' p)
    rw [(group_homogeneous n).translate, ← swap, ← swap] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (gauge_nonneg _))

private theorem long_increment {u v A C d e : ℝ} (hA : 2 * A ≤ C) (hd : 0 ≤ d) (he : 1 ≤ e)
    (hu : |u| ≤ A * d) (hv : |v| ≤ A * d) : |u - v| ≤ C * d * e := by
  have h : |u - v| ≤ C * d := calc
    _ ≤ |u| + |v| := abs_sub _ _
    _ ≤ A * d + A * d := add_le_add hu hv
    _ = 2 * A * d := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hA hd
  exact h.trans (le_mul_of_one_le_right ((abs_nonneg _).trans h) he)

end Mixed

variable {n : ℕ}

/-- Global first and mixed differences for a smooth profile vanishing at gauge two
and beyond. Simultaneous translation removes any restriction on the centers. -/
theorem group_mixed_estimate {H : Point (n+n) → ℝ}
    (hs : ContDiff ℝ ∞ H) (hz : ∀ z, 2 ≤ gauge z → H z = 0) :
    ∃ C : ℝ, 0 < C ∧
      (∀ p y y', |H (groupDiff n p y) - H (groupDiff n p y')| ≤ C * gauge (groupDiff n y y')) ∧
      ∀ p p' y y', |(H (groupDiff n p y) - H (groupDiff n p' y)) -
        (H (groupDiff n p y') - H (groupDiff n p' y'))| ≤
        C * gauge (groupDiff n p p') * gauge (groupDiff n y y') := by
  obtain ⟨L, _, hshort⟩ := Mixed.short_increments hs hz
  obtain ⟨A, hA, hp, hy⟩ := Mixed.first_differences hs hz
  let C := max (2 * A) L
  have hC : 2 * A ≤ C := le_max_left _ _
  refine ⟨C, lt_of_lt_of_le (by positivity) hC, ?_, ?_⟩
  · intro p y y'
    exact (hy p y y').trans (mul_le_mul_of_nonneg_right (by linarith only [hA, hC])
      (gauge_nonneg _))
  intro p p' y y'
  rcases le_total (gauge (groupDiff n y y')) 1 with hyy | hyy
  · rcases le_total (gauge (groupDiff n p p')) 1 with hpp | hpp
    · exact (hshort p p' y y' hpp hyy).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (gauge_nonneg _)) (gauge_nonneg _))
    · rw [sub_sub_sub_comm, mul_right_comm C]
      exact Mixed.long_increment hC (gauge_nonneg _) hpp (hy p y y') (hy p' y y')
  · exact Mixed.long_increment hC (gauge_nonneg _) hyy (hp p p' y) (hp p p' y')

/-- Direct application to the smooth time primitive of a scalar annular piece. -/
theorem scalarPrimitive_group_mixed_estimate (n : ℕ) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      (∀ p y y', |scalarPrimitive s (groupDiff n p y) - scalarPrimitive s (groupDiff n p y')| ≤
        C * gauge (groupDiff n y y')) ∧
      ∀ p p' y y', |(scalarPrimitive s (groupDiff n p y) - scalarPrimitive s (groupDiff n p' y)) -
        (scalarPrimitive s (groupDiff n p y') - scalarPrimitive s (groupDiff n p' y'))| ≤
        C * gauge (groupDiff n p p') * gauge (groupDiff n y y') := by
  apply group_mixed_estimate (contDiff_scalarPrimitive s)
  intro z hz
  rw [scalarPrimitive, χ_eq_one (by linarith : 2 ≤ 2 * gauge z), χ_eq_one hz,
    sub_self, mul_zero]

end Parabolic
