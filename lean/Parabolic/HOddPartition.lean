-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HOddBase
public import Parabolic.Mixed

@[expose] public section
open Set
open scoped Classical ContDiff RealInnerProductSpace
noncomputable section
namespace Parabolic.Odd.Heis

variable {n N : ℕ} {r R B C : ℝ} {g f : Point (n+n) → ℝ}

private theorem shift_origin (x : Point (n+n)) : shift x 0 = x := by
  rw [shift, neg_zero, groupDiff_comm_neg, groupDiff_zero_right, neg_neg]

private theorem shift_diff (x z : Point (n+n)) : groupDiff n (shift x z) x = -z := by
  simpa only [neg_neg, shift] using group_invertibleTranslations n (-z) (-x)

private theorem shift_distance (x z : Point (n+n)) :
    gauge (groupDiff n x (shift x z)) = gauge z := by
  rw [gauge_groupDiff_comm, shift_diff, gauge_neg]

/-- In coordinates based at any center the right displacement is simply dilated. -/
theorem normalizeMap_shift (U : Point (n+n)) (r : ℝ) (x z : Point (n+n)) :
    normalizeMap (groupDiff n) U r (shift x z) =
      shift (normalizeMap (groupDiff n) U r x) (scale r⁻¹ z) := by
  let T := normalizeMap (groupDiff n) U r
  have he : groupDiff n (T (shift x z)) (T x) = -scale r⁻¹ z := by
    unfold T normalizeMap
    rw [(group_homogeneous n).dilate, (group_homogeneous n).translate, shift_diff]
    simp [scale]
  exact (group_invertibleTranslations n (T (shift x z)) (T x)).symm.trans
    (congrArg (fun q => groupDiff n q (-(T x))) he)

theorem Test.mono (h : Test R B g) (hr : 0 < r) (hle : r ≤ R) (hB : 0 ≤ B) (hC : B ≤ C) :
    Test r C g := by
  have h₁ := div_le_div₀ (hB.trans hC) hC hr hle
  have h₂ := div_le_div₀ (hB.trans hC) hC (sq_pos_of_pos hr) (pow_le_pow_left₀ hr.le hle 2)
  have h₄ : 4 * r ≤ 4 * R := by linarith
  refine ⟨fun x => (h.size x).trans hC, ?_, ?_, ?_⟩
  · exact fun x y => (h.lip x y).trans (mul_le_mul_of_nonneg_right h₁ (gauge_nonneg _))
  · intro x y z hz
    exact (h.mixed x y z (hz.trans h₄)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₂ (gauge_nonneg _)) (gauge_nonneg _))
  · intro x z w hz hw
    exact (h.move x z w (hz.trans h₄) (hw.trans h₄)).trans
      (add_le_add (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
        (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _)))

theorem Test.continuous (h : Test r B g) : Continuous g :=
  NetPartition.continuous_of_gauge_lip (group_homogeneous n) h.lip

theorem Test.lip_shift (h : Test r B g) (x z : Point (n+n)) :
    |g x - g (shift x z)| ≤ B / r * gauge z := by
  simpa only [shift_distance] using h.lip x (shift x z)

private theorem abs_prod_le {x y a b : ℝ} (hx : |x| ≤ a) (hy : |y| ≤ b) :
    |x * y| ≤ a * b := by
  rw [abs_mul]
  exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

/-- Expand the two products in opposite orders so the first differences
between base points are always evaluated before the right displacement. -/
theorem Test.mul (hf : Test r B f) (hg : Test r C g)
    (hr : 0 < r) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    Test r (4 * B * C) (fun x => f x * g x) := by
  constructor
  · intro x
    exact (abs_prod_le (hf.size x) (hg.size x)).trans (by nlinarith [mul_nonneg hB hC])
  · intro x y
    have hd := gauge_nonneg (groupDiff n x y)
    refine (NetPartition.mul_diff (hf.size x) (hg.size y) (hf.lip x y) (hg.lip x y)).trans ?_
    have hn : 0 ≤ B * C / r * gauge (groupDiff n x y) := by positivity
    simp only [div_eq_mul_inv] at hn ⊢
    linarith only [hn]
  · intro x y z hz
    rw [show f x * g x - f (shift x z) * g (shift x z) -
        (f y * g y - f (shift y z) * g (shift y z)) =
      ((f x - f y) * (g x - g (shift x z)) + (f y - f (shift y z)) * (g x - g y)) +
      (f (shift y z) * ((g x - g (shift x z)) - (g y - g (shift y z))) +
        ((f x - f (shift x z)) - (f y - f (shift y z))) * g (shift x z)) by ring]
    have h₁ := abs_prod_le (hf.lip x y) (hg.lip_shift x z)
    have h₂ := abs_prod_le (hf.lip_shift y z) (hg.lip x y)
    have h₃ := abs_prod_le (hf.size (shift y z)) (hg.mixed x y z hz)
    have h₄ := abs_prod_le (hf.mixed x y z hz) (hg.size (shift x z))
    refine (abs_add_le _ _).trans ((add_le_add
      ((abs_add_le _ _).trans (add_le_add h₁ h₂))
      ((abs_add_le _ _).trans (add_le_add h₃ h₄))).trans_eq ?_)
    ring
  · intro x z w hz hw
    refine (NetPartition.mul_diff (hf.size (shift x z)) (hg.size (shift x w))
      (hf.move x z w hz hw) (hg.move x z w hz hw)).trans ?_
    have h₁ : 0 ≤ B * C / r * ‖z.1 - w.1‖ := by positivity
    have h₂ : 0 ≤ B * C / r ^ 2 * |z.2 - w.2| := by positivity
    simp only [div_eq_mul_inv] at h₁ h₂ ⊢
    linarith only [h₁, h₂]

/-! ### Uniform estimates in normalized group coordinates -/

private theorem rotation_norm (v : Space (n+n)) : ‖rotate v‖ = ‖v‖ := by
  have h : rotate (rotate v) = -v := by
    ext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;>
      simp only [rotate_left, rotate_right, PiLp.neg_apply]
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp
  rw [← real_inner_self_eq_norm_sq, rotate_skew, h, inner_neg_left, neg_neg,
    real_inner_self_eq_norm_sq]

private theorem dist_short {x y : Point (n+n)} (hy : gauge y ≤ 7)
    (hd : gauge (groupDiff n x y) ≤ 1) : dist x y ≤ 4 * gauge (groupDiff n x y) := by
  let D := gauge (groupDiff n x y)
  have h₀ : 0 ≤ D := gauge_nonneg _
  have hh : ‖x.1 - y.1‖ ≤ D := spatial_le_gauge (groupDiff n x y)
  have hi : |inner ℝ (rotate y.1) x.1| ≤ 7 * D := by
    have h := abs_real_inner_le_norm (rotate y.1) (x.1 - y.1)
    rw [inner_sub_right, rotate_orthogonal, sub_zero, rotation_norm] at h
    exact h.trans (mul_le_mul ((spatial_le_gauge y).trans hy) hh (norm_nonneg _) (by norm_num))
  have ht : 4 * |x.2 - y.2 - inner ℝ (rotate y.1) x.1 / 2| ≤ D :=
    (four_mul_abs_snd_le_gauge_sq (groupDiff n x y)).trans
      (show D ^ 2 ≤ D by rw [sq]; exact mul_le_of_le_one_right h₀ hd)
  rw [Prod.dist_eq, max_le_iff, dist_eq_norm, Real.dist_eq]
  refine ⟨hh.trans (le_mul_of_one_le_left h₀ (by norm_num)), ?_⟩
  change |x.2 - y.2| ≤ 4 * D
  obtain ⟨hi₁, hi₂⟩ := abs_le.mp hi
  rw [abs_le]
  constructor <;> linarith only [ht, hi₁, hi₂, h₀,
    neg_le_abs (x.2 - y.2 - inner ℝ (rotate y.1) x.1 / 2),
    le_abs_self (x.2 - y.2 - inner ℝ (rotate y.1) x.1 / 2)]

private theorem dist_origin {z : Point (n+n)} (hz : gauge z ≤ 4) :
    dist z 0 ≤ gauge z := by
  rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
  refine max_le (spatial_le_gauge z) ?_
  nlinarith only [four_mul_abs_snd_le_gauge_sq z, mul_le_mul_of_nonneg_left hz (gauge_nonneg z)]

private theorem in_box {x : Point (n+n)} (hx : gauge x ≤ 7) :
    x ∈ Metric.closedBall (0 : Point (n+n)) 13 := by
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
  have ht := (four_mul_abs_snd_le_gauge_sq x).trans (pow_le_pow_left₀ (gauge_nonneg x) hx 2)
  exact max_le (by linarith only [spatial_le_gauge x, hx]) (by linarith only [ht])

private theorem shift_vanish {x z : Point (n+n)} (hx : 6 ≤ gauge x) (hz : gauge z ≤ 4) :
    BumpCut.unitCut (shift x z) = 0 := by
  have ht := group_triangle n x (shift x z) 0
  rw [groupDiff_zero_right, groupDiff_zero_right, shift_distance] at ht
  exact (BumpCut.unit_zero (by linarith : 2 ≤ gauge (shift x z))).1

private theorem smooth_movedCut (n : ℕ) :
    ContDiff ℝ ∞ (Function.uncurry
      (fun x z : Point (n+n) => BumpCut.unitCut (shift x z))) :=
  BumpCut.smooth_unitCut.comp
    ((Mixed.smooth_groupDiff n).comp (contDiff_snd.neg.prodMk contDiff_fst.neg))

private theorem unit_move (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x z w : Point (n+n), gauge z ≤ 4 → gauge w ≤ 4 →
      |BumpCut.unitCut (shift x z) - BumpCut.unitCut (shift x w)| ≤ A * dist z w := by
  let S := Metric.closedBall (0 : Point (n+n)) 13
  have hc : IsCompact S := isCompact_closedBall _ _
  have hv : Convex ℝ S := convex_closedBall _ _
  obtain ⟨A, hA⟩ := (smooth_movedCut n).contDiffOn.exists_lipschitzOnWith
    (by simp) (hv.prod hv) (hc.prod hc)
  refine ⟨A, A.coe_nonneg, ?_⟩
  intro x z w hz hw
  by_cases hx : 6 ≤ gauge x
  · rw [shift_vanish hx hz, shift_vanish hx hw, sub_self, abs_zero]
    exact mul_nonneg A.coe_nonneg dist_nonneg
  have hx' : x ∈ S := in_box (by linarith)
  have ht := hA.dist_le_mul (x,z) ⟨hx', in_box (by linarith)⟩ (x,w)
    ⟨hx', in_box (by linarith)⟩
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq] at ht
  exact ht

private theorem unit_mixed (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x y z : Point (n+n), gauge z ≤ 4 →
      |(BumpCut.unitCut x - BumpCut.unitCut (shift x z)) -
        (BumpCut.unitCut y - BumpCut.unitCut (shift y z))| ≤
        B * gauge (groupDiff n x y) * gauge z := by
  obtain ⟨A, hA, hmove⟩ := unit_move n
  obtain ⟨L, hL, hm⟩ := Mixed.on_compact (isCompact_closedBall (0 : Point (n+n)) 13)
    (convex_closedBall _ _) (smooth_movedCut n)
  let B := max (2 * A) (4 * L)
  have ha : 2 * A ≤ B := le_max_left _ _
  have hl : 4 * L ≤ B := le_max_right _ _
  have hB : 0 ≤ B := (mul_nonneg zero_le_two hA).trans ha
  refine ⟨B, hB, ?_⟩
  intro x y z hz
  have hd := gauge_nonneg (groupDiff n x y)
  have hz₀ := gauge_nonneg z
  by_cases hfar : 1 ≤ gauge (groupDiff n x y)
  · have h (p : Point (n+n)) :
        |BumpCut.unitCut p - BumpCut.unitCut (shift p z)| ≤ A * gauge z := by
      have h₀ := hmove p 0 z (by rw [gauge_zero]; norm_num) hz
      rw [shift_origin, dist_comm] at h₀
      exact h₀.trans (mul_le_mul_of_nonneg_left (dist_origin hz) hA)
    refine (abs_sub _ _).trans ((add_le_add (h x) (h y)).trans ?_)
    rw [← two_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ha.trans (le_mul_of_one_le_right hB hfar)) hz₀
  by_cases hout : 6 ≤ gauge x ∧ 6 ≤ gauge y
  · rw [(BumpCut.unit_zero (show 2 ≤ gauge x by linarith [hout.1])).1,
      (BumpCut.unit_zero (show 2 ≤ gauge y by linarith [hout.2])).1,
      shift_vanish hout.1 hz, shift_vanish hout.2 hz]
    simp only [sub_self, abs_zero]
    positivity
  have ht := group_triangle n x y 0
  have ht' := group_triangle n y x 0
  rw [groupDiff_zero_right, groupDiff_zero_right] at ht ht'
  rw [gauge_groupDiff_comm y x] at ht'
  have hx : gauge x ≤ 7 := by
    by_contra! h
    exact hout ⟨by linarith, by linarith⟩
  have hy : gauge y ≤ 7 := by
    by_contra! h
    exact hout ⟨by linarith, by linarith⟩
  have h := hm x (in_box hx) y (in_box hy) 0 (Metric.mem_closedBall_self (by norm_num))
    z (in_box (by linarith))
  rw [shift_origin, shift_origin, sub_sub_sub_comm, dist_comm (0 : Point (n+n))] at h
  refine h.trans (mul_le_mul ?_ (dist_origin hz) dist_nonneg (mul_nonneg hB hd))
  exact (mul_le_mul_of_nonneg_left (dist_short hy (le_of_not_ge hfar)) hL).trans
    (by rw [← mul_assoc, mul_comm L]; exact mul_le_mul_of_nonneg_right hl hd)

private theorem displacement_dist (hr : 0 < r) (z w : Point (n+n)) :
    dist (scale r⁻¹ z) (scale r⁻¹ w) ≤
      r⁻¹ * ‖z.1 - w.1‖ + (r⁻¹) ^ 2 * |z.2 - w.2| := by
  rw [Prod.dist_eq]
  simp only [scale, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.mpr hr), abs_of_nonneg (sq_nonneg r⁻¹)]
  exact max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity))

/-! ### The cutoff at radius `r` -/

/-- The normalized unit profile in left-translated coordinates. -/
abbrev parCut (r : ℝ) (U x : Point (n+n)) : ℝ := BumpCut.phi r U x

abbrev parTime (r : ℝ) (U x : Point (n+n)) : ℝ := BumpCut.psi r U x

theorem parCut_eq (r : ℝ) (U x : Point (n+n)) :
    parCut r U x = BumpCut.unitCut (normalizeMap (groupDiff n) U r x) := rfl

theorem parCut_one (hr : 0 < r) {U x : Point (n+n)} (hx : gauge (groupDiff n U x) ≤ r) :
    parCut r U x = 1 := BumpCut.phi_one hr hx

theorem parCut_zero (hr : 0 < r) {U x : Point (n+n)} (hx : 2 * r ≤ gauge (groupDiff n U x)) :
    parCut r U x = 0 ∧ parTime r U x = 0 := BumpCut.outer_zero hr hx

theorem parCut_mem (r : ℝ) (U x : Point (n+n)) : parCut r U x ∈ Icc (0 : ℝ) 1 :=
  BumpCut.unitCut_mem _

private theorem scaled_short (hr : 0 < r) {z : Point (n+n)} (hz : gauge z ≤ 4 * r) :
    gauge (scale r⁻¹ z) ≤ 4 := by
  rw [gauge_scale (inv_pos.mpr hr), inv_mul_le_iff₀ hr, mul_comm]
  exact hz

theorem parCut_mixed (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ r : ℝ, 0 < r → ∀ U x y z : Point (n+n), gauge z ≤ 4 * r →
      |(parCut r U x - parCut r U (shift x z)) -
        (parCut r U y - parCut r U (shift y z))| ≤
        A / r ^ 2 * gauge (groupDiff n x y) * gauge z := by
  obtain ⟨A, hA, hm⟩ := unit_mixed n
  refine ⟨A + 1, by positivity, ?_⟩
  intro r hr U x y z hz
  simp only [parCut_eq, normalizeMap_shift]
  refine (hm _ _ _ (scaled_short hr hz)).trans ?_
  rw [(group_homogeneous n).gauge_normalizeMap hr, gauge_scale (inv_pos.mpr hr)]
  calc
    _ = A / r ^ 2 * gauge (groupDiff n x y) * gauge z := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)) (gauge_nonneg _)) (gauge_nonneg _)

theorem parCut_move (n : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ r : ℝ, 0 < r → ∀ U x z w : Point (n+n),
      gauge z ≤ 4 * r → gauge w ≤ 4 * r →
      |parCut r U (shift x z) - parCut r U (shift x w)| ≤
        A / r * ‖z.1 - w.1‖ + A / r ^ 2 * |z.2 - w.2| := by
  obtain ⟨A, hA, hm⟩ := unit_move n
  refine ⟨A, hA, ?_⟩
  intro r hr U x z w hz hw
  simp only [parCut_eq, normalizeMap_shift]
  refine (hm _ _ _ (scaled_short hr hz) (scaled_short hr hw)).trans
    ((mul_le_mul_of_nonneg_left (displacement_dist hr z w) hA).trans_eq ?_)
  ring

/-- A single bound for the bump data and both displacement estimates. -/
theorem parCut_uniform (n : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ r : ℝ, 0 < r →
      (∀ J : Finset (Point (n+n)), NetBumps (groupDiff n) J r B (parCut r) (parTime r)) ∧
      ∀ U : Point (n+n), Test r B (parCut r U) := by
  obtain ⟨A, _, hmix⟩ := parCut_mixed n
  obtain ⟨D, _, hmove⟩ := parCut_move n
  obtain ⟨C, _, hbounds⟩ := BumpCut.uniform_bounds n
  let B := max (max 1 C) (max A D)
  have hB : 1 ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hc : C ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have ha : A ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hd : D ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B, hB, ?_⟩
  intro r hr
  obtain ⟨hsize, hφ, hψ⟩ := hbounds r hr
  have hl (U x y : Point (n+n)) :
      |parCut r U x - parCut r U y| ≤ B / r * gauge (groupDiff n x y) :=
    (hφ U x y).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc hr.le)
      (gauge_nonneg _))
  constructor
  · intro J
    refine ⟨fun U _ => parCut_mem r U, fun _ _ _ hx => parCut_one hr (le_of_lt hx),
      fun _ _ _ hx => parCut_zero hr hx.le, fun U _ => BumpCut.hasDerivAt_phi r U,
      fun U _ x => (hsize U x).trans hc, fun U _ => hl U, ?_⟩
    intro U _ x y
    exact (hψ U x y).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc hr.le)
      (gauge_nonneg _))
  · intro U
    refine ⟨?_, hl U, ?_, ?_⟩
    · intro x
      rw [abs_of_nonneg (parCut_mem r U x).1]
      exact (parCut_mem r U x).2.trans hB
    · intro x y z hz
      exact (hmix r hr U x y z hz).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha (sq_nonneg r))
          (gauge_nonneg _)) (gauge_nonneg _))
    · intro x z w hz hw
      exact (hmove r hr U x z w hz hw).trans (add_le_add
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hd hr.le) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hd (sq_nonneg r)) (abs_nonneg _)))

/-- A cutoff for the inner sixteenth of a ball, zero from radius `R / 8` on. -/
theorem exists_cutoff (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (p : Point (n+n)) (R : ℝ), 0 < R →
      ∃ χ : Point (n+n) → ℝ, Test (R / 16) B χ ∧
        (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x, gauge (groupDiff n p x) ≤ R / 16 → χ x = 1) ∧
        (∀ x, R / 8 ≤ gauge (groupDiff n p x) → χ x = 0) := by
  obtain ⟨B, hB, h⟩ := parCut_uniform n
  refine ⟨B, zero_lt_one.trans_le hB, ?_⟩
  intro p R hR
  have hr : 0 < R / 16 := by positivity
  exact ⟨parCut (R / 16) p, (h _ hr).2 p, parCut_mem _ p, fun _ => parCut_one hr,
    fun x hx => (parCut_zero hr (U := p) (x := x) (by linarith)).1⟩

/-! ### Products and the time partition -/

/-- A product of `m` tests costs at most `(4 * B)^m`. -/
theorem test_prod {ι : Type*} (I : Finset ι) {F : ι → Point (n+n) → ℝ}
    (hr : 0 < r) (hB : 0 ≤ B) (h : ∀ i ∈ I, Test r B (F i)) :
    Test r ((4 * B) ^ I.card) (fun x => ∏ i ∈ I, F i x) := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero]
    refine ⟨fun _ => by norm_num, ?_, ?_, ?_⟩
    · intro x y
      rw [sub_self, abs_zero]
      exact mul_nonneg (by positivity) (gauge_nonneg _)
    · intro x y z _
      simp only [sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (gauge_nonneg _)) (gauge_nonneg _)
    · intro x z w _ _
      rw [sub_self, abs_zero]
      positivity
  | @insert i I hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) hr hB (by positivity)

theorem Test.one_sub {g : Point (n+n) → ℝ} (hg : Test r B g) (hB : 1 ≤ B)
    (h : ∀ x, g x ∈ Icc (0 : ℝ) 1) : Test r B (fun x => 1 - g x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    rw [abs_of_nonneg (sub_nonneg.mpr (h x).2)]
    exact (sub_le_self _ (h x).1).trans hB
  · intro x y
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact hg.lip x y
  · intro x y z hz
    rw [show (1 - g x - (1 - g (shift x z))) - (1 - g y - (1 - g (shift y z))) =
      -((g x - g (shift x z)) - (g y - g (shift y z))) by ring, abs_neg]
    exact hg.mixed x y z hz
  · intro x z w hz hw
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact hg.move x z w hz hw

open NetPartition

variable {J : Finset (Point (n+n))} {φ ψ : Point (n+n) → Point (n+n) → ℝ} {u : Point (n+n)}

/-- Outside the doubled ball of `u` the central factor is zero. Inside it every
factor based more than four radii away is identically one. -/
theorem theta_local_prod (hr : 0 < r) (h : NetBumps (groupDiff n) J r B φ ψ) (hu : u ∈ J) :
    theta J φ u = fun x =>
      ∏ j ∈ (upTo J u).filter (fun j => gauge (groupDiff n u j) ≤ 4 * r), factor φ u x j := by
  funext x
  have hu₀ : u ∈ upTo J u := Finset.mem_insert_self _ _
  by_cases hx : φ u x = 0
  · have hz : factor φ u x u = 0 := by simp [factor, hx]
    have huu : gauge (groupDiff n u u) ≤ 4 * r := by
      rw [(group_homogeneous n).diag, gauge_zero]
      positivity
    unfold theta
    rw [Finset.prod_eq_zero hu₀ hz, Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨hu₀, huu⟩) hz]
  have hux : gauge (groupDiff n u x) ≤ 2 * r := le_of_not_gt fun hlt => hx (h.vanish u hu x hlt).1
  symm
  refine Finset.prod_subset (Finset.filter_subset _ _) ?_
  intro j hj hfar
  have hj' : 4 * r < gauge (groupDiff n u j) :=
    lt_of_not_ge fun hle => hfar (Finset.mem_filter.mpr ⟨hj, hle⟩)
  have hne : j ≠ u := by
    rintro rfl
    rw [(group_homogeneous n).diag, gauge_zero] at hj'
    linarith
  have hdist : 2 * r < gauge (groupDiff n j x) := by
    rw [gauge_groupDiff_comm]
    linarith only [group_triangle n u x j, hj', hux]
  rw [factor, ite_eq_right hne, (h.vanish j (upTo_subset hu hj) x hdist).1, sub_zero]

/-- The overlap bound at the center controls the entire local product. -/
theorem theta_test (hr : 0 < r) (hB : 1 ≤ B) (h : NetBumps (groupDiff n) J r B φ ψ)
    (ht : ∀ j ∈ J, Test r B (φ j))
    (hov : ∀ x, (J.filter fun j => gauge (groupDiff n x j) ≤ 10 * r).card ≤ N)
    (hu : u ∈ J) : Test r ((4 * B) ^ N) (theta J φ u) := by
  let I := (upTo J u).filter (fun j => gauge (groupDiff n u j) ≤ 4 * r)
  have hI : I.card ≤ N := by
    refine (Finset.card_le_card ?_).trans (hov u)
    intro j hj
    obtain ⟨hj, hd⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨upTo_subset hu hj, by linarith⟩
  let F (j x : Point (n+n)) := factor φ u x j
  have hf (j) (hj : j ∈ I) : Test r B (F j) := by
    have hjJ := upTo_subset hu (Finset.mem_filter.mp hj).1
    by_cases he : j = u
    · simpa only [F, factor, ite_eq_left he] using ht j hjJ
    · simpa only [F, factor, ite_eq_right he] using (ht j hjJ).one_sub hB (h.range j hjJ)
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  rw [theta_local_prod hr h hu]
  exact (test_prod I hr hB₀ hf).mono hr le_rfl (by positivity)
    (pow_le_pow_right₀ (by linarith) hI)

private theorem enlarge_bump_bound {C : ℝ} (h : NetBumps (groupDiff n) J r B φ ψ)
    (hr : 0 < r) (hle : B ≤ C) : NetBumps (groupDiff n) J r C φ ψ := by
  have hscale (x y : Point (n+n)) : B / r * gauge (groupDiff n x y) ≤ C / r * gauge (groupDiff n x y) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle hr.le) (gauge_nonneg _)
  exact ⟨h.range, h.one, h.vanish, h.time, fun j hj x => (h.size j hj x).trans hle,
    fun j hj x y => (h.lip j hj x y).trans (hscale x y),
    fun j hj x y => (h.lip_time j hj x y).trans (hscale x y)⟩

/-- Separated nets carrying a time partition whose individual functions
satisfy the mixed and moving displacement estimates with a dimension-dependent constant. -/
theorem odd_partition (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∃ N : ℕ, ∀ (E : Set (Point (n+n))) (p : Point (n+n)), p ∈ E →
      ∀ R r : ℝ, 0 < R → 0 < r →
      ∃ (J : Finset (Point (n+n))) (θ τ : Point (n+n) → Point (n+n) → ℝ),
        (↑J : Set (Point (n+n))) ⊆ E ∩ closedBall (groupDiff n) p R ∧
        (↑J : Set (Point (n+n))).Pairwise (fun x y => r ≤ gauge (groupDiff n x y)) ∧
        (∀ x, (J.filter (fun U => x ∈ closedBall (groupDiff n) U (10 * r))).card ≤ N) ∧
        TimePartition (groupDiff n) J (E ∩ closedBall (groupDiff n) p R) r B N θ τ ∧
        ∀ U ∈ J, Test r B (θ U) := by
  obtain ⟨N, hnet⟩ := (group_homogeneous n).finite_net gauge_groupDiff_comm
  obtain ⟨A, hA, hcut⟩ := parCut_uniform n
  have hA₀ := zero_lt_one.trans_le hA
  let B := max A ((4 * A) ^ N)
  have hAB : A ≤ B := le_max_left _ _
  have hB := hA₀.trans_le hAB
  refine ⟨B, hB, N, ?_⟩
  intro E p hp R r hR hr
  obtain ⟨J, _, hJ, hsep, hcov, hov⟩ := hnet E p hp R r hR hr
  obtain ⟨hb, ht⟩ := hcut r hr
  have hpart := (enlarge_bump_bound (hb J) hr hAB).partition_of_net
    (group_homogeneous n) gauge_groupDiff_comm hr hB.le hcov hov
  refine ⟨J, _, _, hJ, hsep, ?_, hpart, ?_⟩
  · intro x
    refine (Finset.card_le_card ?_).trans (hov x)
    intro U hU
    obtain ⟨hU, hx⟩ := Finset.mem_filter.mp hU
    exact Finset.mem_filter.mpr ⟨hU, by rw [gauge_groupDiff_comm]; exact hx⟩
  · intro U hU
    exact (theta_test hr hA (hb J) (fun j _ => ht j) hov hU).mono hr le_rfl
      (by positivity) (le_max_right _ _)

end Parabolic.Odd.Heis
