-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HOddBase

@[expose] public section
open Set
noncomputable section
namespace Parabolic.Odd.Heis

variable {n : ℕ} {s r t R B : ℝ} {g H : Point (n+n) → ℝ}

private theorem diff_shift_right (p z : Point (n+n)) :
    groupDiff n p (shift p z) = z := by
  have hzero (x : Point (n+n)) : groupDiff n 0 x = -x := by
    rw [groupDiff_comm_neg, groupDiff_zero_right]
  have h := (group_homogeneous n).translate 0 (-z) (-p)
  rw [hzero, hzero, neg_neg, neg_neg] at h
  exact h

private theorem Test.transport_shift (hg : Test R B g) (p z : Point (n+n)) :
    |g p - g (shift p z)| ≤ B / R * gauge z := by
  simpa only [diff_shift_right] using hg.lip p (shift p z)

private def profile (t : ℝ) (g H : Point (n+n) → ℝ) (p z : Point (n+n)) : ℝ :=
  H z * (g p - g (shift p (scale t z)))

private theorem transport_eq (s r t : ℝ) (g H : Point (n+n) → ℝ) (p q : Point (n+n)) :
    transport s r t g H p q =
      r ^ (-s) * profile t g H p (scale r⁻¹ (groupDiff n p q)) := by
  have he (z : Point (n+n)) : scale t (scale r⁻¹ z) = scale (t / r) z := by
    simp only [scale, div_eq_mul_inv, mul_smul, mul_pow, mul_assoc]
  rw [transport, dilated, profile, he, mul_assoc]

private theorem shift_size (hg : Test R B g) (hB : 0 < B) (hR : 0 < R)
    (ht : 0 < t) (p z : Point (n+n)) (hz : gauge z ≤ 4) :
    |g p - g (shift p (scale t z))| ≤ 4 * B * (t / R) := by
  have h := hg.transport_shift p (scale t z)
  rw [gauge_scale ht] at h
  refine h.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hz ht.le) (by positivity : 0 ≤ B / R)).trans_eq ?_)
  ring

private theorem profile_size (hg : Test R B g) (hH : SmoothBlock B H)
    (hs : ∀ z, 4 ≤ gauge z → H z = 0) (hB : 0 < B) (hR : 0 < R)
    (ht : 0 < t) (p z : Point (n+n)) :
    |profile t g H p z| ≤ 4 * B ^ 2 * (t / R) := by
  rcases le_total (gauge z) 4 with hz | hz
  · rw [profile, abs_mul]
    refine (mul_le_mul (hH.bound z) (shift_size hg hB hR ht p z hz)
      (abs_nonneg _) hB.le).trans_eq ?_
    ring
  rw [profile, hs z hz, zero_mul, abs_zero]
  positivity

private theorem short_scale (ht : 0 < t) (htR : t ≤ R) {z : Point (n+n)}
    (hz : gauge z ≤ 4) : gauge (scale t z) ≤ 4 * R := by
  rw [gauge_scale ht, mul_comm (4 : ℝ)]
  exact mul_le_mul htR hz (gauge_nonneg _) (ht.trans_le htR).le

/-- The mixed test bound controls a change of the base point at fixed displacement. -/
private theorem profile_base (hg : Test R B g) (hH : SmoothBlock B H)
    (hs : ∀ z, 4 ≤ gauge z → H z = 0) (hB : 0 < B)
    (ht : 0 < t) (htR : t ≤ R) (p p' z : Point (n+n)) :
    |profile t g H p z - profile t g H p' z| ≤
      4 * B ^ 2 * (t / R) * (gauge (groupDiff n p p') / R) := by
  have hR := ht.trans_le htR
  have hd := gauge_nonneg (groupDiff n p p')
  rcases le_total (gauge z) 4 with hz | hz
  · have h := hg.mixed p p' (scale t z) (short_scale ht htR hz)
    rw [gauge_scale ht] at h
    rw [profile, profile, ← mul_sub, abs_mul]
    refine (mul_le_mul (hH.bound z)
      (h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz ht.le)
        (by positivity))) (abs_nonneg _) hB.le).trans_eq ?_
    ring
  rw [profile, profile, hs z hz, zero_mul, zero_mul, sub_zero, abs_zero]
  positivity

/-! Local coordinates for the two orientations of the displacement. -/

private theorem norm_rotate (v : Space (n+n)) : ‖rotate v‖ = ‖v‖ := by
  have h : rotate (rotate v) = -v := by
    ext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;>
      simp only [rotate_left, rotate_right, PiLp.neg_apply]
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp
  rw [← real_inner_self_eq_norm_sq, rotate_skew, h, inner_neg_left, neg_neg,
    real_inner_self_eq_norm_sq]

/-- The shear costs at most twice the spatial difference when the second
displacement is in the profile ball. No bound on the first one is needed. -/
private theorem coord_right {z w : Point (n+n)} {D : ℝ} (hw : gauge w ≤ 4)
    (hd : gauge (groupDiff n z w) ≤ D) (hD : D ≤ 1) : ‖z - w‖ ≤ 3 * D := by
  have hd₀ := (gauge_nonneg _).trans hd
  have hx : ‖z.1 - w.1‖ ≤ D := (spatial_le_gauge (groupDiff n z w)).trans hd
  have hcross : |inner ℝ (rotate w.1) z.1| ≤ 4 * D := by
    have h := abs_real_inner_le_norm (rotate w.1) (z.1 - w.1)
    rw [inner_sub_right, rotate_orthogonal, sub_zero, norm_rotate] at h
    exact h.trans (mul_le_mul ((spatial_le_gauge w).trans hw) hx (norm_nonneg _) (by norm_num))
  have ht : 4 * |z.2 - w.2 - inner ℝ (rotate w.1) z.1 / 2| ≤ D :=
    (four_mul_abs_snd_le_gauge_sq (groupDiff n z w)).trans
      ((pow_le_pow_left₀ (gauge_nonneg _) hd 2).trans
        (by rw [sq]; exact mul_le_of_le_one_right hd₀ hD))
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  refine max_le (by linarith only [hd₀, hx]) ?_
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp hcross
  have ht' := abs_le.mp (show |z.2 - w.2 - inner ℝ (rotate w.1) z.1 / 2| ≤ D / 4 by
    linarith only [ht])
  exact abs_le.mpr (by constructor <;> linarith only [hc₁, hc₂, hd₀, ht'.1, ht'.2])

private theorem coord_either {z w : Point (n+n)} {D : ℝ} (hw : gauge w ≤ 4)
    (hd : gauge (groupDiff n z w) ≤ D ∨ gauge (groupDiff n (-z) (-w)) ≤ D)
    (hD : D ≤ 1) : ‖z - w‖ ≤ 3 * D := by
  rcases hd with hd | hd
  · exact coord_right hw hd hD
  · have h := coord_right (show gauge (-w) ≤ 4 by rwa [gauge_neg]) hd hD
    rwa [neg_sub_neg, norm_sub_rev] at h

private theorem smooth_lip (hH : SmoothBlock B H) (z w : Point (n+n)) :
    |H z - H w| ≤ B * ‖z - w‖ := by
  have hv : Convex ℝ (univ : Set (Point (n+n))) := convex_univ
  rw [← Real.norm_eq_abs]
  exact hv.norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => hH.smooth.differentiable (by simp) y)
    (fun y _ => hH.first y) (mem_univ w) (mem_univ z)

/-- The spatial and time coordinates of the moving increment gain t and t²
respectively. The second gain is absorbed using t ≤ R. -/
private theorem shift_move (hg : Test R B g) (hB : 0 < B) (ht : 0 < t) (htR : t ≤ R)
    (p z w : Point (n+n)) (hz : gauge z ≤ 4) (hw : gauge w ≤ 4) {D : ℝ}
    (hd : ‖z - w‖ ≤ 3 * D) :
    |g (shift p (scale t z)) - g (shift p (scale t w))| ≤ 6 * B * (t / R) * D := by
  have hR := ht.trans_le htR
  have hD : 0 ≤ D := by linarith only [norm_nonneg (z - w), hd]
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs, max_le_iff] at hd
  have hx : ‖(scale t z).1 - (scale t w).1‖ ≤ t * (3 * D) := by
    change ‖t • z.1 - t • w.1‖ ≤ _
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg ht.le]
    exact mul_le_mul_of_nonneg_left hd.1 ht.le
  have hy : |(scale t z).2 - (scale t w).2| ≤ t ^ 2 * (3 * D) := by
    change |t ^ 2 * z.2 - t ^ 2 * w.2| ≤ _
    rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left hd.2 (sq_nonneg _)
  refine (hg.move p _ _ (short_scale ht htR hz) (short_scale ht htR hw)).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ B / R))
    (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ B / R ^ 2))).trans ?_
  calc
    _ = 3 * B * (t / R) * D * (1 + t / R) := by ring
    _ ≤ 3 * B * (t / R) * D * 2 := mul_le_mul_of_nonneg_left
      (by linarith only [div_le_one_of_le₀ htR hR.le]) (by positivity)
    _ = _ := by ring

private theorem profile_move_right (hg : Test R B g) (hH : SmoothBlock B H)
    (hs : ∀ z, 4 ≤ gauge z → H z = 0) (hB : 0 < B)
    (ht : 0 < t) (htR : t ≤ R) (p z w : Point (n+n)) (hw : gauge w ≤ 4)
    {D : ℝ} (hd : ‖z - w‖ ≤ 3 * D) :
    |profile t g H p z - profile t g H p w| ≤ 18 * B ^ 2 * (t / R) * D := by
  have hR := ht.trans_le htR
  have hHdiff := (smooth_lip hH z w).trans (mul_le_mul_of_nonneg_left hd hB.le)
  have hsize := shift_size hg hB hR ht p w hw
  rcases le_total (gauge z) 4 with hz | hz
  · have hinc : |(g p - g (shift p (scale t z))) - (g p - g (shift p (scale t w)))| ≤
        6 * B * (t / R) * D := by
      rw [sub_sub_sub_cancel_left, abs_sub_comm]
      exact shift_move hg hB ht htR p z w hz hw hd
    refine (NetPartition.mul_diff (hH.bound z) hsize hHdiff hinc).trans_eq ?_
    ring
  · have hD : 0 ≤ D := by linarith only [norm_nonneg (z - w), hd]
    rw [hs z hz, zero_sub, abs_neg] at hHdiff
    rw [profile, profile, hs z hz, zero_mul, zero_sub, abs_neg, abs_mul]
    refine (mul_le_mul hHdiff hsize (abs_nonneg _) (by positivity)).trans ?_
    calc
      _ = 12 * (B ^ 2 * (t / R) * D) := by ring
      _ ≤ 18 * (B ^ 2 * (t / R) * D) :=
        mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      _ = _ := by ring

/-- With both profiles outside the ball there is no contribution. With
just one inside, only the first derivative of the profile is needed. -/
private theorem profile_move (hg : Test R B g) (hH : SmoothBlock B H)
    (hs : ∀ z, 4 ≤ gauge z → H z = 0) (hB : 0 < B)
    (ht : 0 < t) (htR : t ≤ R) (p z w : Point (n+n)) {D : ℝ}
    (hd : gauge (groupDiff n z w) ≤ D ∨ gauge (groupDiff n (-z) (-w)) ≤ D) :
    |profile t g H p z - profile t g H p w| ≤ 18 * B ^ 2 * (t / R) * D := by
  have hR := ht.trans_le htR
  have hD : 0 ≤ D := hd.elim (fun h => (gauge_nonneg _).trans h)
    (fun h => (gauge_nonneg _).trans h)
  rcases le_total D 1 with hsmall | hlarge
  · rcases le_total (gauge w) 4 with hw | hw
    · exact profile_move_right hg hH hs hB ht htR p z w hw (coord_either hw hd hsmall)
    rcases le_total (gauge z) 4 with hz | hz
    · rw [abs_sub_comm]
      refine profile_move_right hg hH hs hB ht htR p w z hz (coord_either hz ?_ hsmall)
      rwa [gauge_groupDiff_comm w z, gauge_groupDiff_comm (-w) (-z)]
    rw [profile, profile, hs z hz, hs w hw, zero_mul, zero_mul, sub_zero, abs_zero]
    positivity
  · refine (abs_sub _ _).trans ((add_le_add (profile_size hg hH hs hB hR ht p z)
      (profile_size hg hH hs hB hR ht p w)).trans ?_)
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hlarge)
    have hb : 4 * B ^ 2 + 4 * B ^ 2 ≤ 18 * B ^ 2 := by linarith [sq_nonneg B]
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right hb (by positivity)

/-- The displacement can be controlled either directly or after inversion.
The first case applies with q fixed, the second with p fixed. -/
theorem transport_change (hg : Test R B g) (hH : SmoothBlock B H)
    (hs : ∀ z, 4 ≤ gauge z → H z = 0) (hB : 0 < B) (s : ℝ)
    (ht : 0 < t) (htr : t ≤ r) (hrR : r ≤ R) (p q p' q' : Point (n+n)) {D : ℝ}
    (hp : gauge (groupDiff n p p') ≤ D)
    (hz : gauge (groupDiff n (groupDiff n p q) (groupDiff n p' q')) ≤ D ∨
      gauge (groupDiff n (-(groupDiff n p q)) (-(groupDiff n p' q'))) ≤ D) :
    |transport s r t g H p q - transport s r t g H p' q'| ≤
      22 * B ^ 2 * (t / R) * r ^ (-s - 1) * D := by
  have hr := ht.trans_le htr
  have htR := htr.trans hrR
  have hR := hr.trans_le hrR
  have hD := (gauge_nonneg _).trans hp
  let z := scale r⁻¹ (groupDiff n p q)
  let w := scale r⁻¹ (groupDiff n p' q')
  have hb : gauge (groupDiff n p p') / R ≤ D / r := div_le_div₀ hD hp hr hrR
  have hd : gauge (groupDiff n z w) ≤ D / r ∨
      gauge (groupDiff n (-z) (-w)) ≤ D / r := by
    have hn (x : Point (n+n)) : -scale r⁻¹ x = scale r⁻¹ (-x) := by simp [scale]
    unfold z w
    rcases hz with hz | hz
    · left
      rw [(group_homogeneous n).dilate, gauge_scale (inv_pos.mpr hr), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hz (by positivity)
    · right
      rw [hn, hn, (group_homogeneous n).dilate, gauge_scale (inv_pos.mpr hr), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hz (by positivity)
  have h₁ := (profile_base hg hH hs hB ht htR p p' z).trans
    (mul_le_mul_of_nonneg_left hb (by positivity))
  have h₂ := profile_move hg hH hs hB ht htR p' z w hd
  have htotal := (abs_sub_le (profile t g H p z) (profile t g H p' z)
    (profile t g H p' w)).trans (add_le_add h₁ h₂)
  rw [transport_eq, transport_eq, ← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _)]
  refine (mul_le_mul_of_nonneg_left htotal (Real.rpow_nonneg hr.le _)).trans_eq ?_
  rw [Real.rpow_sub_one hr.ne']
  ring

/-- One constant works in every group dimension, for the size and both
separate Lipschitz estimates at all three scales. -/
theorem transport_bounds (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {g H : Point (n+n) → ℝ} {R : ℝ},
      Test R B g → SmoothBlock B H → (∀ z, 4 ≤ gauge z → H z = 0) →
      ∀ (s : ℝ) {r t : ℝ}, 0 < t → t ≤ r → r ≤ R →
      let F := transport s r t g H
      (∀ p q, |F p q| ≤ C * (t / R) * r ^ (-s)) ∧
      (∀ p p' q, |F p q - F p' q| ≤ C * (t / R) * r ^ (-s - 1) *
        gauge (groupDiff n p p')) ∧
      ∀ p q q', |F p q - F p q'| ≤ C * (t / R) * r ^ (-s - 1) *
        gauge (groupDiff n q q') := by
  refine ⟨22 * B ^ 2, by positivity, ?_⟩
  intro n g H R hg hH hs s r t ht htr hrR F
  have hr := ht.trans_le htr
  have hR := hr.trans_le hrR
  refine ⟨?_, ?_, ?_⟩
  · intro p q
    unfold F
    rw [transport_eq, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _)]
    have hcoef : 4 * B ^ 2 ≤ 22 * B ^ 2 := by linarith [sq_nonneg B]
    refine (mul_le_mul_of_nonneg_left (profile_size hg hH hs hB hR ht p _)
      (Real.rpow_nonneg hr.le _)).trans ?_
    rw [mul_comm (r ^ (-s))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by positivity))
      (by positivity)
  · intro p p' q
    refine transport_change hg hH hs hB s ht htr hrR p q p' q le_rfl (.inl ?_)
    rw [(group_homogeneous n).translate]
  · intro p q q'
    refine transport_change hg hH hs hB s ht htr hrR p q p q' ?_ (.inr ?_)
    · rw [(group_homogeneous n).diag, gauge_zero]
      exact gauge_nonneg _
    · rw [← groupDiff_comm_neg q p, ← groupDiff_comm_neg q' p, (group_homogeneous n).translate]

variable {U p q : Point (n+n)}

theorem transport_near (hs : ∀ z, 4 ≤ gauge z → H z = 0) (hr : 0 < r)
    (hne : transport s r t g H p q ≠ 0) : gauge (groupDiff n p q) < 4 * r := by
  by_contra! hfar
  have h : 4 ≤ gauge (scale r⁻¹ (groupDiff n p q)) := by
    rw [gauge_scale (inv_pos.mpr hr), le_inv_mul_iff₀ hr]
    linarith
  apply hne
  rw [transport, dilated, hs _ h, mul_zero, zero_mul]

/-- Either the base point or its right shift lies in the test support.
The shift has length at most 4t, and the two points are at most 4r apart. -/
theorem transport_support (hs : ∀ z, 4 ≤ gauge z → H z = 0)
    (hg : Function.support g ⊆ closedBall (groupDiff n) U (2 * R))
    (ht : 0 < t) (htr : t ≤ r) (hrR : r ≤ R)
    (hne : transport s r t g H p q ≠ 0) :
    gauge (groupDiff n p q) ≤ 4 * r ∧ gauge (groupDiff n U p) ≤ 10 * R ∧
      gauge (groupDiff n U q) ≤ 10 * R := by
  have hr := ht.trans_le htr
  have hnear := transport_near hs hr hne
  let z := scale (t / r) (groupDiff n p q)
  have hz : gauge z ≤ 4 * t := by
    unfold z
    rw [gauge_scale (div_pos ht hr)]
    refine (mul_le_mul_of_nonneg_left hnear.le (by positivity : 0 ≤ t / r)).trans_eq ?_
    field_simp
  have hp : gauge (groupDiff n U p) ≤ 6 * R := by
    by_cases h : g p = 0
    · have hg' : g (shift p z) ≠ 0 := by
        intro h'
        apply hne
        change dilated s r H (groupDiff n p q) * (g p - g (shift p z)) = 0
        rw [h, h', sub_zero, mul_zero]
      have h₁ : gauge (groupDiff n U (shift p z)) ≤ 2 * R := hg hg'
      have h₂ := group_triangle n U (shift p z) p
      rw [gauge_groupDiff_comm (shift p z) p, diff_shift_right] at h₂
      linarith
    · have h₁ : gauge (groupDiff n U p) ≤ 2 * R := hg h
      linarith
  exact ⟨hnear.le, by linarith, (group_triangle n U p q).trans (by linarith)⟩

theorem transport_tsupport (hs : ∀ z, 4 ≤ gauge z → H z = 0)
    (hg : Function.support g ⊆ closedBall (groupDiff n) U (2 * R))
    (ht : 0 < t) (htr : t ≤ r) (hrR : r ≤ R) (s : ℝ) :
    tsupport (Function.uncurry (transport s r t g H)) ⊆
      {z : Point (n+n) × Point (n+n) | gauge (groupDiff n z.1 z.2) ≤ 4 * r ∧
        gauge (groupDiff n U z.1) ≤ 10 * R ∧ gauge (groupDiff n U z.2) ≤ 10 * R} := by
  have hc : Continuous (fun p => gauge (groupDiff n U p)) :=
    continuous_gauge.comp ((continuous_uncurry_groupDiff n).comp
      (continuous_const.prodMk continuous_id))
  have hd : Continuous (fun z : Point (n+n) × Point (n+n) => gauge (groupDiff n z.1 z.2)) :=
    continuous_gauge.comp (continuous_uncurry_groupDiff n)
  apply closure_minimal
  · intro z hz
    exact transport_support hs hg ht htr hrR (s := s) (p := z.1) (q := z.2) hz
  · exact (isClosed_le hd continuous_const).inter
      ((isClosed_le (hc.comp continuous_fst) continuous_const).inter
        (isClosed_le (hc.comp continuous_snd) continuous_const))

end Parabolic.Odd.Heis
