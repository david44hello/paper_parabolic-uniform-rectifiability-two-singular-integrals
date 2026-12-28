-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddDifference
public import Parabolic.OddTest
public import Parabolic.OddAlgebra

@[expose] public section
open Set
noncomputable section
namespace Parabolic.Odd

variable {d : ℕ} {s r t R B : ℝ} {g H : Point d → ℝ}

/-- Transport the fine-scale displacement while evaluating the profile
at the intermediate scale. -/
def transport (s r t : ℝ) (g H : Point d → ℝ) (p q : Point d) : ℝ :=
  dilated s r H (par p q) * (g p - g (p - scale (t / r) (par p q)))

private def profile (t : ℝ) (g H : Point d → ℝ) (p z : Point d) : ℝ :=
  H z * (g p - g (p - scale t z))

private theorem transport_eq (s r t : ℝ) (g H : Point d → ℝ) (p q : Point d) :
    transport s r t g H p q =
      r ^ (-s) * profile t g H p (scale r⁻¹ (par p q)) := by
  have he (z : Point d) : scale t (scale r⁻¹ z) = scale (t / r) z := by
    simp only [scale, div_eq_mul_inv, mul_smul, mul_pow, mul_assoc]
  rw [transport, dilated, profile, he, mul_assoc]

private theorem shift_size (hg : Test R B g) (hB : 0 < B) (hR : 0 < R)
    (ht : 0 < t) (p z : Point d) (hz : gauge z ≤ 4) :
    |g p - g (p - scale t z)| ≤ 4 * B * (t / R) := by
  have h := hg.lip_shift p (scale t z)
  rw [gauge_scale ht] at h
  refine h.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hz ht.le) (by positivity : 0 ≤ B / R)).trans_eq ?_)
  ring

private theorem profile_size (hg : Test R B g) (hH : SmoothBlock B H)
    (hs : ∀ z, 4 ≤ gauge z → H z = 0) (hB : 0 < B) (hR : 0 < R)
    (ht : 0 < t) (p z : Point d) :
    |profile t g H p z| ≤ 4 * B ^ 2 * (t / R) := by
  rcases le_total (gauge z) 4 with hz | hz
  · rw [profile, abs_mul]
    refine (mul_le_mul (hH.bound z) (shift_size hg hB hR ht p z hz)
      (abs_nonneg _) hB.le).trans_eq ?_
    ring
  rw [profile, hs z hz, zero_mul, abs_zero]
  positivity

/-- Keep the displacement fixed while changing the base point. -/
private theorem profile_base (hg : Test R B g) (hH : SmoothBlock B H)
    (hs : ∀ z, 4 ≤ gauge z → H z = 0) (hB : 0 < B) (hR : 0 < R)
    (ht : 0 < t) (p p' z : Point d) :
    |profile t g H p z - profile t g H p' z| ≤
      4 * B ^ 2 * (t / R) * (gauge (par p p') / R) := by
  have hd := gauge_nonneg (par p p')
  rcases le_total (gauge z) 4 with hz | hz
  · have h := hg.mixed p p' (scale t z)
    rw [gauge_scale ht] at h
    rw [profile, profile, ← mul_sub, abs_mul]
    refine (mul_le_mul (hH.bound z)
      (h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz ht.le)
        (by positivity))) (abs_nonneg _) hB.le).trans_eq ?_
    ring
  rw [profile, profile, hs z hz, zero_mul, zero_mul, sub_zero, abs_zero]
  positivity

/-- For the product estimate only the second displacement needs to be short. -/
private theorem profile_move_right (hg : Test R B g) (hH : SmoothBlock B H)
    (hB : 0 < B) (hR : 0 < R) (ht : 0 < t) (p z z' : Point d) (hz' : gauge z' ≤ 4) :
    |profile t g H p z - profile t g H p z'| ≤
      9 * B ^ 2 * (t / R) * gauge (par z z') := by
  have hdiff : |(g p - g (p - scale t z)) - (g p - g (p - scale t z'))| ≤
      B / R * (t * gauge (par z z')) := by
    have he : par (p - scale t z') (p - scale t z) = par (scale t z) (scale t z') := by
      unfold par
      abel
    rw [sub_sub_sub_cancel_left]
    have h := hg.lip (p - scale t z') (p - scale t z)
    rw [he, par_homogeneous.dilate, gauge_scale ht] at h
    exact h
  refine (NetPartition.mul_diff (hH.bound z) (shift_size hg hB hR ht p z' hz')
    (hH.par_lip z z') hdiff).trans_eq ?_
  ring

private theorem profile_move (hg : Test R B g) (hH : SmoothBlock B H)
    (hs : ∀ z, 4 ≤ gauge z → H z = 0) (hB : 0 < B) (hR : 0 < R)
    (ht : 0 < t) (p z z' : Point d) :
    |profile t g H p z - profile t g H p z'| ≤
      9 * B ^ 2 * (t / R) * gauge (par z z') := by
  rcases le_total (gauge z') 4 with hz' | hz'
  · exact profile_move_right hg hH hB hR ht p z z' hz'
  rcases le_total (gauge z) 4 with hz | hz
  · rw [abs_sub_comm, gauge_par_comm z z']
    exact profile_move_right hg hH hB hR ht p z' z hz
  rw [profile, profile, hs z hz, hs z' hz', zero_mul, zero_mul, sub_zero, abs_zero]
  have hd := gauge_nonneg (par z z')
  positivity

/-- The base point and unscaled displacement may each move by at most D. -/
theorem transport_change (hg : Test R B g) (hH : SmoothBlock B H)
    (hs : ∀ z, 4 ≤ gauge z → H z = 0) (hB : 0 < B) (s : ℝ)
    (ht : 0 < t) (hr : 0 < r) (hrR : r ≤ R) (p q p' q' : Point d) {D : ℝ}
    (hp : gauge (par p p') ≤ D) (hz : gauge (par (par p q) (par p' q')) ≤ D) :
    |transport s r t g H p q - transport s r t g H p' q'| ≤
      13 * B ^ 2 * (t / R) * r ^ (-s - 1) * D := by
  have hR := hr.trans_le hrR
  have hD := (gauge_nonneg _).trans hp
  let z := scale r⁻¹ (par p q)
  let z' := scale r⁻¹ (par p' q')
  have hb : gauge (par p p') / R ≤ D / r :=
    div_le_div₀ hD hp hr hrR
  have hd : gauge (par z z') ≤ D / r := by
    unfold z z'
    rw [par_homogeneous.dilate, gauge_scale (inv_pos.mpr hr), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hz (by positivity)
  have h₁ := (profile_base hg hH hs hB hR ht p p' z).trans
    (mul_le_mul_of_nonneg_left hb (by positivity))
  have h₂ := (profile_move hg hH hs hB hR ht p' z z').trans
    (mul_le_mul_of_nonneg_left hd (by positivity))
  have htotal := (abs_sub_le (profile t g H p z) (profile t g H p' z)
    (profile t g H p' z')).trans (add_le_add h₁ h₂)
  rw [transport_eq, transport_eq, ← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _)]
  refine (mul_le_mul_of_nonneg_left htotal (Real.rpow_nonneg hr.le _)).trans_eq ?_
  rw [Real.rpow_sub_one hr.ne']
  ring

/-- One constant controls size and both separate Lipschitz estimates,
uniformly over the three scales and the profile. -/
theorem transport_bounds (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ {d : ℕ} {g H : Point d → ℝ} {R : ℝ},
      Test R B g → SmoothBlock B H → (∀ z, 4 ≤ gauge z → H z = 0) →
      ∀ (s : ℝ) {r t : ℝ}, 0 < t → t ≤ r → r ≤ R →
      let F := transport s r t g H
      (∀ p q, |F p q| ≤ C * (t / R) * r ^ (-s)) ∧
      (∀ p p' q, |F p q - F p' q| ≤ C * (t / R) * r ^ (-s - 1) * gauge (par p p')) ∧
      ∀ p q q', |F p q - F p q'| ≤ C * (t / R) * r ^ (-s - 1) * gauge (par q q') := by
  refine ⟨13 * B ^ 2, by positivity, ?_⟩
  intro d g H R hg hH hs s r t ht htr hrR F
  have hr := ht.trans_le htr
  have hR := hr.trans_le hrR
  refine ⟨?_, ?_, ?_⟩
  · intro p q
    unfold F
    rw [transport_eq, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _)]
    have hcoef : 4 * B ^ 2 ≤ 13 * B ^ 2 := by nlinarith [sq_nonneg B]
    refine (mul_le_mul_of_nonneg_left (profile_size hg hH hs hB hR ht p _)
      (Real.rpow_nonneg hr.le _)).trans ?_
    rw [mul_comm (r ^ (-s))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef (by positivity))
      (by positivity)
  · intro p p' q
    refine transport_change hg hH hs hB s ht hr hrR p q p' q le_rfl ?_
    rw [par_homogeneous.translate]
  · intro p q q'
    refine transport_change hg hH hs hB s ht hr hrR p q p q' ?_ ?_
    · simpa [par] using gauge_nonneg (par q q')
    · have he : par (par p q) (par p q') = par q' q := by unfold par; abel
      rw [he, gauge_par_comm q' q]

variable {U p q : Point d}

/-- The profile alone forces the displacement to be short. -/
theorem transport_near (hs : ∀ z, 4 ≤ gauge z → H z = 0) (hr : 0 < r)
    (hne : transport s r t g H p q ≠ 0) : gauge (par p q) < 4 * r := by
  by_contra! hfar
  have h : 4 ≤ gauge (scale r⁻¹ (par p q)) := by
    rw [gauge_scale (inv_pos.mpr hr), le_inv_mul_iff₀ hr]
    linarith
  apply hne
  rw [transport, dilated, hs _ h, mul_zero, zero_mul]

/-- A nonzero test value at either endpoint of the transported increment
puts p within 6R of U and hence puts both points within 10R. -/
theorem transport_support (hs : ∀ z, 4 ≤ gauge z → H z = 0)
    (hg : Function.support g ⊆ closedBall par U (2 * R))
    (ht : 0 < t) (htr : t ≤ r) (hrR : r ≤ R)
    (hne : transport s r t g H p q ≠ 0) :
    gauge (par p q) ≤ 4 * r ∧ gauge (par U p) ≤ 10 * R ∧ gauge (par U q) ≤ 10 * R := by
  have hr := ht.trans_le htr
  have hnear := transport_near hs hr hne
  let z := scale (t / r) (par p q)
  have hz : gauge z ≤ 4 * t := by
    unfold z
    rw [gauge_scale (div_pos ht hr)]
    refine (mul_le_mul_of_nonneg_left hnear.le (by positivity : 0 ≤ t / r)).trans_eq ?_
    field_simp
  have hp : gauge (par U p) ≤ 6 * R := by
    by_cases h : g p = 0
    · have hg' : g (p - z) ≠ 0 := by
        intro h'
        apply hne
        change dilated s r H (par p q) * (g p - g (p - z)) = 0
        rw [h, h', sub_zero, mul_zero]
      have h₁ : gauge (par U (p - z)) ≤ 2 * R := hg hg'
      have h₂ := par_triangle U (p - z) p
      rw [gauge_par_comm (p - z) p, show par p (p - z) = z from sub_sub_cancel _ _] at h₂
      linarith
    · have h₁ : gauge (par U p) ≤ 2 * R := hg h
      linarith
  exact ⟨hnear.le, by linarith, (par_triangle U p q).trans (by linarith)⟩

/-- The three closed bounds persist on the topological support of the
two-variable kernel, including its boundary. -/
theorem transport_tsupport (hs : ∀ z, 4 ≤ gauge z → H z = 0)
    (hg : Function.support g ⊆ closedBall par U (2 * R))
    (ht : 0 < t) (htr : t ≤ r) (hrR : r ≤ R) (s : ℝ) :
    tsupport (Function.uncurry (transport s r t g H)) ⊆
      {z : Point d × Point d | gauge (par z.1 z.2) ≤ 4 * r ∧
        gauge (par U z.1) ≤ 10 * R ∧ gauge (par U z.2) ≤ 10 * R} := by
  have hc : Continuous (fun p => gauge (par U p)) :=
    continuous_gauge.comp (continuous_const.sub continuous_id)
  have hd : Continuous (fun z : Point d × Point d => gauge (par z.1 z.2)) :=
    continuous_gauge.comp (continuous_fst.sub continuous_snd)
  apply closure_minimal
  · intro z hz
    exact transport_support hs hg ht htr hrR (s := s) (p := z.1) (q := z.2) hz
  · exact (isClosed_le hd continuous_const).inter
      ((isClosed_le (hc.comp continuous_fst) continuous_const).inter
        (isClosed_le (hc.comp continuous_snd) continuous_const))

end Parabolic.Odd
