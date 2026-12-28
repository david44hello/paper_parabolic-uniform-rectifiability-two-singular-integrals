-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddHeat
public import Parabolic.CaoComponents
public import Parabolic.ScalarDerivative
public import Parabolic.Symmetrize

@[expose] public section
open Filter
open scoped ContDiff Topology
noncomputable section
namespace Parabolic

variable {d : ℕ}

namespace MomentOther

/-- The signed time component is even under simultaneous inversion. -/
def B (s : ℝ) (i : Fin d) (z : Point d) : ℝ :=
  2 * forwardHeat s z i - evenHeat s z i

theorem B_neg (s : ℝ) (i : Fin d) (z : Point d) : B s i (-z) = B s i z := by
  simp only [B, evenHeat_eq_forwardHeat_sub, PiLp.sub_apply, neg_neg]
  ring

theorem B_scale (s : ℝ) (i : Fin d) {a : ℝ} (ha : 0 < a) (z : Point d) :
    B s i (scale a z) = a ^ (-s) * B s i z := by
  rw [B, forwardHeat_scale s ha, evenHeat_scale s ha, B]
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

theorem smooth_B (s : ℝ) (i : Fin d) {z : Point d} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (B s i) z := by
  have hp := (EuclideanSpace.proj i : StrongDual ℝ (Space d)).contDiff (n := ∞)
  exact (contDiffAt_const.mul (hp.contDiffAt.comp z (contDiffAt_forwardHeat s hz))).sub
    (hp.contDiffAt.comp z (contDiffAt_evenHeat s hz))

private theorem B_pos (s : ℝ) (i : Fin d) (x : Space d) {t : ℝ} (ht : 0 < t) :
    B s i (x, t) = evenHeat s (x, t) i := by
  simp only [B, forwardHeat, ite_eq_left ht]
  ring

private theorem time_sq_pos (s : ℝ) (i : Fin d) (x : Space d) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u => u ^ 2 * B s i (x, u))
      ((3 - s) / 2 * t * B s i (x, t) + ‖x‖ ^ 2 / 4 * evenHeat s (x, t) i) t := by
  have hp : HasDerivAt (fun u : ℝ => u ^ (-(s + 1) / 2))
      (-(s + 1) / 2 * t ^ (-(s + 1) / 2 - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have he := ((hasDerivAt_const t (-(‖x‖ ^ 2))).fun_div
    ((hasDerivAt_id' t).const_mul 4) (by change 4 * t ≠ 0; positivity)).exp
  have hd := (hasDerivAt_pow 2 t).fun_mul ((hp.fun_mul he).mul_const (x i))
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds ht] with u hu
    simp only [B_pos s i x hu, evenHeat, heat, ite_eq_right hu.ne', abs_of_pos hu,
      PiLp.smul_apply, smul_eq_mul]
  · simp only [B_pos s i x ht, evenHeat, heat, ite_eq_right ht.ne', abs_of_pos ht,
      PiLp.smul_apply, smul_eq_mul, Real.rpow_sub ht _ 1, Real.rpow_one]
    norm_num
    field_simp
    ring

/-- The squared time factor kills the derivative at time zero. -/
theorem time_sq_hasDerivAt (s : ℝ) (i : Fin d) (x : Space d) (t : ℝ)
    (hz : (x, t) ≠ (0 : Point d)) :
    HasDerivAt (fun u => u ^ 2 * B s i (x, u))
      ((3 - s) / 2 * t * B s i (x, t) + ‖x‖ ^ 2 / 4 * evenHeat s (x, t) i) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hd := (time_sq_pos s i (-x) (neg_pos.mpr ht)).comp t (hasDerivAt_id' t).neg
    have hb (u : ℝ) : B s i (-x, -u) = B s i (x, u) := B_neg s i (x, u)
    have he : evenHeat s (-x, -t) = -evenHeat s (x, t) := evenHeat_neg s (x, t)
    refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
    · exact Eventually.of_forall fun u => by simp only [Function.comp_apply, neg_sq, hb]
    · rw [hb, he, PiLp.neg_apply, norm_neg]
      ring
  · have hc : ContDiffAt ℝ ∞ (fun u => B s i (x, u)) 0 :=
      (smooth_B s i hz).comp 0 (contDiffAt_const.prodMk contDiffAt_id)
    have hd := (hc.differentiableAt (by simp)).hasDerivAt
    refine ((hasDerivAt_pow 2 (0 : ℝ)).fun_mul hd).congr_deriv ?_
    simp [evenHeat, heat]
  · exact time_sq_pos s i x ht

/-- Gauge term whose derivative supplies both Cao components. -/
def J (s : ℝ) (i : Fin d) (z : Point d) : ℝ :=
  z.2 / gauge z ^ (s - 1) * z.1 i

private theorem gauge_pos {z : Point d} (hz : z ≠ 0) : 0 < gauge z := by
  by_cases hx : z.1 = 0
  · have ht : z.2 ≠ 0 := fun ht => hz (Prod.ext hx ht)
    unfold gauge
    positivity
  · exact (norm_pos_iff.mpr hx).trans_le (spatial_le_gauge z)

theorem smooth_J (s : ℝ) (i : Fin d) {z : Point d} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (J s i) z := by
  have hp := gauge_pos hz
  have h : ContDiff ℝ ∞ (fun w : Point d => ‖w.1‖ ^ 4 + 16 * w.2 ^ 2) := by
    simp_rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
    exact ((contDiff_fst.norm_sq ℝ).pow 2).add (contDiff_const.mul (contDiff_snd.pow 2))
  have hq : 0 < ‖z.1‖ ^ 4 + 16 * z.2 ^ 2 := by rw [← gauge_fourth]; positivity
  have hg : ContDiffAt ℝ ∞ gauge z :=
    (h.contDiffAt.sqrt hq.ne').sqrt (Real.sqrt_pos.mpr hq).ne'
  exact (contDiffAt_snd.div (hg.rpow_const_of_ne hp.ne')
    (Real.rpow_pos_of_pos hp (s - 1)).ne').mul
    ((EuclideanSpace.proj i : StrongDual ℝ (Space d)).contDiff.contDiffAt.comp z contDiffAt_fst)

theorem J_neg (s : ℝ) (i : Fin d) (z : Point d) : J s i (-z) = J s i z := by
  simp [J, gauge_neg, neg_div]

theorem J_scale (s : ℝ) (i : Fin d) {a : ℝ} (ha : 0 < a) (z : Point d) :
    J s i (scale a z) = a ^ (4 - s) * J s i z := by
  have he : a ^ (4 - s) = a ^ 2 * a / a ^ (s - 1) := by
    rw [← Real.rpow_two, ← Real.rpow_add_one ha.ne', ← Real.rpow_sub ha]
    congr 1
    ring
  rw [J, J, gauge_scale ha, Real.mul_rpow ha.le (gauge_nonneg z), he]
  simp only [scale, PiLp.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_inv]
  ring

theorem J_hasDerivAt (s : ℝ) (i : Fin d) (x : Space d) (t : ℝ)
    (hz : (x, t) ≠ (0 : Point d)) :
    HasDerivAt (fun u => J s i (x, u))
      (‖x‖ ^ 2 * caoA s (x, t) i + 2 * (3 - s) * t * caoB s (x, t) i) t := by
  have hd := (scalar_hasDerivAt (s - 1) x t hz).mul_const (x i)
  refine (hd.congr_of_eventuallyEq ?_).congr_deriv ?_
  · exact Eventually.of_forall fun u => by
      simp only [J, Real.rpow_neg (gauge_nonneg (x, u)), div_eq_mul_inv]
  have hp := gauge_pos hz
  have he : gauge (x, t) ^ (s + 3) = gauge (x, t) ^ (s - 1) * gauge (x, t) ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hp]
    congr 1
    norm_num
    ring
  simp only [scalar, caoA, caoB, PiLp.smul_apply, smul_eq_mul, Real.rpow_neg hp.le, he]
  have hpow := Real.rpow_pos_of_pos hp (s - 1)
  field_simp
  rw [gauge_fourth]
  ring

/-- The heat and gauge terms cancel the two contributions from the
time derivative of the given primitive F. -/
def primitive (s c : ℝ) (i : Fin d) (F : Point d → ℝ) (z : Point d) : ℝ :=
  (2 * (z.2 ^ 2 * B s i z) - ‖z.1‖ ^ 2 / 2 * F z - c / 2 * J s i z) / (3 - s)

variable {s c : ℝ} {i : Fin d} {F : Point d → ℝ}

theorem smooth_primitive (s c : ℝ) (i : Fin d) {z : Point d}
    (hz : z ≠ 0) (hF : ContDiffAt ℝ ∞ F z) :
    ContDiffAt ℝ ∞ (primitive s c i F) z := by
  have hsq : ContDiffAt ℝ ∞ (fun w : Point d => ‖w.1‖ ^ 2) z := contDiffAt_fst.norm_sq ℝ
  exact (((contDiffAt_const.mul ((contDiffAt_snd.pow 2).mul (smooth_B s i hz))).sub
    ((hsq.div_const 2).mul hF)).sub (contDiffAt_const.mul (smooth_J s i hz))).div_const _

theorem primitive_scale (c : ℝ) (i : Fin d)
    (hF : ∀ a : ℝ, 0 < a → ∀ z, F (scale a z) = a ^ (2 - s) * F z)
    (a : ℝ) (ha : 0 < a) (z : Point d) :
    primitive s c i F (scale a z) = a ^ (4 - s) * primitive s c i F z := by
  have h₂ : a ^ (2 - s) = a ^ 2 * a ^ (-s) := by
    rw [← Real.rpow_two, ← Real.rpow_add ha, sub_eq_add_neg]
  have h₄ : a ^ (4 - s) = (a ^ 2) ^ 2 * a ^ (-s) := by
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_add ha]
    norm_num [sub_eq_add_neg]
  rw [primitive, primitive, B_scale s i ha, J_scale s i ha, hF a ha, h₂, h₄]
  simp only [scale, norm_smul, Real.norm_of_nonneg ha.le]
  ring

theorem primitive_neg (s c : ℝ) (i : Fin d) (hF : ∀ z, F (-z) = F z) (z : Point d) :
    primitive s c i F (-z) = primitive s c i F z := by
  simp [primitive, B_neg, J_neg, hF]

theorem primitive_hasDerivAt (hs : s ≠ 3) (x : Space d) (t : ℝ)
    (hz : (x, t) ≠ (0 : Point d))
    (hF : HasDerivAt (fun u => F (x, u))
      (evenHeat s (x, t) i - c * caoA s (x, t) i) t) :
    HasDerivAt (fun u => primitive s c i F (x, u))
      (t * (B s i (x, t) - c * caoB s (x, t) i)) t := by
  have hd := ((((time_sq_hasDerivAt s i x t hz).const_mul 2).sub
    (hF.const_mul (‖x‖ ^ 2 / 2))).sub
    ((J_hasDerivAt s i x t hz).const_mul (c / 2))).div_const (3 - s)
  refine hd.congr_deriv ?_
  rw [div_eq_iff (sub_ne_zero.mpr hs.symm)]
  ring

end MomentOther

/-- Away from the resonant exponent three, a homogeneous even primitive
for the first Cao component gives one for the signed heat time moment. -/
theorem moment_other {s : ℝ} (hs : s ≠ 3) (i : Fin d) (c : ℝ) (F : Point d → ℝ)
    (hF : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ F z)
    (hscale : ∀ a : ℝ, 0 < a → ∀ z, F (scale a z) = a ^ (2 - s) * F z)
    (heven : ∀ z, F (-z) = F z)
    (hderiv : ∀ x t, (x, t) ≠ (0 : Point d) → HasDerivAt (fun u => F (x, u))
      (evenHeat s (x, t) i - c * caoA s (x, t) i) t) :
    ∃ T : Point d → ℝ, (∀ z, z ≠ 0 → ContDiffAt ℝ ∞ T z) ∧
      (∀ a : ℝ, 0 < a → ∀ z, T (scale a z) = a ^ (4 - s) * T z) ∧
      (∀ z, T (-z) = T z) ∧
      ∀ x t, (x, t) ≠ (0 : Point d) → HasDerivAt (fun u => T (x, u))
        (t * ((2 * forwardHeat s (x, t) i - evenHeat s (x, t) i) - c * caoB s (x, t) i)) t :=
  ⟨MomentOther.primitive s c i F,
    fun z hz => MomentOther.smooth_primitive s c i hz (hF z hz),
    MomentOther.primitive_scale c i hscale, MomentOther.primitive_neg s c i heven,
    fun x t hz => MomentOther.primitive_hasDerivAt hs x t hz (hderiv x t hz)⟩

end Parabolic
