-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeatSmooth
public import Parabolic.ParamSmooth
public import Parabolic.OddHeat
public import Parabolic.CaoComponents

@[expose] public section
open MeasureTheory Filter Set
open scoped ContDiff Topology
noncomputable section
namespace Parabolic

variable {d : ℕ}

/-- The time-odd part of the spatial heat kernel. -/
def oddPart (s : ℝ) (z : Point d) : Space d :=
  (2 : ℝ) • forwardHeat s z - evenHeat s z

namespace MomentThree

/-- At degree three the two terms have matching constant terms at zero. -/
def D (y : ℝ) : ℝ :=
  Real.exp (-y / 4) - 64 / (Real.sqrt (y^2 + 16))^3

theorem D_zero : D 0 = 0 := by
  have h : Real.sqrt 16 = 4 := by
    rw [show (16 : ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num [D, h]

theorem smooth_D : ContDiff ℝ ∞ D := by
  have hs : ContDiff ℝ ∞ (fun y : ℝ => Real.sqrt (y^2 + 16)) :=
    ((contDiff_id.pow 2).add contDiff_const).sqrt (fun y => by
      change y^2 + 16 ≠ 0
      positivity)
  unfold D
  refine ((contDiff_id.neg.div_const (4:ℝ)).exp).sub
    (contDiff_const.div (hs.pow 3) ?_)
  intro y
  change (Real.sqrt (y^2 + 16))^3 ≠ 0
  positivity

/-- The smooth extension of D(y)/y, including its value at the origin. -/
def E (y : ℝ) : ℝ := ∫ w in (0:ℝ)..1, deriv D (w*y)

theorem smooth_E : ContDiff ℝ ∞ E := by
  have hd := (contDiff_infty_iff_deriv.mp smooth_D).2
  have hf : ContDiff ℝ ∞ (fun z : ℝ × ℝ => deriv D (z.2 * z.1)) :=
    hd.comp (contDiff_snd.mul contDiff_fst)
  exact contDiff_iff_contDiffAt.mpr fun y =>
    contDiff_interval_param (F := fun z => deriv D (z.2 * z.1)) (x := y)
      (fun _ _ => hf.contDiffAt)

theorem mul_E (y : ℝ) : y * E y = D y := by
  have h := intervalIntegral.smul_integral_comp_mul_right (a := 0) (b := 1) (deriv D) y
  rw [smul_eq_mul, zero_mul, one_mul] at h
  unfold E
  rw [h, intervalIntegral.integral_deriv_eq_sub, D_zero, sub_zero]
  · exact fun _ _ => (contDiff_infty_iff_deriv.mp smooth_D).1 _
  · exact (contDiff_infty_iff_deriv.mp smooth_D).2.continuous.intervalIntegrable _ _

def prim (f : ℝ → ℝ) (a t : ℝ) : ℝ := ∫ u in a..t, f u

theorem prim_deriv {f : ℝ → ℝ} (hf : Continuous f) (a t : ℝ) :
    HasDerivAt (prim f a) (f t) t :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable a t)
    hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt

theorem smooth_prim {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (a : ℝ) :
    ContDiff ℝ ∞ (prim f a) := by
  have h := prim_deriv hf.continuous a
  refine contDiff_infty_iff_deriv.mpr ⟨fun t => (h t).differentiableAt,?_⟩
  rwa [show deriv (prim f a) = f from funext fun t => (h t).deriv]

/-- Scalar coefficient of the time moment after the spatial coordinate
has been factored out. Writing the heat term with the two sides keeps it
smooth at time zero whenever x is nonzero. -/
def coeff (x : Space d) (t : ℝ) : ℝ :=
  t * (heatSide 3 (x,t) - heatSide 3 (x,-t) -
    64 * t / (Real.sqrt (‖x‖^4 + 16 * t^2))^3)

theorem gauge_six (x : Space d) (t : ℝ) :
    gauge (x,t) ^ ((3:ℝ)+3) = (Real.sqrt (‖x‖^4 + 16 * t^2))^3 := by
  rw [show (3:ℝ)+3 = ((6:ℕ):ℝ) by norm_num, Real.rpow_natCast,
    show (6 : ℕ) = 2 * 3 by decide, pow_mul]
  simp only [gauge, Real.sq_sqrt (Real.sqrt_nonneg _)]

theorem coeff_coordinate (i : Fin d) (x : Space d) (t : ℝ) :
    t * (oddPart 3 (x,t) i - 16 * caoB 3 (x,t) i) = x i * coeff x t := by
  simp only [oddPart, forwardHeat_eq_side, evenHeat, heat_eq_sides, caoB, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, gauge_six, coeff]
  ring

theorem coeff_neg (x : Space d) (t : ℝ) : coeff x (-t) = coeff x t := by
  simp only [coeff, neg_neg, neg_sq]
  ring

theorem smooth_coeff {x : Space d} (hx : x ≠ 0) : ContDiff ℝ ∞ (coeff x) := by
  have hside : ContDiff ℝ ∞ (fun t : ℝ => heatSide 3 (x,t)) := by
    refine contDiff_iff_contDiffAt.mpr fun t => ?_
    have hn : (x,t) ≠ (0 : Point d) := fun h => hx (congrArg Prod.fst h)
    have hpair : ContDiffAt ℝ ∞ (fun u : ℝ => (x,u)) t :=
      contDiffAt_const.prodMk contDiffAt_id
    exact (contDiffAt_heatSide 3 hn).comp t hpair
  have hrad : ContDiff ℝ ∞ (fun t : ℝ => Real.sqrt (‖x‖^4 + 16*t^2)) := by
    refine ContDiff.sqrt (by fun_prop) ?_
    intro t
    positivity
  have hterm : ContDiff ℝ ∞ (fun t : ℝ => 64 * t / (Real.sqrt (‖x‖^4 + 16*t^2))^3) := by
    refine (contDiff_const.mul contDiff_id).div (hrad.pow 3) ?_
    intro t
    change (Real.sqrt (‖x‖^4 + 16*t^2))^3 ≠ 0
    positivity
  exact contDiff_id.mul ((hside.sub (hside.comp contDiff_id.neg)).sub hterm)

/-- For positive time the coefficient depends on the ratio of squared
spatial norm to time, with precisely the cancellation encoded by D. -/
theorem coeff_pos_time (x : Space d) {t : ℝ} (ht : 0 < t) :
    coeff x t = D (‖x‖^2 / t) / t := by
  have hs : Real.sqrt (‖x‖^4 + 16 * t^2) =
      t * Real.sqrt ((‖x‖^2 / t)^2 + 16) := by
    rw [show ‖x‖^4 + 16 * t^2 = t^2 * ((‖x‖^2 / t)^2 + 16) by field_simp,
      Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
  have he : -(‖x‖^2) / (4*t) = -(‖x‖^2 / t) / 4 := by ring
  unfold coeff D
  simp only [heatSide, ite_eq_left ht, ite_eq_right (not_lt.mpr (neg_nonpos.mpr ht.le)),
    sub_zero, show -((3:ℝ)+1)/2 = -2 by norm_num, Real.rpow_neg ht.le, Real.rpow_two, he, hs]
  have hpos : 0 < Real.sqrt ((‖x‖^2 / t)^2 + 16) := by positivity
  field_simp

/-- A fixed unit spatial direction realizes the radial coefficient at
radius one. This lets us use smoothness of the heat sides through time zero. -/
def unit : Space 1 := EuclideanSpace.basisFun (Fin 1) ℝ 0

theorem norm_unit : ‖unit‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 1) ℝ).orthonormal.1 0

def g (u : ℝ) : ℝ := coeff unit u

theorem smooth_g : ContDiff ℝ ∞ g :=
  smooth_coeff (norm_ne_zero_iff.mp (by rw [norm_unit]; norm_num))

theorem g_neg (u : ℝ) : g (-u) = g u := coeff_neg unit u

theorem g_pos_time {u : ℝ} (hu : 0 < u) : g u = D u⁻¹ / u := by
  rw [g, coeff_pos_time unit hu, norm_unit, one_pow, one_div]

theorem coeff_rescale {x : Space d} (hx : x ≠ 0) (t : ℝ) :
    g (t / ‖x‖^2) / ‖x‖^2 = coeff x t := by
  have hn : 0 < ‖x‖^2 := by positivity
  have hpos (u : ℝ) (hu : 0 < u) :
      g (u / ‖x‖^2) / ‖x‖^2 = coeff x u := by
    rw [g_pos_time (div_pos hu hn), coeff_pos_time x hu, inv_div]
    field_simp
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h := hpos (-t) (neg_pos.mpr ht)
    rwa [neg_div, g_neg, coeff_neg] at h
  · simp [g, coeff]
  · exact hpos t ht

/-- The primitive in the time-to-squared-radius coordinate. -/
def G : ℝ → ℝ := prim g 0

theorem smooth_G : ContDiff ℝ ∞ G := smooth_prim smooth_g 0

theorem deriv_G (u : ℝ) : HasDerivAt G (g u) u := prim_deriv smooth_g.continuous 0 u

theorem G_neg (u : ℝ) : G (-u) = - G u := by
  have h := intervalIntegral.integral_comp_neg (a := 0) (b := u) g
  simp only [g_neg, neg_zero] at h
  unfold G prim
  rw [h, intervalIntegral.integral_symm]

/-- The change to reciprocal coordinates matches the two primitives at
one. Their sum has zero derivative on the entire positive half-line. -/
theorem G_reciprocal {u : ℝ} (hu : 0 < u) :
    G u = G 1 - prim E 1 u⁻¹ := by
  let H := fun t : ℝ => G t + prim E 1 t⁻¹
  have hder (t : ℝ) (ht : 0 < t) : HasDerivAt H 0 t := by
    have h := (deriv_G t).add ((prim_deriv smooth_E.continuous 1 t⁻¹).comp t
      (hasDerivAt_inv ht.ne'))
    have hcancel : g t + E t⁻¹ * (-(t^2)⁻¹) = 0 := by
      rw [g_pos_time ht, ← mul_E t⁻¹, ← inv_pow]
      ring
    rw [hcancel] at h
    exact h
  have hc : H u = H 1 := isOpen_Ioi.is_const_of_deriv_eq_zero
    (convex_Ioi (0:ℝ)).isPreconnected
    (fun t ht => (hder t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hder t ht).deriv) hu zero_lt_one
  rw [eq_sub_iff_add_eq]
  simpa only [H, prim, inv_one, intervalIntegral.integral_same, add_zero] using hc

/-- The factor x i makes the formula zero on the whole time axis, where
the quotient in the time coordinate need not be defined by a limit. -/
def F (i : Fin d) (z : Point d) : ℝ :=
  z.1 i * G (z.2 / ‖z.1‖^2)

theorem F_neg (i : Fin d) (z : Point d) : F i (-z) = F i z := by
  simp only [F, Prod.fst_neg, Prod.snd_neg, PiLp.neg_apply, norm_neg, neg_div,
    G_neg, neg_mul_neg]

theorem F_scale (i : Fin d) {a : ℝ} (ha : 0 < a) (z : Point d) :
    F i (scale a z) = a^(4-(3:ℝ)) * F i z := by
  simp only [F, scale, PiLp.smul_apply, smul_eq_mul, norm_smul, Real.norm_of_nonneg ha.le,
    mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 ha.ne'),
    show (4:ℝ)-3 = 1 by norm_num, Real.rpow_one, mul_assoc]

/-- The reciprocal representation is valid even at spatial zero, and is
smooth throughout the open positive-time half-space. -/
theorem F_pos_time (i : Fin d) {z : Point d} (ht : 0 < z.2) :
    F i z = z.1 i * (G 1 - prim E 1 (‖z.1‖^2 / z.2)) := by
  by_cases hx : z.1 = 0
  · simp [F,hx]
  · rw [F, G_reciprocal (show 0 < z.2 / ‖z.1‖^2 by positivity), inv_div]

private theorem smooth_coord (i : Fin d) (z : Point d) :
    ContDiffAt ℝ ∞ (fun y : Point d => y.1 i) z :=
  ((EuclideanSpace.proj i : StrongDual ℝ (Space d)).contDiff.comp contDiff_fst).contDiffAt

theorem smooth_F_pos_time (i : Fin d) {z : Point d} (ht : 0 < z.2) :
    ContDiffAt ℝ ∞ (F i) z := by
  have hratio : ContDiffAt ℝ ∞ (fun q : Point d => ‖q.1‖^2 / q.2) z :=
    (contDiffAt_fst.norm_sq ℝ).div contDiffAt_snd ht.ne'
  have hs : ContDiffAt ℝ ∞ (fun q : Point d =>
      q.1 i * (G 1 - prim E 1 (‖q.1‖^2 / q.2))) z :=
    (smooth_coord i z).mul (contDiffAt_const.sub
      ((smooth_prim smooth_E 1).contDiffAt.comp z hratio))
  refine hs.congr_of_eventuallyEq ?_
  filter_upwards [(continuous_snd.tendsto z).eventually_const_lt ht] with q hq
  exact F_pos_time i hq

theorem smooth_F (i : Fin d) {z : Point d} (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (F i) z := by
  by_cases hx : z.1 = 0
  · have ht : z.2 ≠ 0 := fun he => hz (Prod.ext hx he)
    rcases ht.lt_or_gt with hneg | hpos
    · have hn : 0 < (-z).2 := neg_pos.mpr hneg
      have hflip : ContDiffAt ℝ ∞ (fun q : Point d => -q) z := contDiffAt_id.neg
      exact ((smooth_F_pos_time i hn).comp z hflip).congr_of_eventuallyEq
        (Eventually.of_forall fun q => (F_neg i q).symm)
    · exact smooth_F_pos_time i hpos
  · have hratio : ContDiffAt ℝ ∞ (fun q : Point d => q.2 / ‖q.1‖^2) z :=
      contDiffAt_snd.div (contDiffAt_fst.norm_sq ℝ) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
    exact (smooth_coord i z).mul (smooth_G.contDiffAt.comp z hratio)

/-- Differentiation along time holds even on the time axis, since the
spatial coordinate is then zero. -/
theorem F_hasDerivAt (i : Fin d) (x : Space d) (t : ℝ) :
    HasDerivAt (fun u => F i (x,u))
      (t * (oddPart 3 (x,t) i - 16 * caoB 3 (x,t) i)) t := by
  have h := ((deriv_G (t / ‖x‖^2)).comp t
    ((hasDerivAt_id' t).div_const (‖x‖^2))).const_mul (x i)
  have he : x i * (g (t / ‖x‖^2) * (1 / ‖x‖^2)) = x i * coeff x t := by
    by_cases hx : x = 0
    · simp [hx]
    · rw [← mul_div_assoc, mul_one, coeff_rescale hx]
  rw [he] at h
  rw [coeff_coordinate]
  exact h

end MomentThree
/-- At s = 3 the correction by sixteen times the second Cao component
admits an even, homogeneous time primitive, smooth off the origin. -/
theorem moment_three {d : ℕ} (i : Fin d) :
    ∃ F : Point d → ℝ, (∀ z, z ≠ 0 → ContDiffAt ℝ ∞ F z) ∧
      (∀ a : ℝ, 0 < a → ∀ z, F (scale a z) = a^(4-(3:ℝ)) * F z) ∧
      (∀ z, F (-z) = F z) ∧
      (∀ x t, (x,t) ≠ (0 : Point d) →
        HasDerivAt (fun u => F (x,u))
          (t * (oddPart 3 (x,t) i - 16 * caoB 3 (x,t) i)) t) :=
  ⟨MomentThree.F i, fun _ hz => MomentThree.smooth_F i hz,
    fun _ ha => MomentThree.F_scale i ha, MomentThree.F_neg i,
    fun x t _ => MomentThree.F_hasDerivAt i x t⟩

end Parabolic
