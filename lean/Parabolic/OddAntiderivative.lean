-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.ParamSmooth
public import Parabolic.CaoComponents
public import Parabolic.OddHeat
public import Parabolic.HeatSmooth

@[expose] public section
open MeasureTheory Set Filter
open scoped ContDiff Topology
noncomputable section
namespace Parabolic
namespace OddAntiderivative

variable {d : ℕ} {z : Point d}

private def rhs (s c : ℝ) (i : Fin d) (z : Point d) : ℝ :=
  (2 * forwardHeat s z i - evenHeat s z i) - c * caoB s z i

private def coefficient (s : ℝ) (z : Point d) : ℝ :=
  4 * z.2 / gauge z ^ (s + 3)

private theorem coefficient_smooth (s : ℝ) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (coefficient s) z := by
  have hg : 0 < gauge z := (gauge_nonneg z).lt_of_ne (Ne.symm (mt (gauge_eq_zero_iff z).mp hz))
  have h : ContDiff ℝ ∞ (fun w : Point d => ‖w.1‖ ^ 4 + 16 * w.2 ^ 2) := by
    simp_rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
    exact ((contDiff_fst.norm_sq ℝ).pow 2).add (contDiff_const.mul (contDiff_snd.pow 2))
  have hp : 0 < ‖z.1‖ ^ 4 + 16 * z.2 ^ 2 := by rw [← gauge_fourth]; positivity
  have hc : ContDiffAt ℝ ∞ gauge z :=
    (h.contDiffAt.sqrt hp.ne').sqrt (Real.sqrt_pos.mpr hp).ne'
  exact (contDiffAt_const.mul contDiffAt_snd).div (hc.rpow_const_of_ne hg.ne')
    (Real.rpow_pos_of_pos hg (s + 3)).ne'

private theorem rhs_smooth (s c : ℝ) (i : Fin d) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (rhs s c i) z := by
  have hB : ContDiffAt ℝ ∞ (caoB s) z :=
    (coefficient_smooth s hz).smul contDiffAt_fst
  have hi := (EuclideanSpace.proj i : StrongDual ℝ (Space d)).contDiff (n := ∞)
  have hf := hi.contDiffAt.comp z (contDiffAt_forwardHeat s hz)
  have he := hi.contDiffAt.comp z (contDiffAt_evenHeat s hz)
  have hb := hi.contDiffAt.comp z hB
  exact ((contDiffAt_const.mul hf).sub he).sub (contDiffAt_const.mul hb)

private theorem rhs_scale (s c : ℝ) (i : Fin d) {a : ℝ} (ha : 0 < a) (z : Point d) :
    rhs s c i (scale a z) = a ^ (-s) * rhs s c i z := by
  have he : subgroup d (scale a z) = scale a (subgroup d z) := by
    simp only [subgroup, linearChart, scale, map_smul]
  have hB : caoB s (scale a z) i = a ^ (-s) * caoB s z i := by
    rw [← (horizontal_subgroup_components s (scale a z) i).2,
      ← (horizontal_subgroup_components s z i).2, he, horizontal_scale s ha,
      PiLp.smul_apply, smul_eq_mul]
  simp only [rhs, forwardHeat_scale s ha, evenHeat_scale s ha, hB, PiLp.smul_apply,
    smul_eq_mul]
  ring

private theorem rhs_neg_space (s c : ℝ) (i : Fin d) (x : Space d) (t : ℝ) :
    rhs s c i (-x, t) = -rhs s c i (x, t) := by
  have hg : gauge (-x, t) = gauge (x, t) := by simp [gauge]
  simp only [rhs, evenHeat_spatial_odd, forwardHeat_spatial_odd, caoB, hg,
    PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
  ring

private theorem rhs_neg_time (s c : ℝ) (i : Fin d) (x : Space d) (t : ℝ) :
    rhs s c i (x, -t) = -rhs s c i (x, t) := by
  have hg : gauge (x, -t) = gauge (x, t) := by simp [gauge]
  have he : evenHeat s (x, -t) = evenHeat s (x, t) := by simp [evenHeat, heat]
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · simp only [rhs, forwardHeat, neg_pos.mpr ht, ht.not_gt, ite_true, ite_false, he,
      caoB, hg, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
    ring
  · simp [rhs, forwardHeat, evenHeat, heat, caoB]
  · simp only [rhs, forwardHeat, not_lt.mpr (neg_nonpos.mpr ht.le), ht, ite_true, ite_false, he,
      caoB, hg, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
    ring

private theorem rhs_time_continuous (s c : ℝ) (i : Fin d) (x : Space d) :
    Continuous (fun t : ℝ => rhs s c i (x, t)) := by
  by_cases hx : x = 0
  · subst x
    have he (t : ℝ) : rhs s c i (0, t) = 0 := by
      have h := rhs_neg_space s c i 0 t
      rw [neg_zero] at h
      linarith
    simp_rw [he]
    exact continuous_const
  · apply continuous_iff_continuousAt.mpr
    intro t
    have hn : (x, t) ≠ (0 : Point d) := fun h => hx (congrArg Prod.fst h)
    exact (rhs_smooth s c i hn).continuousAt.comp (f := fun u : ℝ => (x, u))
      (continuous_const.prodMk continuous_id).continuousAt

/-- At unit time the kernel is x_i times a smooth even scalar function. -/
private def unitCoeff (s c : ℝ) (x : Space d) : ℝ :=
  heat s (x, 1) - c * coefficient s (x, 1)

private theorem unitCoeff_smooth (s c : ℝ) :
    ContDiff ℝ ∞ (unitCoeff s c : Space d → ℝ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  have hn : (x, (1 : ℝ)) ≠ (0 : Point d) := by simp
  have he : ContDiffAt ℝ ∞ (fun y : Space d => (y, (1 : ℝ))) x :=
    contDiffAt_id.prodMk contDiffAt_const
  exact ((contDiffAt_heat s hn).comp x he).sub
    (contDiffAt_const.mul ((coefficient_smooth s hn).comp x he))

private theorem unitCoeff_neg (s c : ℝ) (x : Space d) :
    unitCoeff s c (-x) = unitCoeff s c x := by
  simp [unitCoeff, heat, coefficient, gauge]

private theorem rhs_one (s c : ℝ) (i : Fin d) (x : Space d) :
    rhs s c i (x, 1) = x i * unitCoeff s c x := by
  simp only [rhs, unitCoeff, coefficient, forwardHeat, zero_lt_one, ite_true,
    evenHeat, caoB, PiLp.smul_apply, smul_eq_mul]
  ring

private def radialTerm (k : ℕ) (c : ℝ) (x : Space d) (u : ℝ) : ℝ :=
  u ^ k * unitCoeff ((k : ℝ) + 2) c (u • x)

private theorem radialTerm_smooth (k : ℕ) (c : ℝ) :
    ContDiff ℝ ∞ (fun z : Space d × ℝ => radialTerm k c z.1 z.2) :=
  (contDiff_snd.pow k).mul ((unitCoeff_smooth _ _).comp (contDiff_snd.smul contDiff_fst))

private theorem radialTerm_continuous (k : ℕ) (c : ℝ) (x : Space d) :
    Continuous (radialTerm k c x) :=
  (radialTerm_smooth k c).continuous.comp (continuous_const.prodMk continuous_id)

private def reference (k : ℕ) (c : ℝ) (i : Fin d) (x : Space d) (r : ℝ) : ℝ :=
  (-2 * x i) * ∫ u in (0 : ℝ)..r, radialTerm k c x u

private theorem reference_smooth (k : ℕ) (c : ℝ) (i : Fin d) :
    ContDiff ℝ ∞ (fun x : Space d => reference k c i x 1) := by
  have hproj : ContDiff ℝ ∞ (fun x : Space d => x i) :=
    (EuclideanSpace.proj i : StrongDual ℝ (Space d)).contDiff
  have hi : ContDiff ℝ ∞ (fun x : Space d => ∫ u in (0 : ℝ)..1, radialTerm k c x u) := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    exact contDiff_interval_param (F := fun z : Space d × ℝ => radialTerm k c z.1 z.2)
      (fun _ _ => (radialTerm_smooth k c).contDiffAt)
  exact (contDiff_const.mul hproj).mul hi

/-- Fix the integration constant at time one, and extend along each fiber. -/
private def primitive (k : ℕ) (c : ℝ) (i : Fin d) (z : Point d) : ℝ :=
  reference k c i z.1 1 + ∫ u in (1 : ℝ)..z.2, rhs ((k : ℝ) + 2) c i (z.1, u)

private theorem primitive_deriv (k : ℕ) (c : ℝ) (i : Fin d) (x : Space d) (t : ℝ) :
    HasDerivAt (fun u => primitive k c i (x, u)) (rhs ((k : ℝ) + 2) c i (x, t)) t := by
  have hc := rhs_time_continuous ((k : ℝ) + 2) c i x
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 1 t)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt).const_add (reference k c i x 1)

private theorem primitive_one (k : ℕ) (c : ℝ) (i : Fin d) (x : Space d) :
    primitive k c i (x, 1) = reference k c i x 1 := by
  simp [primitive]

private theorem same_derivative {S : Set ℝ} (ho : IsOpen S) (hc : IsPreconnected S)
    {f g l : ℝ → ℝ} (hf : ∀ t ∈ S, HasDerivAt f (l t) t)
    (hg : ∀ t ∈ S, HasDerivAt g (l t) t) {a : ℝ} (ha : a ∈ S) (he : f a = g a) :
    EqOn f g S :=
  ho.eqOn_of_deriv_eq hc (fun t ht => (hf t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hg t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hf t ht).deriv.trans (hg t ht).deriv.symm) ha he

private theorem primitive_even_time (k : ℕ) (c : ℝ) (i : Fin d) (x : Space d) (t : ℝ) :
    primitive k c i (x, -t) = primitive k c i (x, t) := by
  have hd (u : ℝ) : HasDerivAt (fun v => primitive k c i (x, -v))
      (rhs ((k : ℝ) + 2) c i (x, u)) u := by
    have h := (primitive_deriv k c i x (-u)).comp u (hasDerivAt_id' u).neg
    rw [rhs_neg_time, mul_neg_one, neg_neg] at h
    exact h
  exact same_derivative isOpen_univ isPreconnected_univ (fun u _ => hd u)
    (fun u _ => primitive_deriv k c i x u) (mem_univ 0) (by simp) (mem_univ t)

private theorem primitive_odd_space (k : ℕ) (c : ℝ) (i : Fin d) (x : Space d) (t : ℝ) :
    primitive k c i (-x, t) = -primitive k c i (x, t) := by
  simp only [primitive, reference, radialTerm, PiLp.neg_apply, smul_neg, unitCoeff_neg,
    rhs_neg_space, intervalIntegral.integral_neg]
  ring

/-- Along the time segment from 1 to t all points avoid the origin if
the spatial point is nonzero or the final time is positive. -/
private theorem primitive_smooth_segment (k : ℕ) (c : ℝ) (i : Fin d)
    (hz : z.1 ≠ 0 ∨ 0 < z.2) : ContDiffAt ℝ ∞ (primitive k c i) z := by
  let path (p : Point d × ℝ) : Point d := (p.1.1, (p.1.2 - 1) * p.2 + 1)
  have hpath : ContDiff ℝ ∞ path := by unfold path; fun_prop
  let H := rhs ((k : ℝ) + 2) c i ∘ path
  have hH (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ ∞ H (z, u) := by
    have hn : path (z, u) ≠ 0 := by
      intro he
      rcases hz with hx | ht
      · exact hx (congrArg Prod.fst he)
      · have ht' : (z.2 - 1) * u + 1 = 0 := congrArg Prod.snd he
        nlinarith only [ht', ht, hu.1, hu.2, mul_nonneg ht.le hu.1]
    exact (rhs_smooth _ _ i hn).comp (z, u) hpath.contDiffAt
  have hi := contDiff_interval_param (F := H) hH
  have he : primitive k c i = fun p : Point d => reference k c i p.1 1 +
      (p.2 - 1) * ∫ u in (0 : ℝ)..1, H (p, u) := by
    funext p
    have h := intervalIntegral.smul_integral_comp_mul_add (a := 0) (b := 1)
      (fun u => rhs ((k : ℝ) + 2) c i (p.1, u)) (p.2 - 1) 1
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one, sub_add_cancel] at h
    exact congrArg (reference k c i p.1 1 + ·) h.symm
  rw [he]
  exact ((reference_smooth k c i).comp contDiff_fst).contDiffAt.add
    ((contDiffAt_snd.sub contDiffAt_const).mul hi)

private theorem primitive_smooth (k : ℕ) (c : ℝ) (i : Fin d) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (primitive k c i) z := by
  by_cases h : z.1 ≠ 0 ∨ 0 < z.2
  · exact primitive_smooth_segment k c i h
  push Not at h
  have ht : z.2 < 0 := lt_of_le_of_ne h.2 (fun he => hz (Prod.ext h.1 he))
  let flipTime (p : Point d) := (p.1, -p.2)
  have hf : ContDiffAt ℝ ∞ flipTime z := contDiffAt_fst.prodMk contDiffAt_snd.neg
  have hu := primitive_smooth_segment (z := flipTime z) k c i (Or.inr (neg_pos.mpr ht))
  refine (hu.comp z hf).congr_of_eventuallyEq (Eventually.of_forall fun p => ?_)
  exact (primitive_even_time k c i p.1 p.2).symm

/-- In the parameter u > 0 the derivative at time u² agrees with
the derivative of the finite reference integral up to u⁻¹. -/
private theorem square_derivative_value (k : ℕ) (c : ℝ) (i : Fin d) (x : Space d)
    {u : ℝ} (hu : 0 < u) :
    rhs ((k : ℝ) + 2) c i (x, u ^ 2) * (2 * u) =
      (-2 * x i) * (radialTerm k c x u⁻¹ * (-(u ^ 2)⁻¹)) := by
  have he : scale u (u⁻¹ • x, (1 : ℝ)) = (x, u ^ 2) := by
    simp [scale, smul_inv_smul₀ hu.ne']
  have h := rhs_scale ((k : ℝ) + 2) c i hu (u⁻¹ • x, 1)
  rw [he, rhs_one, PiLp.smul_apply, smul_eq_mul] at h
  rw [h, Real.rpow_neg hu.le, Real.rpow_add hu, Real.rpow_natCast, Real.rpow_two,
    radialTerm, inv_pow]
  field_simp

private theorem primitive_square (k : ℕ) (c : ℝ) (i : Fin d) (x : Space d)
    {a : ℝ} (ha : 0 < a) :
    primitive k c i (x, a ^ 2) = reference k c i x a⁻¹ := by
  let dval (u : ℝ) := rhs ((k : ℝ) + 2) c i (x, u ^ 2) * (2 * u)
  have hleft (u : ℝ) : HasDerivAt (fun v => primitive k c i (x, v ^ 2)) (dval u) u := by
    have hu : HasDerivAt (fun v : ℝ => v ^ 2) (2 * u) u := by
      simpa using hasDerivAt_pow 2 u
    exact (primitive_deriv k c i x (u ^ 2)).comp u hu
  have hright (u : ℝ) (hu : 0 < u) :
      HasDerivAt (fun v : ℝ => reference k c i x v⁻¹) (dval u) u := by
    have hc := radialTerm_continuous k c x
    have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 u⁻¹)
      (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
    unfold dval
    rw [square_derivative_value k c i x hu]
    exact (hd.comp u (hasDerivAt_inv hu.ne')).const_mul (-2 * x i)
  exact same_derivative isOpen_Ioi isPreconnected_Ioi (fun u _ => hleft u)
    (fun u hu => hright u hu) (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one)
    (by simp [primitive_one]) ha

/-- Rescale the finite interval in the reference integral. The coordinate
factor a cancels the change of length, leaving exactly a^(-k). -/
private theorem reference_scale (k : ℕ) (c : ℝ) (i : Fin d) (x : Space d)
    {a : ℝ} (ha : 0 < a) :
    reference k c i (a • x) a⁻¹ =
      a ^ (2 - ((k : ℝ) + 2)) * reference k c i x 1 := by
  have he (u : ℝ) :
      radialTerm k c (a • x) (a⁻¹ * u) = (a⁻¹) ^ k * radialTerm k c x u := by
    unfold radialTerm
    rw [mul_pow, smul_smul, mul_right_comm a⁻¹ u a, inv_mul_cancel₀ ha.ne', one_mul, mul_assoc]
  have hi := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (radialTerm k c (a • x)) a⁻¹
  rw [smul_eq_mul, mul_zero, mul_one] at hi
  simp_rw [he, intervalIntegral.integral_const_mul] at hi
  rw [reference, reference, ← hi, PiLp.smul_apply, smul_eq_mul,
    show 2 - ((k : ℝ) + 2) = -(k : ℝ) by ring, Real.rpow_neg ha.le, Real.rpow_natCast, inv_pow]
  field_simp

/-- The two rescaled primitives have the same derivative on the whole
time line. Their values at time one agree by the finite substitution. -/
private theorem primitive_scale (k : ℕ) (c : ℝ) (i : Fin d)
    {a : ℝ} (ha : 0 < a) (z : Point d) :
    primitive k c i (scale a z) = a ^ (2 - ((k : ℝ) + 2)) * primitive k c i z := by
  obtain ⟨x, t⟩ := z
  let s := (k : ℝ) + 2
  have hpow : a ^ (2 - s) = a ^ (-s) * a ^ 2 := by
    rw [show 2 - s = -s + 2 by ring, Real.rpow_add ha, Real.rpow_two]
  have hl (u : ℝ) : HasDerivAt (fun v => primitive k c i (a • x, a ^ 2 * v))
      (a ^ (2 - s) * rhs s c i (x, u)) u := by
    have h := (primitive_deriv k c i (a • x) (a ^ 2 * u)).comp u
      (hasDerivAt_const_mul (x := u) (a ^ 2))
    change HasDerivAt (fun v => primitive k c i (a • x, a ^ 2 * v))
      (rhs s c i (scale a (x, u)) * a ^ 2) u at h
    rw [rhs_scale s c i ha, mul_right_comm] at h
    rw [hpow]
    exact h
  have hr (u : ℝ) : HasDerivAt (fun v => a ^ (2 - s) * primitive k c i (x, v))
      (a ^ (2 - s) * rhs s c i (x, u)) u :=
    (primitive_deriv k c i x u).const_mul _
  have he : primitive k c i (a • x, a ^ 2 * 1) = a ^ (2 - s) * primitive k c i (x, 1) := by
    rw [mul_one, primitive_square k c i _ ha, primitive_one]
    exact reference_scale k c i x ha
  exact same_derivative isOpen_univ isPreconnected_univ (fun u _ => hl u)
    (fun u _ => hr u) (mem_univ 1) he (mem_univ t)

end OddAntiderivative

open OddAntiderivative in
/-- The time-odd heat coordinate corrected by the corresponding Cao coordinate
has a smooth off-origin primitive of degree 2-s, odd under inversion.
The construction uses only finite interval integrals, also when k = 0. -/
theorem odd_antiderivative {d : ℕ} (k : ℕ) (c : ℝ) (i : Fin d) :
    let s := (k : ℝ) + 2
    let K : Point d → ℝ := fun z =>
      (2 * forwardHeat s z i - evenHeat s z i) - c * caoB s z i
    ∃ F : Point d → ℝ, (∀ z, z ≠ 0 → ContDiffAt ℝ ∞ F z) ∧
      (∀ a : ℝ, 0 < a → ∀ z, F (scale a z) = a ^ (2 - s) * F z) ∧
      (∀ z, F (-z) = -F z) ∧
      ∀ (x : Space d) (t : ℝ), (x, t) ≠ (0 : Point d) →
        HasDerivAt (fun u => F (x, u)) (K (x, t)) t := by
  intro s K
  refine ⟨primitive k c i, fun _ hz => primitive_smooth k c i hz,
    fun _ ha z => primitive_scale k c i ha z, ?_, fun x t _ => primitive_deriv k c i x t⟩
  rintro ⟨x, t⟩
  change primitive k c i (-x, -t) = -primitive k c i (x, t)
  rw [primitive_even_time, primitive_odd_space]

end Parabolic
