-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.ParamSmooth
public import Parabolic.OddHeat
public import Parabolic.CaoComponents

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

open scoped ContDiff
namespace Meridian
variable {d k : ℕ} {P f g : ℝ → ℝ}

/-- Use the spatial norm as unit length. The value on the axis is forced
by the spatial coordinate factor. -/
def liftP (k : ℕ) (P : ℝ → ℝ) (i : Fin d) (z : Point d) : ℝ :=
  (‖z.1‖ ^ (-((k:ℝ)+1)) * P (z.2/‖z.1‖^2)) * z.1 i

theorem smooth_off_axis (k : ℕ) (i : Fin d) (hp : ContDiff ℝ ∞ P)
    {z : Point d} (hx : z.1 ≠ 0) : ContDiffAt ℝ ∞ (liftP k P i) z := by
  have hr : ContDiffAt ℝ ∞ (fun y : Point d => ‖y.1‖) z :=
    contDiffAt_fst.norm ℝ hx
  have hn : ‖z.1‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have ht : ContDiffAt ℝ ∞ (fun y : Point d => y.2 / ‖y.1‖^2) z :=
    contDiffAt_snd.div (hr.pow 2) (pow_ne_zero _ hn)
  exact ((hr.rpow_const_of_ne hn).mul (hp.contDiffAt.comp z ht)).mul
    ((EuclideanSpace.proj i : StrongDual ℝ (Space d)).contDiff.contDiffAt.comp z contDiffAt_fst)

theorem time_odd (k : ℕ) (i : Fin d) (ho : ∀ t, P (-t) = -P t) (x : Space d) (t : ℝ) :
    liftP k P i (x,-t) = -liftP k P i (x,t) := by
  simp [liftP, neg_div, ho]

theorem lift_inversion (k : ℕ) (i : Fin d) (ho : ∀ t, P (-t) = -P t) (z : Point d) :
    liftP k P i (-z) = liftP k P i z := by
  simp [liftP, neg_div, ho]

theorem lift_scale (k : ℕ) (P : ℝ → ℝ) (i : Fin d) (a : ℝ) (ha : 0 < a) (z : Point d) :
    liftP k P i (scale a z) = a ^ (2-((k:ℝ)+2)) * liftP k P i z := by
  have he : a ^ (-((k:ℝ)+1)) * a = a ^ (2-((k:ℝ)+2)) := by
    rw [← Real.rpow_add_one ha.ne']
    congr 1
    ring
  simp only [liftP, scale, norm_smul, Real.norm_of_nonneg ha.le, mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero 2 ha.ne'), Real.mul_rpow ha.le (norm_nonneg _),
    PiLp.smul_apply, smul_eq_mul, ← he]
  ring

theorem lift_deriv (k : ℕ) (i : Fin d) (hp : ∀ t, HasDerivAt P (g t) t)
    {x : Space d} (hx : x ≠ 0) (t : ℝ) :
    HasDerivAt (fun u => liftP k P i (x,u)) ((‖x‖ ^ (-((k:ℝ)+3)) * g (t/‖x‖^2)) * x i) t := by
  have hr := norm_pos_iff.mpr hx
  have he : ‖x‖ ^ (-((k:ℝ)+3)) = ‖x‖ ^ (-((k:ℝ)+1)) / ‖x‖^2 := by
    rw [← Real.rpow_two, ← Real.rpow_sub hr]
    congr 1
    ring
  have hd := (((hp _).comp t ((hasDerivAt_id' t).div_const (‖x‖^2))).const_mul
    (‖x‖ ^ (-((k:ℝ)+1)))).mul_const (x i)
  rw [he, div_mul_eq_mul_div]
  exact hd.congr_deriv (by ring)

def pole (k : ℕ) (f : ℝ → ℝ) (i : Fin d) (z : Point d) : ℝ :=
  (-2 * (Real.sqrt z.2)⁻¹ ^ (k+1) *
    ∫ v in (0:ℝ)..1, v^k * f (v^2 * (‖z.1‖^2/z.2))) * z.1 i

theorem smooth_pole (k : ℕ) (i : Fin d) (hf : ContDiff ℝ ∞ f)
    {z : Point d} (ht : 0 < z.2) : ContDiffAt ℝ ∞ (pole k f i) z := by
  let G := fun w : Point d × ℝ => w.2 ^ k * f (w.2^2 * (‖w.1.1‖^2 / w.1.2))
  have hg : ∀ v ∈ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ G (z,v) := by
    intro v _
    have hn : ContDiffAt ℝ ∞ (fun w : Point d × ℝ => ‖w.1.1‖ ^ 2) (z,v) :=
      (contDiffAt_fst.comp (z,v) contDiffAt_fst).norm_sq ℝ
    have hd : ContDiffAt ℝ ∞ (fun w : Point d × ℝ => w.2^2 * (‖w.1.1‖^2 / w.1.2)) (z,v) :=
      (contDiffAt_snd.pow 2).mul (hn.div (contDiffAt_snd.comp (z,v) contDiffAt_fst) ht.ne')
    exact (contDiffAt_snd.pow k).mul (hf.contDiffAt.comp _ hd)
  have ht' : ContDiffAt ℝ ∞ (fun w : Point d => (Real.sqrt w.2)⁻¹) z :=
    (contDiffAt_snd.sqrt ht.ne').inv (Real.sqrt_pos.mpr ht).ne'
  exact ((contDiffAt_const.mul (ht'.pow (k+1))).mul (contDiff_interval_param hg)).mul
    ((EuclideanSpace.proj i : StrongDual ℝ (Space d)).contDiff.contDiffAt.comp z contDiffAt_fst)

theorem smooth_lift (k : ℕ) (i : Fin d) (hp : ContDiff ℝ ∞ P) (hf : ContDiff ℝ ∞ f)
    (ho : ∀ t, P (-t) = -P t)
    (he : ∀ x r : ℝ, 0 < x → 0 < r →
      r ^ (-((k:ℝ)+1)) * P (x/r^2) = -2 * (Real.sqrt x)⁻¹ ^ (k+1) *
        ∫ v in (0:ℝ)..1, v^k * f (v^2 * (r^2/x)))
    (z : Point d) (hz : z ≠ 0) : ContDiffAt ℝ ∞ (liftP k P i) z := by
  have hu (w : Point d) (ht : 0 < w.2) : ContDiffAt ℝ ∞ (liftP k P i) w := by
    apply (smooth_pole k i hf ht).congr_of_eventuallyEq
    filter_upwards [(continuous_snd.tendsto w).eventually_const_lt ht] with y hy
    by_cases hx : y.1 = 0
    · simp [liftP,pole,hx]
    exact congrArg (· * y.1 i) (he _ _ hy (norm_pos_iff.mpr hx))
  by_cases hx : z.1 = 0
  · rcases lt_or_gt_of_ne (show z.2 ≠ 0 from fun ht => hz (Prod.ext hx ht)) with ht|ht
    · let R : Point d → Point d := fun y => (y.1,-y.2)
      have hR : ContDiffAt ℝ ∞ R z := contDiffAt_fst.prodMk contDiffAt_snd.neg
      apply ((hu (R z) (neg_pos.mpr ht)).comp z hR).neg.congr_of_eventuallyEq
      exact Eventually.of_forall fun y => by simp [R,time_odd k i ho]
    exact hu z ht
  exact smooth_off_axis k i hp hx

end Meridian

end Parabolic
