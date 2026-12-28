-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddPartition
public import Parabolic.Zeta
public import Parabolic.Recenter
public import Parabolic.Sharp
public import Parabolic.HOddDimension

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Parabolic.Odd.Heis

variable {n : ℕ} {s C T : ℝ}

/-- The correction is linear in the amplitude, with no restriction on its size. -/
theorem recenter_of_zeta {μ : Measure (Point (n+n))} {U : Point (n+n)} {r M A e : ℝ}
    {H ζ : Point (n+n) → ℝ} (hr : 0 < r) (hC : 0 < C) (hM : 0 < M)
    (hT : 0 < T) (he : 0 ≤ e) (hA : T + T * M * C ≤ A)
    (hmass : μ (closedBall (groupDiff n) U (2 * r)) ≤ ENNReal.ofReal (M * r ^ s))
    (hz : ZetaBounds (groupDiff n) μ U r s C ζ)
    (hm : Measurable H) (hsub : Function.support H ⊆ closedBall (groupDiff n) U (2 * r))
    (hsize : ∀ x, |H x| ≤ T * e)
    (hlip : ∀ x y, |H x - H y| ≤ T * e / r * gauge ((groupDiff n) x y)) :
    CenteredBump (groupDiff n) μ U r (A * e) (recentered H (∫ x, H x ∂μ) ζ) := by
  let m := ∫ x, H x ∂μ
  let D := closedBall (groupDiff n) U (2 * r)
  have hfin : μ D < ∞ := hmass.trans_lt ENNReal.ofReal_lt_top
  have hout (x) (hx : x ∉ D) : H x = 0 :=
    Function.notMem_support.mp fun hn => hx (hsub hn)
  have hi : Integrable H μ := by
    apply (integrableOn_iff_integrable_of_support_subset hsub).mp
    exact Measure.integrableOn_of_bounded hfin.ne hm.aestronglyMeasurable (M := T * e)
      (Eventually.of_forall fun x => by simpa using hsize x)
  have hmean : |m| ≤ T * e * (M * r ^ s) := by
    unfold m
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout, ← Real.norm_eq_abs]
    refine (norm_setIntegral_le_of_norm_le_const hfin (C := T * e)
      (fun x _ => by simpa using hsize x)).trans ?_
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (by positivity) hmass)
      (by positivity)
  have hamp : T * e + |m| * (C * r ^ (-s)) ≤ A * e := by
    calc
      _ ≤ T * e + T * e * (M * r ^ s) * (C * r ^ (-s)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hmean (by positivity))
      _ = (T + T * M * C) * e := by
        rw [Real.rpow_neg hr.le]
        have hp : 0 < r ^ s := by positivity
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hA he
  have hsupport : Function.support (recentered H m ζ) ⊆ D := by
    intro x hx
    by_contra hn
    have hzero : ζ x = 0 := Function.notMem_support.mp fun h => hn (hz.support h)
    exact hx (by simp [recentered, hout x hn, hzero])
  have hA₀ : 0 < A := lt_of_lt_of_le (by positivity) hA
  refine ⟨hr, by positivity, hm.sub (hz.measurable.const_mul m),
    (measure_mono hsupport).trans_lt hfin, ?_, ?_, ?_, fun x hx => hsupport hx⟩
  · have hiζ := Integrable.of_integral_ne_zero (hz.integral.trans_ne one_ne_zero)
    unfold recentered
    rw [integral_sub hi (hiζ.const_mul m), integral_const_mul, hz.integral, mul_one, sub_self]
  · intro x
    refine (abs_sub _ _).trans (le_trans ?_ hamp)
    rw [abs_mul, abs_of_nonneg (hz.nonneg x)]
    exact add_le_add (hsize x) (mul_le_mul_of_nonneg_left (hz.size x) (abs_nonneg _))
  · intro x y
    rw [recentered, recentered, sub_sub_sub_comm, ← mul_sub]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    calc
      _ ≤ T * e / r * gauge ((groupDiff n) x y) + |m| * (C * r ^ (-s) / r * gauge ((groupDiff n) x y)) :=
        add_le_add (hlip x y) (mul_le_mul_of_nonneg_left (hz.lip x y) (abs_nonneg _))
      _ = (T * e + |m| * (C * r ^ (-s))) / r * gauge ((groupDiff n) x y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hamp hr.le)
        (gauge_nonneg _)

/-- Uniform recentering and the support mass needed for a centered bump level. -/
theorem uniform_recenter (n : ℕ) (hs : 0 < s) (hC : 0 < C) (hT : 0 < T) :
    ∃ A : ℝ, 0 < A ∧ ∀ μ : Measure (Point (n+n)), ADR (groupDiff n) s C μ →
      ∀ U ∈ μ.support, ∀ r : ℝ, 0 < r → Below (groupDiff n) μ r →
      ∀ e : ℝ, 0 ≤ e → ∀ H : Point (n+n) → ℝ, Continuous H →
        tsupport H ⊆ closedBall (groupDiff n) U (2 * r) →
        (∀ x, |H x| ≤ T * e) →
        (∀ x y, |H x - H y| ≤ T * e / r * gauge ((groupDiff n) x y)) →
        let m := ∫ x, H x ∂μ
        let g := recentered H m (normalizedZeta (groupDiff n) μ U r)
        CenteredBump (groupDiff n) μ U r (A * e) g ∧ μ.real (Function.support g) ≤ A * r ^ s := by
  obtain ⟨G, hG, hg⟩ := (group_homogeneous n).upper_growth hs.le hC
  let M := G * 3 ^ s
  have hM : 0 < M := by unfold M; positivity
  let A := max M (T + T * M * C)
  have hMA : M ≤ A := le_max_left _ _
  refine ⟨A, hM.trans_le hMA, ?_⟩
  intro μ hμ U hU r hr hD e he H hc hsupp hsize hlip m g
  have hmass : μ (closedBall (groupDiff n) U (2 * r)) ≤ ENNReal.ofReal (M * r ^ s) :=
    zeta_closedBall_mass (hg μ hμ) hU hr
  have hz := hμ.normalizedZeta_bounds (group_homogeneous n) (group_triangle n) gauge_groupDiff_comm
    (hg μ hμ) hU hr hD
  have hb : CenteredBump (groupDiff n) μ U r (A * e) g :=
    recenter_of_zeta hr hC hM hT he (le_max_right _ _) hmass hz hc.measurable
      ((subset_tsupport H).trans hsupp) hsize hlip
  refine ⟨hb, ?_⟩
  have hsub : Function.support g ⊆ closedBall (groupDiff n) U (2 * r) := fun x hx => hb.radius x hx
  exact (ENNReal.toReal_le_of_le_ofReal (by positivity)
    ((measure_mono hsub).trans hmass)).trans
    (mul_le_mul_of_nonneg_right hMA (Real.rpow_nonneg hr.le _))

end Parabolic.Odd.Heis
