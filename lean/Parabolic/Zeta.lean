-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Recenter
public import Parabolic.Growth

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d : ℕ} {δ : Diff d} {μ : Measure (Point d)} {U : Point d}
  {r s C A B a W : ℝ} {H : Point d → ℝ}

/-- The cutoff is one on the inner ball and falls linearly to zero at twice the radius. -/
def zetaTent (δ : Diff d) (U : Point d) (r : ℝ) (x : Point d) : ℝ :=
  max 0 (min 1 (2 - gauge (δ U x) / r))

def normalizedZeta (δ : Diff d) (μ : Measure (Point d)) (U : Point d) (r : ℝ)
    (x : Point d) : ℝ :=
  (∫ y, zetaTent δ U r y ∂μ)⁻¹ * zetaTent δ U r x

theorem continuous_zetaTent (hδ : Homogeneous δ) (U : Point d) (r : ℝ) :
    Continuous (zetaTent δ U r) := by
  have hc : Continuous (fun x => gauge (δ U x)) :=
    continuous_gauge.comp (hδ.continuous.comp (continuous_const.prodMk continuous_id))
  exact continuous_const.max (continuous_const.min (continuous_const.sub (hc.div_const r)))

theorem zetaTent_bounds (δ : Diff d) (U : Point d) (r : ℝ) (x : Point d) :
    zetaTent δ U r x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem zetaTent_eq_one (hr : 0 < r) {x : Point d} (hx : x ∈ ball δ U r) :
    zetaTent δ U r x = 1 := by
  have h : gauge (δ U x) / r < 1 := (div_lt_one hr).mpr hx
  rw [zetaTent, min_eq_left (by linarith : 1 ≤ 2 - gauge (δ U x) / r),
    max_eq_right zero_le_one]

theorem zetaTent_support (δ : Diff d) (U : Point d) (hr : 0 < r) :
    Function.support (zetaTent δ U r) ⊆ closedBall δ U (2 * r) := by
  intro x hx
  change gauge (δ U x) ≤ 2 * r
  apply le_of_not_gt
  intro h
  have h' : 2 < gauge (δ U x) / r := (lt_div_iff₀ hr).mpr h
  exact hx (max_eq_left (min_le_of_right_le (sub_nonpos.mpr h'.le)))

theorem zetaTent_lip
    (tri : ∀ x y z, gauge (δ x z) ≤ gauge (δ x y) + gauge (δ y z))
    (hsym : ∀ x y, gauge (δ x y) = gauge (δ y x)) (U : Point d) (hr : 0 < r)
    (x y : Point d) : |zetaTent δ U r x - zetaTent δ U r y| ≤ gauge (δ x y) / r := by
  have hg : 0 ≤ gauge (δ x y) := Real.sqrt_nonneg _
  have hdist : |gauge (δ U y) - gauge (δ U x)| ≤ gauge (δ x y) := by
    rw [abs_le]
    constructor <;> linarith only [tri U x y, tri U y x, hsym y x]
  unfold zetaTent
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [sub_self, abs_zero]; positivity
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [sub_self, abs_zero]; positivity
  rw [sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos hr]
  exact div_le_div_of_nonneg_right hdist hr.le

/-- Use the open triple ball so the growth hypothesis need not include closed balls. -/
theorem zeta_closedBall_mass
    (hupper : ∀ p ∈ μ.support, ∀ R : ℝ, 0 < R →
      μ (ball δ p R) ≤ ENNReal.ofReal (A * R ^ s))
    (hU : U ∈ μ.support) (hr : 0 < r) :
    μ (closedBall δ U (2 * r)) ≤ ENNReal.ofReal (A * 3 ^ s * r ^ s) := by
  have hsub : closedBall δ U (2 * r) ⊆ ball δ U (3 * r) :=
    fun x hx => (show gauge (δ U x) ≤ 2 * r from hx).trans_lt (by linarith)
  refine (measure_mono hsub).trans ((hupper U hU (3 * r) (by positivity)).trans_eq ?_)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hr.le, mul_assoc]

theorem integral_zetaTent_lower (hδ : Homogeneous δ) (hμ : ADR δ s C μ)
    (hU : U ∈ μ.support) (hr : 0 < r) (hD : Below δ μ r)
    (hfin : μ (closedBall δ U (2 * r)) ≠ ∞) :
    r ^ s / C ≤ ∫ x, zetaTent δ U r x ∂μ := by
  have hi : Integrable (zetaTent δ U r) μ := by
    apply (integrableOn_iff_integrable_of_support_subset (zetaTent_support δ U hr)).mp
    apply Measure.integrableOn_of_bounded hfin
      (continuous_zetaTent hδ U r).aestronglyMeasurable (M := 1)
    refine Filter.Eventually.of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (zetaTent_bounds δ U r x).1]
    exact (zetaTent_bounds δ U r x).2
  obtain ⟨hl, hu⟩ := hμ.bounds U hU r hr hD
  have hf := (hu.trans_lt ENNReal.ofReal_lt_top).ne
  have hm : MeasurableSet (ball δ U r) :=
    measurableSet_gauge_mem hδ.continuous.measurable measurableSet_Iio U
  calc
    _ ≤ μ.real (ball δ U r) := (ENNReal.ofReal_le_iff_le_toReal hf).mp hl
    _ = ∫ _ in ball δ U r, (1 : ℝ) ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ ∫ x in ball δ U r, zetaTent δ U r x ∂μ :=
      setIntegral_mono_on (integrableOn_const hf) hi.integrableOn hm
        (fun _ hx => (zetaTent_eq_one hr hx).ge)
    _ ≤ _ := setIntegral_le_integral hi
      (Filter.Eventually.of_forall fun x => (zetaTent_bounds δ U r x).1)

/-- Properties of the normalized correction needed for recentering. -/
structure ZetaBounds (δ : Diff d) (μ : Measure (Point d)) (U : Point d)
    (r s C : ℝ) (ζ : Point d → ℝ) : Prop where
  measurable : Measurable ζ
  support : Function.support ζ ⊆ closedBall δ U (2 * r)
  nonneg : ∀ x, 0 ≤ ζ x
  size : ∀ x, ζ x ≤ C * r ^ (-s)
  lip : ∀ x y, |ζ x - ζ y| ≤ C * r ^ (-s) / r * gauge (δ x y)
  integral : (∫ x, ζ x ∂μ) = 1

/-- The normalization costs at most C times the inverse scale volume. -/
theorem ADR.normalizedZeta_bounds (hμ : ADR δ s C μ) (hδ : Homogeneous δ)
    (tri : ∀ x y z, gauge (δ x z) ≤ gauge (δ x y) + gauge (δ y z))
    (hsym : ∀ x y, gauge (δ x y) = gauge (δ y x))
    (hupper : ∀ p ∈ μ.support, ∀ R : ℝ, 0 < R →
      μ (ball δ p R) ≤ ENNReal.ofReal (A * R ^ s))
    (hU : U ∈ μ.support) (hr : 0 < r) (hD : Below δ μ r) :
    ZetaBounds δ μ U r s C (normalizedZeta δ μ U r) := by
  let m := ∫ x, zetaTent δ U r x ∂μ
  have hC := hμ.positive
  have hf := ((zeta_closedBall_mass hupper hU hr).trans_lt ENNReal.ofReal_lt_top).ne
  have hl : r ^ s / C ≤ m := integral_zetaTent_lower hδ hμ hU hr hD hf
  have hm : 0 < m := lt_of_lt_of_le (by positivity) hl
  have hinv : m⁻¹ ≤ C * r ^ (-s) := by
    calc
      _ ≤ (r ^ s / C)⁻¹ := by
        simpa only [one_div] using one_div_le_one_div_of_le (by positivity) hl
      _ = _ := by rw [inv_div, Real.rpow_neg hr.le, div_eq_mul_inv]
  refine ⟨(continuous_zetaTent hδ U r).measurable.const_mul m⁻¹, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    refine zetaTent_support δ U hr ?_
    intro hz
    exact hx (by rw [normalizedZeta, hz, mul_zero])
  · intro x
    exact mul_nonneg (inv_nonneg.mpr hm.le) (zetaTent_bounds δ U r x).1
  · intro x
    exact (mul_le_of_le_one_right (inv_nonneg.mpr hm.le) (zetaTent_bounds δ U r x).2).trans hinv
  · intro x y
    change |m⁻¹ * zetaTent δ U r x - m⁻¹ * zetaTent δ U r y| ≤ _
    rw [← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hm)]
    calc
      _ ≤ C * r ^ (-s) * (gauge (δ x y) / r) :=
        mul_le_mul hinv (zetaTent_lip tri hsym U hr x y) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · unfold normalizedZeta
    rw [integral_const_mul, inv_mul_cancel₀ hm.ne']

/-- M bounds the mass of the double ball divided by r^s. The last term
pays for the full integral bound when an amplitude is truncated to one. -/
def zetaThreshold (C M B : ℝ) : ℝ := max 1 (max C (max B (max M (B * M))))

theorem zetaThreshold_pos (C M B : ℝ) : 0 < zetaThreshold C M B :=
  lt_of_lt_of_le zero_lt_one (le_max_left _ _)

variable {M : ℝ} {ζ : Point d → ℝ}

private theorem ZetaBounds.recenter_core (hz : ZetaBounds δ μ U r s C ζ)
    (hr : 0 < r) (hW : zetaThreshold C M B ≤ W)
    (hmass : μ (closedBall δ U (2 * r)) ≤ ENNReal.ofReal (M * r ^ s))
    (ha : a ∈ Icc (0 : ℝ) 1) (hm : Measurable H)
    (hsupp : Function.support H ⊆ closedBall δ U (2 * r))
    (hsize : ∀ x, |H x| ≤ B * a)
    (hlip : ∀ x y, |H x - H y| ≤ B * a / r * gauge (δ x y))
    (hsmall : |∫ x, H x ∂μ| ≤ W * r ^ s * a ^ 2) :
    RecenterData δ μ U (closedBall δ U (2 * r)) s W r a (∫ x, H x ∂μ) H ζ := by
  simp only [zetaThreshold, max_le_iff] at hW
  obtain ⟨h1, hC, hB, hM, _⟩ := hW
  have hba := mul_le_mul_of_nonneg_right hB ha.1
  have hc := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hr.le (-s))
  refine ⟨⟨ha.1, ha.2.trans h1⟩, fun _ hx => hx, ?_, hm, hsupp,
    fun x => (hsize x).trans hba, ?_, rfl, hsmall, hz.measurable, hz.support,
    hz.nonneg, fun x => (hz.size x).trans hc, ?_, hz.integral⟩
  · exact hmass.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hM (Real.rpow_nonneg hr.le _)))
  · intro x y
    exact (hlip x y).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hba hr.le) (Real.sqrt_nonneg _))
  · intro x y
    exact (hz.lip x y).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hc hr.le) (Real.sqrt_nonneg _))

theorem ZetaBounds.recenterData (hz : ZetaBounds δ μ U r s C ζ)
    (hr : 0 < r) (hW : zetaThreshold C M B ≤ W)
    (hmass : μ (closedBall δ U (2 * r)) ≤ ENNReal.ofReal (M * r ^ s))
    (ha : a ∈ Icc (0 : ℝ) 1) (hm : Measurable H)
    (hsupp : Function.support H ⊆ closedBall δ U (2 * r))
    (hsize : ∀ x, |H x| ≤ B * a)
    (hlip : ∀ x y, |H x - H y| ≤ B * a / r * gauge (δ x y))
    (hsmall : |∫ x, H x ∂μ| ≤ B * r ^ s * a ^ 2) :
    RecenterData δ μ U (closedBall δ U (2 * r)) s W r a (∫ x, H x ∂μ) H ζ := by
  refine hz.recenter_core hr hW hmass ha hm hsupp hsize hlip (hsmall.trans ?_)
  simp only [zetaThreshold, max_le_iff] at hW
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hW.2.2.1 (Real.rpow_nonneg hr.le _)) (sq_nonneg _)

/-- If H is bounded independently of the amplitude, its integral is controlled
by the support mass when a is greater than one. -/
theorem ZetaBounds.recenterData_min (hz : ZetaBounds δ μ U r s C ζ)
    (hr : 0 < r) (hM : 0 ≤ M) (hB : 0 ≤ B) (hW : zetaThreshold C M B ≤ W)
    (hmass : μ (closedBall δ U (2 * r)) ≤ ENNReal.ofReal (M * r ^ s))
    (ha : 0 ≤ a) (hm : Measurable H)
    (hsupp : Function.support H ⊆ closedBall δ U (2 * r))
    (hsize : ∀ x, |H x| ≤ B * a)
    (hlip : ∀ x y, |H x - H y| ≤ B * a / r * gauge (δ x y))
    (hsmall : |∫ x, H x ∂μ| ≤ B * r ^ s * a ^ 2)
    (hsize' : ∀ x, |H x| ≤ B)
    (hlip' : ∀ x y, |H x - H y| ≤ B / r * gauge (δ x y)) :
    RecenterData δ μ U (closedBall δ U (2 * r)) s W r (min a 1) (∫ x, H x ∂μ) H ζ := by
  rcases le_total a 1 with h | h
  · rw [min_eq_left h]
    exact hz.recenterData hr hW hmass ⟨ha, h⟩ hm hsupp hsize hlip hsmall
  rw [min_eq_right h]
  refine hz.recenter_core hr hW hmass ⟨zero_le_one, le_rfl⟩ hm hsupp
    (by simpa only [mul_one] using hsize') (by simpa only [mul_one] using hlip') ?_
  have hz' : ∀ x ∉ closedBall δ U (2 * r), H x = 0 :=
    fun _ hx => Function.notMem_support.mp fun h' => hx (hsupp h')
  have hf := hmass.trans_lt ENNReal.ofReal_lt_top
  simp only [zetaThreshold, max_le_iff] at hW
  rw [one_pow, mul_one, ← setIntegral_eq_integral_of_forall_compl_eq_zero hz',
    ← Real.norm_eq_abs]
  calc
    _ ≤ B * μ.real (closedBall δ U (2 * r)) :=
      norm_setIntegral_le_of_norm_le_const hf (fun x _ => by simpa using hsize' x)
    _ ≤ B * (M * r ^ s) := mul_le_mul_of_nonneg_left
      (ENNReal.toReal_le_of_le_ofReal (by positivity) hmass) hB
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hW.2.2.2.2 (Real.rpow_nonneg hr.le _)

/-- A uniform threshold for the recentering data at every support center.
The all-radius upper growth constant is supplied by homogeneity. -/
theorem Homogeneous.exists_recenterData (hδ : Homogeneous δ)
    (tri : ∀ x y z, gauge (δ x z) ≤ gauge (δ x y) + gauge (δ y z))
    (hsym : ∀ x y, gauge (δ x y) = gauge (δ y x))
    (hs : 0 ≤ s) (hC : 0 < C) (B : ℝ) :
    ∃ W : ℝ, 0 < W ∧ ∀ W' ≥ W, ∀ μ : Measure (Point d), ADR δ s C μ →
      ∀ U ∈ μ.support, ∀ r : ℝ, 0 < r → Below δ μ r →
      ∀ a ∈ Icc (0 : ℝ) 1, ∀ H : Point d → ℝ, Measurable H →
      Function.support H ⊆ closedBall δ U (2 * r) →
      (∀ x, |H x| ≤ B * a) →
      (∀ x y, |H x - H y| ≤ B * a / r * gauge (δ x y)) →
      |∫ x, H x ∂μ| ≤ B * r ^ s * a ^ 2 →
      RecenterData δ μ U (closedBall δ U (2 * r)) s W' r a (∫ x, H x ∂μ) H
        (normalizedZeta δ μ U r) := by
  obtain ⟨A, _, hupper⟩ := hδ.upper_growth hs hC
  refine ⟨zetaThreshold C (A * 3 ^ s) B, zetaThreshold_pos _ _ _, ?_⟩
  intro W' hW μ hμ U hU r hr hD a ha H hm hsupp hsize hlip hsmall
  have hz := hμ.normalizedZeta_bounds hδ tri hsym (hupper μ hμ) hU hr hD
  exact hz.recenterData hr hW (zeta_closedBall_mass (hupper μ hμ) hU hr)
    ha hm hsupp hsize hlip hsmall

/-- The same threshold construction allows arbitrary amplitudes if the size and
Lipschitz bounds are also available with amplitude one. -/
theorem Homogeneous.exists_recenterData_min (hδ : Homogeneous δ)
    (tri : ∀ x y z, gauge (δ x z) ≤ gauge (δ x y) + gauge (δ y z))
    (hsym : ∀ x y, gauge (δ x y) = gauge (δ y x))
    (hs : 0 ≤ s) (hC : 0 < C) (hB : 0 ≤ B) :
    ∃ W : ℝ, 0 < W ∧ ∀ W' ≥ W, ∀ μ : Measure (Point d), ADR δ s C μ →
      ∀ U ∈ μ.support, ∀ r : ℝ, 0 < r → Below δ μ r →
      ∀ a : ℝ, 0 ≤ a → ∀ H : Point d → ℝ, Measurable H →
      Function.support H ⊆ closedBall δ U (2 * r) →
      (∀ x, |H x| ≤ B * a) →
      (∀ x y, |H x - H y| ≤ B * a / r * gauge (δ x y)) →
      |∫ x, H x ∂μ| ≤ B * r ^ s * a ^ 2 →
      (∀ x, |H x| ≤ B) →
      (∀ x y, |H x - H y| ≤ B / r * gauge (δ x y)) →
      RecenterData δ μ U (closedBall δ U (2 * r)) s W' r (min a 1) (∫ x, H x ∂μ) H
        (normalizedZeta δ μ U r) := by
  obtain ⟨A, hA, hupper⟩ := hδ.upper_growth hs hC
  refine ⟨zetaThreshold C (A * 3 ^ s) B, zetaThreshold_pos _ _ _, ?_⟩
  intro W' hW μ hμ U hU r hr hD a ha H hm hsupp hsize hlip hsmall hsize' hlip'
  have hz := hμ.normalizedZeta_bounds hδ tri hsym (hupper μ hμ) hU hr hD
  exact hz.recenterData_min hr (by positivity) hB hW (zeta_closedBall_mass (hupper μ hμ) hU hr)
    ha hm hsupp hsize hlip hsmall hsize' hlip'

end Parabolic
