-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeightCutoff
public import Parabolic.Zeta
public import Parabolic.Poincare

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d : ℕ} {s G L M h : ℝ} {μ : Measure (Point d)} {g : Point d → ℝ}

/-- For a symmetric kernel vanishing when both endpoints are outside U,
the two endpoint contributions cancel the factor one half in the energy. -/
theorem heatEnergy_univ_le_of_row [SFinite μ] {U : Set (Point d)} {D : ℝ≥0∞}
    (hU : MeasurableSet U) (hg : Measurable g) (hsupp : Function.support g ⊆ U)
    (hrow : ∀ p, (∫⁻ q, ENNReal.ofReal ((g p - g q)^2 * heat s (par p q)) ∂μ) ≤ D) :
    heatEnergy μ s univ g ≤ D * μ U := by
  let E := fun z : Point d × Point d => ENNReal.ofReal ((g z.1 - g z.2)^2 * heat s (par z.1 z.2))
  let H := (Prod.fst ⁻¹' U).indicator E
  have hE : Measurable E :=
    ((((hg.comp measurable_fst).sub (hg.comp measurable_snd)).pow_const (2 : ℕ)).mul
      ((measurable_heat s).comp measurable_uncurry_par)).ennreal_ofReal
  have hH : Measurable H := hE.indicator (measurable_fst hU)
  have he (p q : Point d) : E (p,q) = E (q,p) := by
    simp only [E]
    rw [sub_sq_comm (g p), ← par_neg p q, heat_neg]
  have hz (p : Point d) (hp : p ∉ U) : g p = 0 :=
    Function.notMem_support.mp fun h => hp (hsupp h)
  have hle (z : Point d × Point d) : E z ≤ H z + H z.swap := by
    rcases z with ⟨p,q⟩
    by_cases hp : p ∈ U
    · have hmem : (p,q) ∈ Prod.fst ⁻¹' U := hp
      exact (indicator_of_mem hmem E).symm.le.trans le_self_add
    by_cases hq : q ∈ U
    · have hmem : (q,p) ∈ Prod.fst ⁻¹' U := hq
      exact (he p q).le.trans ((indicator_of_mem hmem E).symm.le.trans le_add_self)
    simp [E, hz p hp, hz q hq]
  have hb : (∫⁻ z, H z ∂μ.prod μ) ≤ D * μ U := by
    rw [lintegral_prod H hH.aemeasurable, ← lintegral_indicator_const hU]
    refine lintegral_mono fun p => ?_
    by_cases hp : p ∈ U
    · simpa only [H, indicator, mem_preimage, hp, ↓reduceIte, E] using hrow p
    · simp [H, indicator, hp]
  rw [heatEnergy, Measure.restrict_univ, ENNReal.div_le_iff' (by norm_num) (by norm_num)]
  refine (lintegral_prod E hE.aemeasurable).symm.le.trans ((lintegral_mono hle).trans ?_)
  rw [lintegral_add_left hH, lintegral_prod_swap H, two_mul]
  exact add_le_add hb hb

/-- Row estimate for signed bounded tests, using the normalized cutoff
(g + M)/(2M) at radius 2M/L. -/
theorem test_energy_row (d : ℕ) (hs : 0 < s) (hG : 0 < G) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure (Point d),
      (∀ x r, 0 < r → μ (ball par x r) ≤ ENNReal.ofReal (G * r^s)) →
      ∀ (g : Point d → ℝ) (L M : ℝ), 0 < L → 0 < M → (∀ p, |g p| ≤ M) →
      (∀ p q, |g p - g q| ≤ L * gauge (par p q)) →
      ∀ p, (∫⁻ q, ENNReal.ofReal ((g p - g q)^2 * heat s (par p q)) ∂μ) ≤
        ENNReal.ofReal (2*C*M*L) := by
  obtain ⟨C, hC, hc⟩ := height_cutoff_energy d hs hG
  refine ⟨C, hC, ?_⟩
  intro μ hgrowth g L M hL hM hg hlip
  let χ := fun p => (g p + M) / (2*M)
  have h2 : 0 < 2*M := by positivity
  have hχ (p) : χ p ∈ Icc (0:ℝ) 1 := by
    obtain ⟨hl, hu⟩ := abs_le.mp (hg p)
    exact ⟨div_nonneg (by linarith) h2.le, (div_le_one h2).mpr (by linarith)⟩
  have he (p q) : χ p - χ q = (g p - g q) / (2*M) := by
    unfold χ
    rw [← sub_div, add_sub_add_right_eq_sub]
  have hl (p q) : |χ p - χ q| ≤ gauge (par p q) / (2*M/L) := by
    rw [he, abs_div, abs_of_pos h2, div_div_eq_mul_div, mul_comm (gauge _)]
    exact div_le_div_of_nonneg_right (hlip p q) h2.le
  intro p
  have hscale (q) : ENNReal.ofReal ((g p - g q)^2 * heat s (par p q)) =
      ENNReal.ofReal ((2*M)^2) * ENNReal.ofReal ((χ p - χ q)^2 * heat s (par p q)) := by
    rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_assoc, ← mul_pow, he, mul_div_cancel₀ _ h2.ne']
  simp_rw [hscale]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_of_nonneg_left (hc μ hgrowth (2*M/L) (by positivity) χ hχ hl p)
    zero_le).trans_eq ?_
  rw [← ENNReal.ofReal_mul (sq_nonneg _)]
  apply congrArg ENNReal.ofReal
  field_simp

/-- Full-space energy of a bounded Lipschitz test supported in the h-ball.
The constant is fixed before the measure and the test. -/
theorem test_energy (d : ℕ) (hs : 0 < s) (hG : 0 < G) (hL : 0 < L)
    (hM : 0 < M) (hh : 0 < h) :
    ∃ K : ℝ, 0 < K ∧ ∀ μ : Measure (Point d), μ.Regular →
      (∀ x r, 0 < r → μ (ball par x r) ≤ ENNReal.ofReal (G * r^s)) →
      ∀ g : Point d → ℝ, Continuous g → Function.support g ⊆ ball par 0 h →
      (∀ p, |g p| ≤ M) → (∀ p q, |g p - g q| ≤ L * gauge (par p q)) →
      heatEnergy μ s univ g ≤ ENNReal.ofReal K := by
  obtain ⟨C, hC, hrow⟩ := test_energy_row d hs hG
  refine ⟨2*C*M*L * (G*h^s), by positivity, ?_⟩
  intro μ hμ hgrowth g hc hsupp hg hlip
  have hU : MeasurableSet (ball par (0 : Point d) h) :=
    measurableSet_annulus measurableSet_Iio _
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 2*C*M*L)]
  exact (heatEnergy_univ_le_of_row hU hc.measurable hsupp
    (hrow μ hgrowth g L M hL hM hg hlip)).trans
      (mul_le_mul_of_nonneg_left (hgrowth 0 h hh) zero_le)

/-- The support and size bounds alone control the L² norm. -/
theorem test_eLpNorm (hG : 0 < G) (hM : 0 < M) (hh : 0 < h)
    (hgrowth : ∀ x r, 0 < r → μ (ball par x r) ≤ ENNReal.ofReal (G * r^s))
    (hc : Continuous g) (hsupp : Function.support g ⊆ ball par 0 h)
    (hg : ∀ p, |g p| ≤ M) :
    eLpNorm g 2 μ ≤ ENNReal.ofReal (M * Real.sqrt (G * h^s)) := by
  have hU : MeasurableSet (ball par (0 : Point d) h) :=
    measurableSet_annulus measurableSet_Iio _
  apply ennreal_le_of_sq_le_sq
  rw [eLpNorm_two_sq_eq_lintegral hc.aestronglyMeasurable, ← ENNReal.ofReal_pow (by positivity),
    mul_pow, Real.sq_sqrt (by positivity), ENNReal.ofReal_mul (sq_nonneg _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hgrowth 0 h hh) zero_le)
  rw [← lintegral_indicator_const hU]
  refine lintegral_mono fun p => ?_
  by_cases hp : p ∈ ball par 0 h
  · rw [indicator_of_mem hp, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (abs_nonneg _) (hg p) 2)
  · have hz : g p = 0 := Function.notMem_support.mp fun h => hp (hsupp h)
    simp [hz]

/-- A common positive bound for the two quantities, uniform in μ and g. -/
theorem test_energy_and_eLpNorm (d : ℕ) (hs : 0 < s) (hG : 0 < G) (hL : 0 < L)
    (hM : 0 < M) (hh : 0 < h) :
    ∃ K : ℝ, 0 < K ∧ ∀ μ : Measure (Point d), μ.Regular →
      (∀ x r, 0 < r → μ (ball par x r) ≤ ENNReal.ofReal (G * r^s)) →
      ∀ g : Point d → ℝ, Continuous g → Function.support g ⊆ ball par 0 h →
      (∀ p, |g p| ≤ M) → (∀ p q, |g p - g q| ≤ L * gauge (par p q)) →
      heatEnergy μ s univ g ≤ ENNReal.ofReal K ∧ eLpNorm g 2 μ ≤ ENNReal.ofReal K := by
  obtain ⟨K, hK, he⟩ := test_energy d hs hG hL hM hh
  refine ⟨max K (M * Real.sqrt (G * h^s)), lt_max_of_lt_left hK, ?_⟩
  intro μ hμ hgrowth g hc hsupp hg hlip
  exact ⟨(he μ hμ hgrowth g hc hsupp hg hlip).trans (ENNReal.ofReal_le_ofReal (le_max_left _ _)),
    (test_eLpNorm hG hM hh hgrowth hc hsupp hg).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))⟩

end Parabolic
