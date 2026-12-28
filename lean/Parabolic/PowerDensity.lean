-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Definitions

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {σ : Measure ℝ} {f : ℝ → ℝ} {U : Set ℝ} {C θ M ε b r : ℝ}

private theorem power_density_on_set (hε : 0 < ε) (hb : 0 < b)
    (hf : ∀ t, 0 ≤ f t)
    (hdom : ∀ S : Set ℝ, (∫⁻ t in S, ENNReal.ofReal (f t)) ≤ σ S)
    (hU : MeasurableSet U) (hu : ∀ t ∈ U, f t ≤ b) :
    (∫⁻ t in U, ‖f t‖ₑ ^ (1 + ε)) ≤ ENNReal.ofReal (b ^ ε) * σ U := by
  calc
    _ ≤ ∫⁻ t in U, ENNReal.ofReal (b ^ ε) * ENNReal.ofReal (f t) := by
      refine setLIntegral_mono' hU fun t ht => ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf t),
        ENNReal.ofReal_rpow_of_nonneg (hf t) (by positivity : 0 ≤ 1 + ε),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ b ^ ε)]
      apply ENNReal.ofReal_le_ofReal
      rcases (hf t).eq_or_lt with hz | hp
      · rw [← hz, Real.zero_rpow (by positivity : (1 : ℝ) + ε ≠ 0), mul_zero]
      rw [Real.rpow_add hp, Real.rpow_one, mul_comm (f t)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hp.le (hu t ht) hε.le) hp.le
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_of_nonneg_left (hdom U) zero_le

private theorem power_density_shell (hC : 0 < C) (hθ : 0 < θ)
    (hM : 0 < M) (hε : 0 < ε) (hr : 0 < r)
    (hf : ∀ t, 0 ≤ f t)
    (hdom : ∀ S : Set ℝ, (∫⁻ t in S, ENNReal.ofReal (f t)) ≤ σ S)
    (hmass : σ univ ≤ ENNReal.ofReal M)
    (hpow : ∀ S : Set ℝ, MeasurableSet S →
      σ S ≤ ENNReal.ofReal C * (volume S) ^ θ)
    (hU : MeasurableSet U) (hu : ∀ t ∈ U, r ≤ f t ∧ f t < 2 * r) :
    (∫⁻ t in U, ‖f t‖ₑ ^ (1 + ε)) ≤
      ENNReal.ofReal (2 ^ ε * (C * M ^ θ) * r ^ (ε - θ)) := by
  have hvol : volume U ≤ ENNReal.ofReal (M / r) := by
    rw [ENNReal.ofReal_div_of_pos hr,
      ENNReal.le_div_iff_mul_le (.inl (ENNReal.ofReal_pos.mpr hr).ne')
        (.inl ENNReal.ofReal_ne_top), mul_comm]
    calc
      _ = ∫⁻ _t in U, ENNReal.ofReal r := by rw [setLIntegral_const]
      _ ≤ ∫⁻ t in U, ENNReal.ofReal (f t) := by
        refine setLIntegral_mono' hU fun t ht => ?_
        exact ENNReal.ofReal_le_ofReal (hu t ht).1
      _ ≤ σ U := hdom U
      _ ≤ ENNReal.ofReal M := (measure_mono (subset_univ U)).trans hmass
  have hs : σ U ≤ ENNReal.ofReal (C * (M / r) ^ θ) := by
    refine (hpow U hU).trans ?_
    rw [ENNReal.ofReal_mul hC.le,
      ← ENNReal.ofReal_rpow_of_nonneg (div_pos hM hr).le hθ.le]
    exact mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hvol hθ.le) zero_le
  calc
    _ ≤ ENNReal.ofReal ((2 * r) ^ ε) * σ U :=
      power_density_on_set hε (mul_pos zero_lt_two hr) hf hdom hU
        (fun t ht => (hu t ht).2.le)
    _ ≤ ENNReal.ofReal ((2 * r) ^ ε) * ENNReal.ofReal (C * (M / r) ^ θ) :=
      mul_le_mul_of_nonneg_left hs zero_le
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow zero_le_two hr.le,
        Real.div_rpow hM.le hr.le, Real.rpow_sub hr]
      apply congrArg ENNReal.ofReal
      simp only [div_eq_mul_inv]
      ring

theorem power_density (hC : 0 < C) (hθ : 0 < θ) (hM : 0 < M) :
    ∃ ε D : ℝ, 0 < ε ∧ 0 < D ∧
      ∀ σ : Measure ℝ, σ univ ≤ ENNReal.ofReal M →
      (∀ U : Set ℝ, MeasurableSet U →
        σ U ≤ ENNReal.ofReal C * (volume U) ^ θ) →
      σ ≪ (volume : Measure ℝ) ∧
        eLpNorm (fun t => (σ.rnDeriv volume t).toReal)
          (ENNReal.ofReal (1 + ε)) volume ≤ ENNReal.ofReal D := by
  let ε := θ / 2
  have hε : 0 < ε := by unfold ε; positivity
  have hneg : ε - θ < 0 := by unfold ε; linarith
  let q := (2 : ℝ) ^ (ε - θ)
  have hq : 0 < q := by unfold q; positivity
  have hq' : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hneg
  have hq₁ : 0 < 1 - q := sub_pos.mpr hq'
  let A := (2 : ℝ) ^ ε * (C * M ^ θ)
  have hA : 0 < A := by unfold A; positivity
  let K := M + A * (1 - q)⁻¹
  have hK : 0 < K := by unfold K; positivity
  have hp : 0 < 1 + ε := by positivity
  have hsum : (∑' n : ℕ, ENNReal.ofReal (A * q ^ n)) =
      ENNReal.ofReal (A * (1 - q)⁻¹) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      ((summable_geometric_of_lt_one hq.le hq').mul_left A),
      tsum_mul_left, tsum_geometric_of_lt_one hq.le hq']
  refine ⟨ε, K ^ (1 + ε)⁻¹, hε, by positivity, ?_⟩
  intro σ hmass hpow
  constructor
  · intro U hU
    refine measure_mono_null (subset_toMeasurable volume U) ?_
    have hb := hpow _ (measurableSet_toMeasurable volume U)
    rw [measure_toMeasurable, hU, ENNReal.zero_rpow_of_pos hθ, mul_zero] at hb
    exact le_antisymm hb zero_le
  let : IsFiniteMeasure σ := ⟨hmass.trans_lt ENNReal.ofReal_lt_top⟩
  let f := fun t : ℝ => (σ.rnDeriv volume t).toReal
  have hf : Measurable f := (Measure.measurable_rnDeriv σ volume).ennreal_toReal
  have hf₀ (t : ℝ) : 0 ≤ f t := ENNReal.toReal_nonneg
  have hdom (S : Set ℝ) : (∫⁻ t in S, ENNReal.ofReal (f t)) ≤ σ S := by
    calc
      _ ≤ ∫⁻ t in S, σ.rnDeriv volume t :=
        lintegral_mono fun _ => ENNReal.ofReal_toReal_le
      _ ≤ σ S := Measure.setLIntegral_rnDeriv_le S
  let L := {t : ℝ | f t < 1}
  have hL : MeasurableSet L := measurableSet_lt hf measurable_const
  let U := fun n : ℕ => {t : ℝ | (2 : ℝ) ^ n ≤ f t ∧ f t < 2 * (2 : ℝ) ^ n}
  have hU (n : ℕ) : MeasurableSet (U n) :=
    (measurableSet_le measurable_const hf).inter (measurableSet_lt hf measurable_const)
  have hcover : Lᶜ ⊆ ⋃ n, U n := by
    intro t ht
    change ¬ f t < 1 at ht
    obtain ⟨n, hn, hn'⟩ := exists_nat_pow_near (le_of_not_gt ht)
      (by norm_num : (1 : ℝ) < 2)
    rw [pow_succ, mul_comm] at hn'
    exact mem_iUnion.mpr ⟨n, hn, hn'⟩
  have hlow : (∫⁻ t in L, ‖f t‖ₑ ^ (1 + ε)) ≤ ENNReal.ofReal M := by
    have hl := power_density_on_set hε zero_lt_one hf₀ hdom hL
      (fun _ ht => le_of_lt ht)
    rw [Real.one_rpow, ENNReal.ofReal_one, one_mul] at hl
    exact hl.trans ((measure_mono (subset_univ L)).trans hmass)
  have hhigh : (∫⁻ t in Lᶜ, ‖f t‖ₑ ^ (1 + ε)) ≤
      ENNReal.ofReal (A * (1 - q)⁻¹) := by
    rw [← hsum]
    refine (lintegral_mono_set hcover).trans ?_
    refine (lintegral_iUnion_le U _).trans (tsum_le_tsum fun n => ?_)
    have hn := power_density_shell hC hθ hM hε
      (by positivity : 0 < (2 : ℝ) ^ n) hf₀ hdom hmass hpow (hU n) (fun _ ht => ht)
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm (n : ℝ), Real.rpow_mul_natCast (by norm_num)] at hn
    exact hn
  have hi : (∫⁻ t, ‖f t‖ₑ ^ (1 + ε)) ≤ ENNReal.ofReal K := by
    unfold K
    rw [← lintegral_add_compl _ hL,
      ENNReal.ofReal_add hM.le (mul_pos hA (inv_pos.mpr hq₁)).le]
    exact add_le_add hlow hhigh
  have hfm : AEStronglyMeasurable f volume := hf.aestronglyMeasurable
  change eLpNorm f (ENNReal.ofReal (1 + ε)) volume ≤ _
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top hfm, ENNReal.toReal_ofReal hp.le]
  simpa only [one_div, ENNReal.ofReal_rpow_of_pos hK] using
    ENNReal.rpow_le_rpow hi (inv_pos.mpr hp).le

end Parabolic
