-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Poincare
public import Parabolic.Radial
public import Parabolic.CZKernel
public import Parabolic.HeatSmooth
public import Parabolic.HeightCutoff

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Parabolic
namespace HeightNear

variable {d : ℕ} {s A B L η : ℝ} {μ : Measure (Point d)}

private theorem heat_nonneg (s : ℝ) (z : Point d) : 0 ≤ heat s z := by
  unfold heat
  split <;> positivity

/-- The two powers of distance from the squared Lipschitz increment
leave a positive radial gain of one. -/
theorem row_bound (hs : 0 < s) (hA : 0 < A) (hB : 0 < B)
    (hsize : ∀ z : Point d, 0 < gauge z → |heat s z| ≤ B * gauge z ^ (-s - 1))
    (hgrowth : ∀ p r, 0 < r → μ (ball par p r) ≤ ENNReal.ofReal (A * r ^ s))
    (hL : 0 < L) (hη : 0 < η) (p : Point d) :
    (∫⁻ q in ball par p η, ENNReal.ofReal ((L * gauge (par p q))^2 * heat s (par p q)) ∂μ) ≤
      ENNReal.ofReal ((B * 2^s * A * 2^s * 2) * L^2 * η) := by
  let D := ball par p η
  let F := D.indicator (fun q => (L * gauge (par p q))^2 * heat s (par p q))
  have hm : Measurable (fun q => gauge (par p q)) :=
    measurable_gauge.comp (continuous_const.sub continuous_id).measurable
  have hD : MeasurableSet D := measurableSet_lt hm measurable_const
  have hsup (q) (hq : F q ≠ 0) : 0 < gauge (par p q) ∧ gauge (par p q) ≤ η := by
    have hqD : q ∈ D := by
      by_contra hn
      exact hq (indicator_of_notMem hn _)
    refine ⟨lt_of_le_of_ne (gauge_nonneg _) ?_, (show gauge (par p q) < η from hqD).le⟩
    intro he
    exact hq (by simp [F, indicator_of_mem hqD, ← he])
  have hest (q) (hq : 0 < gauge (par p q)) (_ : gauge (par p q) ≤ η) :
      |F q| ≤ B * L^2 * η * (gauge (par p q) / η)^(1:ℝ) * gauge (par p q)^(-s) := by
    by_cases hqD : q ∈ D
    · rw [show F q = _ from indicator_of_mem hqD _, abs_mul, abs_of_nonneg (sq_nonneg _)]
      refine (mul_le_mul_of_nonneg_left (hsize _ hq) (sq_nonneg _)).trans_eq ?_
      rw [Real.rpow_sub_one hq.ne', Real.rpow_one]
      field_simp
    · rw [show F q = 0 from indicator_of_notMem hqD _, abs_zero]
      positivity
  have hi := near_integral hs hη hA (show 0 < B * L^2 * η by positivity) one_pos
    hm (hgrowth p) hsup hest
  rw [← lintegral_indicator hD]
  refine le_trans (b := ∫⁻ q, ‖F q‖ₑ ∂μ) ?_ (hi.trans_eq ?_)
  · refine lintegral_mono fun q => ?_
    by_cases hq : q ∈ D
    · rw [indicator_of_mem hq, show F q = _ from indicator_of_mem hq _]
      exact ofReal_le_eNorm_real _
    rw [indicator_of_notMem hq]
    exact zero_le
  · rw [Real.rpow_one]
    congr 1
    ring

/-- Weighted Cauchy–Schwarz for nonnegative integrals, with no finiteness
assumption on either energy. -/
theorem weighted_cs {X : Type} [MeasurableSpace X] (ν : Measure X)
    {u v w : X → ℝ} (hu : Measurable u) (hv : Measurable v) (hw : Measurable w)
    (hpos : ∀ x, 0 ≤ w x) :
    (∫⁻ x, ENNReal.ofReal (|u x * v x| * w x) ∂ν)^2 ≤
      (∫⁻ x, ENNReal.ofReal ((u x)^2 * w x) ∂ν) *
      (∫⁻ x, ENNReal.ofReal ((v x)^2 * w x) ∂ν) := by
  have hs (f : X → ℝ) (x : X) :
      ‖f x * Real.sqrt (w x)‖ₑ ^ 2 = ENNReal.ofReal ((f x)^2 * w x) := by
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs,
      mul_pow, Real.sq_sqrt (hpos _)]
  have hp (x : X) : ‖u x * Real.sqrt (w x)‖ₑ * ‖v x * Real.sqrt (w x)‖ₑ =
      ENNReal.ofReal (|u x * v x| * w x) := by
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul, mul_mul_mul_comm, ← sq,
      Real.sq_sqrt (hpos _), abs_mul, abs_of_nonneg (hpos _)]
  have h₁ := (hu.mul hw.sqrt).aestronglyMeasurable (μ := ν)
  have h₂ := (hv.mul hw.sqrt).aestronglyMeasurable (μ := ν)
  have h := pow_le_pow_left (lintegral_eNorm_mul_le_eLpNorm_two h₁ h₂) 2
  rw [mul_pow, eLpNorm_two_sq_eq_lintegral h₁, eLpNorm_two_sq_eq_lintegral h₂] at h
  simpa only [Pi.mul_apply, hp, hs] using h

private def pairs (d : ℕ) (η : ℝ) : Set (Point d × Point d) :=
  {z | gauge (par z.1 z.2) < η}

/-- Tonelli on the product of the two ball restrictions with an additional
strict cut on the separation. -/
private theorem pairs_integral [SFinite μ] (U : Set (Point d)) (η : ℝ)
    {F : Point d × Point d → ℝ≥0∞} (hF : Measurable F) :
    (∫⁻ z in pairs d η, F z ∂(μ.restrict U).prod (μ.restrict U)) =
      ∫⁻ p in U, ∫⁻ q in U ∩ ball par p η, F (p,q) ∂μ ∂μ := by
  have hm : MeasurableSet (pairs d η) := measurableSet_annulusPair measurableSet_Iio
  rw [← lintegral_indicator hm, lintegral_prod _ (hF.indicator hm).aemeasurable]
  refine lintegral_congr_ae (Eventually.of_forall fun p => ?_)
  have hb : MeasurableSet (ball par p η) := measurableSet_annulus measurableSet_Iio p
  have he := lintegral_indicator (μ := μ.restrict U) (f := fun q => F (p,q)) hb
  rw [Measure.restrict_restrict hb, inter_comm] at he
  exact he

/-- The first factor is geometric. In the second one we discard the cut
on the separation and recover twice the energy on U. -/
theorem near_cs [SFinite μ] (U : Set (Point d)) (s η : ℝ) (g v : Point d → ℝ)
    (hlip : ∀ p q, |g p - g q| ≤ L * gauge (par p q)) (hv : Measurable v) :
    (∫⁻ p in U, ∫⁻ q in U ∩ ball par p η,
      ENNReal.ofReal (|(v p - v q) * (g p - g q)| * heat s (par p q)) ∂μ ∂μ)^2 ≤
      (∫⁻ p in U, ∫⁻ q in U ∩ ball par p η,
        ENNReal.ofReal ((L * gauge (par p q))^2 * heat s (par p q)) ∂μ ∂μ) *
      (2 * heatEnergy μ s U v) := by
  let u := fun z : Point d × Point d => L * gauge (par z.1 z.2)
  let f := fun z : Point d × Point d => v z.1 - v z.2
  let w := fun z : Point d × Point d => heat s (par z.1 z.2)
  have hu : Measurable u := measurable_const.mul (measurable_gauge.comp measurable_uncurry_par)
  have hf : Measurable f := (hv.comp measurable_fst).sub (hv.comp measurable_snd)
  have hw : Measurable w := (measurable_heat s).comp measurable_uncurry_par
  have hp : Measurable (fun z => ENNReal.ofReal (|u z * f z| * w z)) :=
    ((hu.mul hf).abs.mul hw).ennreal_ofReal
  have hsq (t : Point d × Point d → ℝ) (ht : Measurable t) :
      Measurable (fun z => ENNReal.ofReal ((t z)^2 * w z)) :=
    ((ht.pow_const (2 : ℕ)).mul hw).ennreal_ofReal
  have h := weighted_cs (((μ.restrict U).prod (μ.restrict U)).restrict (pairs d η))
    hu hf hw (fun _ => heat_nonneg _ _)
  rw [pairs_integral U η hp, pairs_integral U η (hsq u hu), pairs_integral U η (hsq f hf)] at h
  refine le_trans (pow_le_pow_left ?_ 2) (h.trans ?_)
  · refine lintegral_mono fun p => lintegral_mono fun q => ENNReal.ofReal_le_ofReal ?_
    have hl := hlip p q
    change |(v p - v q) * (g p - g q)| * heat s (par p q) ≤
      |L * gauge (par p q) * (v p - v q)| * heat s (par p q)
    rw [abs_mul, abs_mul, abs_of_nonneg ((abs_nonneg _).trans hl), mul_comm |v p - v q|]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl (abs_nonneg _))
      (heat_nonneg _ _)
  · unfold heatEnergy
    rw [ENNReal.mul_div_cancel (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)]
    exact mul_le_mul_of_nonneg_left (lintegral_mono fun _ =>
      lintegral_mono_set inter_subset_left) zero_le

end HeightNear

/-- Uniform near-diagonal bound for the Section 5.3 bilinear pairing.
The radius η may be arbitrarily large compared with the outer radius R.
The energy is allowed to be infinite. -/
theorem height_near {d : ℕ} {s A : ℝ} (hs : 0 < s) (hA : 0 < A) :
    ∃ C : ℝ, 0 < C ∧ ∀ μ : Measure (Point d), μ.Regular →
      (∀ p r, 0 < r → μ (ball par p r) ≤ ENNReal.ofReal (A * r^s)) →
      ∀ (g : Point d → ℝ) (L : ℝ), 0 < L →
        (∀ p q, |g p - g q| ≤ L * gauge (par p q)) →
      ∀ η R : ℝ, 0 < η → 0 < R → ∀ v : Point d → ℝ, Measurable v →
      (∫⁻ p in ball par 0 R, ∫⁻ q in ball par 0 R ∩ ball par p η,
        ENNReal.ofReal (|(v p - v q) * (g p - g q)| * heat s (par p q)) ∂μ ∂μ)^2 ≤
        ENNReal.ofReal (C * L^2 * η * R^s) * heatEnergy μ s (ball par 0 R) v := by
  obtain ⟨B, hB, hsize⟩ := heat_par_size d s
  let K := B * 2^s * A * 2^s * 2
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K * A * 2, by positivity, ?_⟩
  intro μ hμ hgrowth g L hL hlip η R hη hR v hv
  let U := ball par (0 : Point d) R
  have hgeom : (∫⁻ p in U, ∫⁻ q in U ∩ ball par p η,
      ENNReal.ofReal ((L * gauge (par p q))^2 * heat s (par p q)) ∂μ ∂μ) ≤
      ENNReal.ofReal (K * L^2 * η) * ENNReal.ofReal (A * R^s) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hgrowth 0 R hR) zero_le)
    rw [← setLIntegral_const]
    refine lintegral_mono fun p => ?_
    exact (lintegral_mono_set inter_subset_right).trans
      (HeightNear.row_bound hs hA hB hsize hgrowth hL hη p)
  refine (HeightNear.near_cs (μ := μ) U s η g v hlip hv).trans
    ((mul_le_mul_of_nonneg_right hgeom zero_le).trans_eq ?_)
  have he : ENNReal.ofReal (K * L^2 * η) * ENNReal.ofReal (A * R^s) * 2 =
      ENNReal.ofReal (K * A * 2 * L^2 * η * R^s) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_ofNat,
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [← mul_assoc, he]

end Parabolic
