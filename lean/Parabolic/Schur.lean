-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Growth
public import Parabolic.Symmetrize

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ : Measure (Point d)} {H : Point d × Point d → ℝ}
  {f : Point d → ℝ} {M : ℝ}

/-- Weighted Cauchy–Schwarz on a single row, allowing infinite integrals. -/
theorem schur_row_sq {k : Point d → ℝ} (hk : Measurable k)
    (hf : AEStronglyMeasurable f μ) :
    (∫⁻ y, ‖k y * f y‖ₑ ∂μ) ^ 2 ≤
      (∫⁻ y, ‖k y‖ₑ ∂μ) * ∫⁻ y, ‖k y‖ₑ * ‖f y‖ₑ ^ 2 ∂μ := by
  let g := fun y => Real.sqrt |k y|
  have hg : AEStronglyMeasurable g μ := hk.abs.sqrt.aestronglyMeasurable
  have hsq (y) : ‖g y‖ₑ ^ 2 = ‖k y‖ₑ := by
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs, abs_of_nonneg
      (show 0 ≤ g y from Real.sqrt_nonneg _), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
    exact congrArg ENNReal.ofReal (Real.sq_sqrt (abs_nonneg _))
  have hprod (y) : ‖k y * f y‖ₑ = ‖g y‖ₑ * ‖g y * f y‖ₑ := by
    rw [eNorm_mul, eNorm_mul, ← mul_assoc, ← sq, hsq]
  have h := pow_le_pow_left (lintegral_eNorm_mul_le_eLpNorm_two hg (hg.mul hf)) 2
  rw [mul_pow, eLpNorm_two_sq_eq_lintegral hg, eLpNorm_two_sq_eq_lintegral (hg.mul hf)] at h
  simp_rw [hprod]
  simpa only [Pi.mul_apply, eNorm_mul, mul_pow, hsq] using h

/-- Schur's test first bounds the absolute integral. This also controls rows on
which the Bochner integral could otherwise be zero by convention. -/
theorem schur_lintegral_sq [SigmaFinite μ] (hH : Measurable H)
    (hrow : ∀ᵐ x ∂μ, (∫⁻ y, ‖H (x,y)‖ₑ ∂μ) ≤ ENNReal.ofReal M)
    (hcol : ∀ᵐ y ∂μ, (∫⁻ x, ‖H (x,y)‖ₑ ∂μ) ≤ ENNReal.ofReal M)
    (hf : MemLp f 2 μ) :
    (∫⁻ x, (∫⁻ y, ‖H (x,y) * f y‖ₑ ∂μ) ^ 2 ∂μ) ≤
      (ENNReal.ofReal M * eLpNorm f 2 μ) ^ 2 := by
  have hm : AEMeasurable (fun z : Point d × Point d => ‖H z‖ₑ * ‖f z.2‖ₑ ^ 2) (μ.prod μ) :=
    hH.aestronglyMeasurable.eNorm.mul (hf.aestronglyMeasurable.comp_snd.eNorm.pow_const 2)
  have hswap : (∫⁻ x, ∫⁻ y, ‖H (x,y)‖ₑ * ‖f y‖ₑ ^ 2 ∂μ ∂μ) =
      ∫⁻ y, ∫⁻ x, ‖H (x,y)‖ₑ * ‖f y‖ₑ ^ 2 ∂μ ∂μ :=
    lintegral_lintegral_swap hm
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal M * (∫⁻ y, ‖H (x,y)‖ₑ * ‖f y‖ₑ ^ 2 ∂μ) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hrow] with x hx
      have hk : Measurable (fun y => H (x,y)) := hH.comp (measurable_const.prodMk measurable_id)
      exact (schur_row_sq hk hf.aestronglyMeasurable).trans (by gcongr)
    _ = ENNReal.ofReal M * (∫⁻ y, ∫⁻ x, ‖H (x,y)‖ₑ * ‖f y‖ₑ ^ 2 ∂μ ∂μ) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hswap]
    _ ≤ ENNReal.ofReal M * (∫⁻ y, ENNReal.ofReal M * ‖f y‖ₑ ^ 2 ∂μ) := by
      apply mul_le_mul_right
      apply lintegral_mono_ae
      filter_upwards [hcol] with y hy
      rw [lintegral_mul_const' (‖f y‖ₑ ^ 2) _ (ENNReal.pow_lt_top eNorm_lt_top).ne]
      gcongr
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_pow, sq (ENNReal.ofReal M),
        eLpNorm_two_sq_eq_lintegral hf.aestronglyMeasurable, mul_assoc]

/-- The real-kernel L² Schur test, stated with nonnegative integrals so that
the two hypotheses include absolute integrability of almost every section. -/
theorem schur [SigmaFinite μ] (hH : Measurable H)
    (hrow : ∀ᵐ x ∂μ, (∫⁻ y, ‖H (x,y)‖ₑ ∂μ) ≤ ENNReal.ofReal M)
    (hcol : ∀ᵐ y ∂μ, (∫⁻ x, ‖H (x,y)‖ₑ ∂μ) ≤ ENNReal.ofReal M)
    (hf : MemLp f 2 μ) :
    (∀ᵐ x ∂μ, Integrable (fun y => H (x,y) * f y) μ) ∧
    MemLp (fun x => ∫ y, H (x,y) * f y ∂μ) 2 μ ∧
    eLpNorm (fun x => ∫ y, H (x,y) * f y ∂μ) 2 μ ≤ ENNReal.ofReal M * eLpNorm f 2 μ := by
  have hm : AEStronglyMeasurable (fun z => H z * f z.2) (μ.prod μ) :=
    hH.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd
  have hsq := schur_lintegral_sq hH hrow hcol hf
  have hfin : ENNReal.ofReal M * eLpNorm f 2 μ < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top
  have hnorm : eLpNorm (fun x => ∫ y, H (x,y) * f y ∂μ) 2 μ ≤
      ENNReal.ofReal M * eLpNorm f 2 μ := by
    apply ennreal_le_of_sq_le_sq
    rw [eLpNorm_two_sq_eq_lintegral hm.integral_prod_right']
    exact le_trans (lintegral_mono fun x =>
      pow_le_pow_left (eNorm_integral_le_lintegral_eNorm _) 2) hsq
  refine ⟨?_,(memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr (hnorm.trans_lt hfin),hnorm⟩
  have hae := ae_lt_top' (hm.eNorm.lintegral_prod_right'.pow_const 2)
    (hsq.trans_lt (ENNReal.pow_lt_top hfin)).ne
  filter_upwards [hae] with x hx
  have hk : Measurable (fun y => H (x,y)) := hH.comp (measurable_const.prodMk measurable_id)
  refine ⟨hk.aestronglyMeasurable.mul hf.aestronglyMeasurable,hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  change (∫⁻ y, ‖H (x,y) * f y‖ₑ ∂μ) ^ 2 < ⊤ at hx
  by_contra ht
  rw [top_le_iff.mp (le_of_not_gt ht)] at hx
  simp [sq] at hx

/-- Bochner-integral form of Schur's test. The integrability clauses rule out
the convention assigning zero to the integral of a nonintegrable function. -/
theorem schur_of_integral [SigmaFinite μ] (hH : Measurable H)
    (hrow : ∀ᵐ x ∂μ, Integrable (fun y => H (x,y)) μ ∧ (∫ y, |H (x,y)| ∂μ) ≤ M)
    (hcol : ∀ᵐ y ∂μ, Integrable (fun x => H (x,y)) μ ∧ (∫ x, |H (x,y)| ∂μ) ≤ M)
    (hf : MemLp f 2 μ) :
    (∀ᵐ x ∂μ, Integrable (fun y => H (x,y) * f y) μ) ∧
    MemLp (fun x => ∫ y, H (x,y) * f y ∂μ) 2 μ ∧
    eLpNorm (fun x => ∫ y, H (x,y) * f y ∂μ) 2 μ ≤ ENNReal.ofReal M * eLpNorm f 2 μ := by
  refine schur hH ?_ ?_ hf
  · filter_upwards [hrow] with x hx
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hx.1]
    exact ENNReal.ofReal_le_ofReal hx.2
  · filter_upwards [hcol] with y hy
    rw [← ofReal_integral_norm_eq_lintegral_eNorm hy.1]
    exact ENNReal.ofReal_le_ofReal hy.2

variable {δ : Diff d} {s C : ℝ}

/-- Uniform Schur bound for one section of a kernel localized at scale r.
Only values on the support matter. Enlarging the open ball includes the entire
cutoff boundary, without assuming that spheres have measure zero. -/
theorem Homogeneous.schur_section_bound (hδ : Homogeneous δ)
    (hs : 0 < s) (hC : 0 < C) (L B : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ μ : Measure (Point d), ADR δ s C μ →
      ∀ r : ℝ, 0 < r → ∀ x ∈ μ.support, ∀ k : Point d → ℝ,
      (∀ y ∈ μ.support, L * r < gauge (δ x y) → k y = 0) →
      (∀ y ∈ μ.support, gauge (δ x y) ≤ L * r → |k y| ≤ B * r ^ (-s)) →
      (∫⁻ y, ‖k y‖ₑ ∂μ) ≤ ENNReal.ofReal M := by
  obtain ⟨A,hA,hgrowth⟩ := hδ.upper_growth hs.le hC
  let D := |L| + 1
  let K := max 1 B
  have hD : 0 < D := by unfold D; positivity
  have hK : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨K * (A * D ^ s),by positivity,?_⟩
  intro μ hμ r hr x hx k hout hin
  have hlarge : L * r < D * r :=
    mul_lt_mul_of_pos_right ((le_abs_self L).trans_lt (lt_add_one _)) hr
  have ho : IsOpen (ball δ x (D * r)) :=
    isOpen_Iio.preimage (continuous_gauge.comp
      (hδ.continuous.comp (continuous_const.prodMk continuous_id)))
  have hpos : 0 ≤ K * r ^ (-s) := by positivity
  calc
    _ ≤ ∫⁻ y, (ball δ x (D * r)).indicator
        (fun _ => ENNReal.ofReal (K * r ^ (-s))) y ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [Measure.support_mem_ae (μ := μ)] with y hy
      by_cases hxy : gauge (δ x y) ≤ L * r
      · have hm : y ∈ ball δ x (D * r) := hxy.trans_lt hlarge
        rw [indicator_of_mem hm, Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal ((hin y hy hxy).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr.le _)))
      · rw [hout y hy (lt_of_not_ge hxy), eNorm_zero]
        exact zero_le
    _ = ENNReal.ofReal (K * r ^ (-s)) * μ (ball δ x (D * r)) := by
      rw [lintegral_indicator ho.measurableSet, setLIntegral_const]
    _ ≤ ENNReal.ofReal (K * r ^ (-s)) * ENNReal.ofReal (A * (D * r) ^ s) :=
      mul_le_mul_right (hgrowth μ hμ x hx _ (mul_pos hD hr)) _
    _ = ENNReal.ofReal (K * (A * D ^ s)) := by
      rw [← ENNReal.ofReal_mul hpos, Real.mul_rpow hD.le hr.le,
        show K * r ^ (-s) * (A * (D ^ s * r ^ s)) =
          K * (A * D ^ s) * (r ^ (-s) * r ^ s) by ring,
        ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, mul_one]

/-- Uniform L² control for localized errors. The constant is chosen before the
measure, scale and kernel. The kernel need not be symmetric. -/
theorem Homogeneous.schur_on_support (hδ : Homogeneous δ)
    (hsym : ∀ x y, gauge (δ x y) = gauge (δ y x))
    (hs : 0 < s) (hC : 0 < C) (L B : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ μ : Measure (Point d), ADR δ s C μ →
      ∀ r : ℝ, 0 < r → ∀ H : Point d × Point d → ℝ, Measurable H →
      (∀ x ∈ μ.support, ∀ y ∈ μ.support, L * r < gauge (δ x y) → H (x,y) = 0) →
      (∀ x ∈ μ.support, ∀ y ∈ μ.support, gauge (δ x y) ≤ L * r →
        |H (x,y)| ≤ B * r ^ (-s)) →
      ∀ f : Point d → ℝ, MemLp f 2 μ →
        (∀ᵐ x ∂μ, Integrable (fun y => H (x,y) * f y) μ) ∧
        MemLp (fun x => ∫ y, H (x,y) * f y ∂μ) 2 μ ∧
        eLpNorm (fun x => ∫ y, H (x,y) * f y ∂μ) 2 μ ≤ ENNReal.ofReal M * eLpNorm f 2 μ := by
  obtain ⟨M,hM,hsec⟩ := hδ.schur_section_bound hs hC L B
  refine ⟨M,hM,?_⟩
  intro μ hμ r hr H hH hout hin f hf
  have : SigmaFinite μ := hμ.sigmaFinite
  refine Parabolic.schur hH ?_ ?_ hf
  · filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
    exact hsec μ hμ r hr x hx (fun y => H (x,y)) (hout x hx) (hin x hx)
  · filter_upwards [Measure.support_mem_ae (μ := μ)] with y hy
    refine hsec μ hμ r hr y hy (fun x => H (x,y)) ?_ ?_
    · intro x hx hxy
      exact hout x hx y hy (by rwa [hsym x y])
    · intro x hx hxy
      exact hin x hx y hy (by rwa [hsym x y])

/-- The pointwise cutoff and size hypotheses suffice, uniformly over all ADR
measures and positive scales. -/
theorem Homogeneous.schur (hδ : Homogeneous δ)
    (hsym : ∀ x y, gauge (δ x y) = gauge (δ y x))
    (hs : 0 < s) (hC : 0 < C) (L B : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ μ : Measure (Point d), ADR δ s C μ →
      ∀ r : ℝ, 0 < r → ∀ H : Point d × Point d → ℝ, Measurable H →
      (∀ x y, L * r < gauge (δ x y) → H (x,y) = 0) →
      (∀ x y, |H (x,y)| ≤ B * r ^ (-s)) →
      ∀ f : Point d → ℝ, MemLp f 2 μ →
        (∀ᵐ x ∂μ, Integrable (fun y => H (x,y) * f y) μ) ∧
        MemLp (fun x => ∫ y, H (x,y) * f y ∂μ) 2 μ ∧
        eLpNorm (fun x => ∫ y, H (x,y) * f y ∂μ) 2 μ ≤ ENNReal.ofReal M * eLpNorm f 2 μ := by
  obtain ⟨M,hM,hbound⟩ := hδ.schur_on_support hsym hs hC L B
  refine ⟨M,hM,?_⟩
  intro μ hμ r hr H hH hout hsize
  exact hbound μ hμ r hr H hH (fun x _ y _ => hout x y) (fun x _ y _ _ => hsize x y)

/-- The two endpoint errors of a sharp truncation may overlap. A sum of the
two size bounds suffices, with no relation required between the two scales. -/
theorem Homogeneous.schur_two_scales (hδ : Homogeneous δ)
    (hsym : ∀ x y, gauge (δ x y) = gauge (δ y x))
    (hs : 0 < s) (hC : 0 < C) (L B : ℝ) :
    ∃ M : ℝ, 0 < M ∧ ∀ μ : Measure (Point d), ADR δ s C μ →
      ∀ a b : ℝ, 0 < a → 0 < b → ∀ H : Point d × Point d → ℝ, Measurable H →
      (∀ x ∈ μ.support, ∀ y ∈ μ.support, |H (x,y)| ≤
        (if gauge (δ x y) ≤ L * a then B * a ^ (-s) else 0) +
        (if gauge (δ x y) ≤ L * b then B * b ^ (-s) else 0)) →
      ∀ f : Point d → ℝ, MemLp f 2 μ →
        (∀ᵐ x ∂μ, Integrable (fun y => H (x,y) * f y) μ) ∧
        MemLp (fun x => ∫ y, H (x,y) * f y ∂μ) 2 μ ∧
        eLpNorm (fun x => ∫ y, H (x,y) * f y ∂μ) 2 μ ≤ ENNReal.ofReal M * eLpNorm f 2 μ := by
  obtain ⟨M,hM,hsec⟩ := hδ.schur_section_bound hs hC L |B|
  refine ⟨M + M,add_pos hM hM,?_⟩
  intro μ hμ a b ha hb H hH hsize f hf
  have : SigmaFinite μ := hμ.sigmaFinite
  let g := fun (x : Point d) (r : ℝ) (y : Point d) =>
    if gauge (δ x y) ≤ L * r then B * r ^ (-s) else 0
  have hsum (x : Point d) (hx : x ∈ μ.support) (k : Point d → ℝ)
      (hk : ∀ y ∈ μ.support, |k y| ≤ g x a y + g x b y) :
      (∫⁻ y, ‖k y‖ₑ ∂μ) ≤ ENNReal.ofReal (M + M) := by
    have hbd (r : ℝ) (hr : 0 < r) : (∫⁻ y, ‖g x r y‖ₑ ∂μ) ≤ ENNReal.ofReal M := by
      apply hsec μ hμ r hr x hx
      · intro y _ hy
        exact ite_eq_right (not_le.mpr hy)
      · intro y _ hy
        simp only [g, ite_eq_left hy, abs_mul, abs_of_nonneg (Real.rpow_nonneg hr.le (-s)), le_refl]
    have hc : Continuous (fun y => gauge (δ x y)) :=
      continuous_gauge.comp (hδ.continuous.comp (continuous_const.prodMk continuous_id))
    have hm : Measurable (g x a) := Measurable.ite
      (measurableSet_le hc.measurable measurable_const) measurable_const measurable_const
    calc
      _ ≤ ∫⁻ y, ‖g x a y‖ₑ + ‖g x b y‖ₑ ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [Measure.support_mem_ae (μ := μ)] with y hy
        refine le_trans ?_ (eNorm_add_le (g x a y) (g x b y))
        rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
        exact ENNReal.ofReal_le_ofReal ((hk y hy).trans (le_abs_self _))
      _ ≤ _ := by
        rw [lintegral_add_left' hm.aestronglyMeasurable.eNorm, ENNReal.ofReal_add hM.le hM.le]
        exact add_le_add (hbd a ha) (hbd b hb)
  refine Parabolic.schur hH ?_ ?_ hf
  · filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
    exact hsum x hx (fun y => H (x,y)) (hsize x hx)
  · filter_upwards [Measure.support_mem_ae (μ := μ)] with y hy
    refine hsum y hy (fun x => H (x,y)) ?_
    intro x hx
    simpa only [g, hsym y x] using hsize x hx y hy

end Parabolic
