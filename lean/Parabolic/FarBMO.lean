-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Radial
public import Parabolic.Inputs.Published
public import Parabolic.Sharp
public import Parabolic.WBP
public import Parabolic.Growth

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Parabolic
variable {d : ℕ} {δ : Diff d} {μ : Measure (Point d)} {K : Point d → ℝ}
  {s A B L R : ℝ}

/-- Local L¹ test with the right input supported in the doubled ball. -/
def LocalOne (δ : Diff d) (μ : Measure (Point d)) (K : Point d → ℝ) (L : ℝ) : Prop :=
  ∀ x ∈ μ.support, ∀ R : ℝ, 0 < R →
    let F := fun p => ∫ q in ball δ x (2*R), K (δ p q) ∂μ
    IntegrableOn F (ball δ x R) μ ∧
    (∫ p in ball δ x R, |F p| ∂μ) ≤ L * μ.real (ball δ x R)

theorem far_part_estimate (hδ : Homogeneous δ) (hs : 0 < s) (hA : 0 < A) (hB : 0 < B)
    (hg : ∀ x r, 0 < r → μ (ball δ x r) ≤ ENNReal.ofReal (A * r ^ s))
    (hK : Inputs.StandardKernel δ s B K)
    (hint : ∀ p, Integrable (fun q => K (δ p q)) μ)
    (x p : Point d) (hR : 0 < R) (hp : p ∈ ball δ x R) :
    |(∫ q in (ball δ x (2*R))ᶜ, K (δ p q) ∂μ) -
      ∫ q in (ball δ x (2*R))ᶜ, K (δ x q) ∂μ| ≤ B * A * 2^s * (1-1/2)⁻¹ := by
  let D := (ball δ x (2*R))ᶜ
  let ρ := fun y => gauge (δ x y)
  let f := D.indicator (fun q => K (δ x q) - K (δ p q))
  have hm : Measurable ρ := measurable_gauge.comp
    (hδ.continuous.measurable.comp (measurable_const.prodMk measurable_id))
  have hD : MeasurableSet D := (measurableSet_lt hm measurable_const).compl
  have hu : (∫⁻ y, ‖f y‖ₑ ∂μ) ≤ ENNReal.ofReal (B * A * 2^s * (1-1/2)⁻¹) := by
    apply far_integral hs hR hA hB hm (hg x)
    · intro y hy
      have hmem : y ∈ D := by_contra fun hn => hy (indicator_of_notMem hn _)
      have : 2*R ≤ ρ y := le_of_not_gt hmem
      linarith
    · intro y hy
      by_cases h : y ∈ D
      · have hh : 2 * R ≤ ρ y := le_of_not_gt h
        have hp' : gauge (δ x p) < R := hp
        rw [show f y = _ from indicator_of_mem h (fun q => K (δ x q) - K (δ p q)), ← Real.norm_eq_abs]
        exact (hK.2 x y p (hR.trans_le hy) (hp'.le.trans (by change R ≤ ρ y / 2; linarith))).2.1.trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp'.le hB.le)
            (Real.rpow_nonneg (hR.trans_le hy).le _))
      · rw [show f y = 0 from indicator_of_notMem h _, abs_zero]
        exact mul_nonneg (by positivity) (Real.rpow_nonneg (hR.trans_le hy).le _)
  rw [abs_sub_comm, ← integral_sub (hint x).integrableOn (hint p).integrableOn,
    ← integral_indicator hD, ← Real.norm_eq_abs]
  exact le_trans (norm_integral_le_lintegral_norm _) (by
    have hl := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
    rw [ENNReal.toReal_ofReal (by norm_num; positivity)] at hl
    simpa only [Real.eNorm_eq_ofReal_abs, Real.norm_eq_abs, f] using hl)

theorem LocalOne.meanOsc [SigmaFinite μ] (h : LocalOne δ μ K L)
    (hδ : Homogeneous δ) (hs : 0 < s) (hA : 0 < A) (hB : 0 < B)
    (hg : ∀ x r, 0 < r → μ (ball δ x r) ≤ ENNReal.ofReal (A * r ^ s))
    (hK : Inputs.StandardKernel δ s B K)
    (hint : ∀ p, Integrable (fun q => K (δ p q)) μ) :
    MeanOsc δ μ (fun p => ∫ q, K (δ p q) ∂μ) (L + B * A * 2^s * (1-1/2)⁻¹) := by
  intro x hx R hR
  let F := fun p => ∫ q in ball δ x (2*R), K (δ p q) ∂μ
  let G := fun p => ∫ q in (ball δ x (2*R))ᶜ, K (δ p q) ∂μ
  let J := fun p => (∫ q, K (δ p q) ∂μ) - G x
  let D := B * A * 2^s * (1-1/2)⁻¹
  have hball (r : ℝ) : MeasurableSet (ball δ x r) :=
    measurableSet_gauge_mem hδ.continuous.measurable measurableSet_Iio x
  obtain ⟨hi,hest⟩ := h x hx R hR
  have hfin := (hg x R hR).trans_lt ENNReal.ofReal_lt_top
  have hiD : IntegrableOn (fun _ => D) (ball δ x R) μ := integrableOn_const hfin.ne
  have hcomp (p) (hp : p ∈ ball δ x R) : |J p| ≤ |F p| + D := by
    have he : J p = F p + (G p - G x) := by
      rw [← add_sub_assoc]
      exact congrArg (· - G x) (integral_add_compl (hball (2*R)) (hint p)).symm
    rw [he]
    exact (abs_add_le _ _).trans (add_le_add le_rfl
      (far_part_estimate hδ hs hA hB hg hK hint x p hR hp))
  have hm : AEStronglyMeasurable J (μ.restrict (ball δ x R)) := by
    have ht : StronglyMeasurable (fun z : Point d × Point d => K (δ z.1 z.2)) :=
      (hK.1.comp hδ.continuous.measurable).stronglyMeasurable
    exact (ht.integral_prod_right'.sub stronglyMeasurable_const).aestronglyMeasurable
  have hJ : IntegrableOn J (ball δ x R) μ := by
    refine (hi.abs.add hiD).mono' hm ?_
    filter_upwards [ae_restrict_mem (hball R)] with p hp
    exact (Real.norm_eq_abs _).trans_le (hcomp p hp)
  refine ⟨G x,hJ,?_⟩
  refine (setIntegral_mono_on hJ.abs (hi.abs.add hiD) (hball R) hcomp).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add hi.abs hiD, setIntegral_const, smul_eq_mul, add_mul, mul_comm _ D]
  exact add_le_add hest le_rfl

end Parabolic
