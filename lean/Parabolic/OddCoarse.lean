-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddGrid
public import Parabolic.OddRecenter

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Classical
noncomputable section
namespace Parabolic.Odd

variable {d k : ℕ} {μ : Measure (Point d)} {p : Point d}
  {s A B C R r : ℝ} {N : ℕ} {a b : ℤ}

/-- The coarsest projection has L¹ cost at most the sum of the absolute
coefficients, since each normalized cutoff is nonnegative of mass one. -/
theorem coarse_l1 (hs : 0 < s) (_hA : 0 < A) (_hB : 0 < B) (hC : 0 < C)
    (_hR : 0 < R) (hab : a < b)
    (G : LocalGrid μ k s A B N p R (Finset.Ico a b))
    (hμ : ADR par s C μ) (m : Point d → ℝ) :
    Integrable (fun x => ∑ U ∈ G.J a,
      m U * normalizedZeta par μ U (dyadicRadius a) x) μ ∧
    (∫ x in ball par p (R / 16),
      |∑ U ∈ G.J a, m U * normalizedZeta par μ U (dyadicRadius a) x| ∂μ) ≤
      ∑ U ∈ G.J a, |m U| := by
  have ha : a ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨le_rfl, hab⟩
  obtain ⟨_, _, hupper⟩ := (par_homogeneous (d := d)).upper_growth hs.le hC
  let ζ := fun U => normalizedZeta par μ U (dyadicRadius a)
  have hz (U) (hU : U ∈ G.J a) :
      ZetaBounds par μ U (dyadicRadius a) s C (ζ U) :=
    hμ.normalizedZeta_bounds par_homogeneous par_triangle gauge_par_comm
      (hupper μ hμ) (G.centers a ha U hU).1 (dyadic_pos a) (G.below_one ha)
  have hi (U) (hU : U ∈ G.J a) : Integrable (ζ U) μ :=
    Integrable.of_integral_ne_zero ((hz U hU).integral.trans_ne one_ne_zero)
  have hF : Integrable (fun x => ∑ U ∈ G.J a, m U * ζ U x) μ :=
    integrable_finsetSum (G.J a) fun U hU => (hi U hU).const_mul (m U)
  have ht (U) (hU : U ∈ G.J a) : Integrable (fun x => |m U| * ζ U x) μ :=
    (hi U hU).const_mul |m U|
  have hP : Integrable (fun x => ∑ U ∈ G.J a, |m U| * ζ U x) μ :=
    integrable_finsetSum (G.J a) ht
  refine ⟨hF, ?_⟩
  calc
    _ ≤ ∫ x, |∑ U ∈ G.J a, m U * ζ U x| ∂μ :=
      setIntegral_le_integral hF.abs (Eventually.of_forall fun _ => abs_nonneg _)
    _ ≤ ∫ x, ∑ U ∈ G.J a, |m U| * ζ U x ∂μ := by
      refine integral_mono hF.abs hP fun x => ?_
      refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun U hU => ?_
      rw [abs_mul, abs_of_nonneg ((hz U hU).nonneg x)]
    _ = ∑ U ∈ G.J a, |m U| := by
      rw [integral_finsetSum (G.J a) ht]
      refine Finset.sum_congr rfl fun U hU => ?_
      rw [integral_const_mul, (hz U hU).integral, mul_one]

/-- Combine three local L¹ estimates through an almost everywhere decomposition. -/
theorem l1_three {f g h F : Point d → ℝ} {X Y Z : ℝ}
    (hf : IntegrableOn f (ball par p r) μ)
    (hg : IntegrableOn g (ball par p r) μ)
    (hh : IntegrableOn h (ball par p r) μ)
    (hf₁ : (∫ x in ball par p r, |f x| ∂μ) ≤ X)
    (hg₁ : (∫ x in ball par p r, |g x| ∂μ) ≤ Y)
    (hh₁ : (∫ x in ball par p r, |h x| ∂μ) ≤ Z)
    (heq : F =ᵐ[μ.restrict (ball par p r)] (fun x => f x + g x + h x)) :
    IntegrableOn F (ball par p r) μ ∧
      (∫ x in ball par p r, |F x| ∂μ) ≤ X + Y + Z := by
  unfold IntegrableOn at hf hg hh
  have hsum : Integrable (fun x => f x + g x + h x)
      (μ.restrict (ball par p r)) := (hf.add hg).add hh
  have hF : Integrable F (μ.restrict (ball par p r)) := hsum.congr heq.symm
  have hfg : Integrable (fun x => |f x| + |g x|)
      (μ.restrict (ball par p r)) := hf.abs.add hg.abs
  refine ⟨hF, ?_⟩
  calc
    _ ≤ ∫ x in ball par p r, |f x| + |g x| + |h x| ∂μ := by
      refine integral_mono_ae hF.abs (hfg.add hh.abs) ?_
      filter_upwards [heq] with x hx
      change |F x| ≤ |f x| + |g x| + |h x|
      rw [hx]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = (∫ x in ball par p r, |f x| ∂μ) +
        (∫ x in ball par p r, |g x| ∂μ) +
        (∫ x in ball par p r, |h x| ∂μ) := by
      rw [integral_add hfg hh.abs, integral_add hf.abs hg.abs]
    _ ≤ X + Y + Z := add_le_add (add_le_add hf₁ hg₁) hh₁

/-- Transfer a local L¹ estimate across a uniformly bounded error on the support. -/
theorem l1_transfer {f g : Point d → ℝ} {M P : ℝ}
    (hf : Measurable f) (_hg : Measurable g)
    (hgi : IntegrableOn g (ball par p r) μ)
    (herr : ∀ x ∈ μ.support, |f x - g x| ≤ M)
    (hmass : μ.real (ball par p r) ≤ P)
    (hfin : μ (ball par p r) < ∞) (hM : 0 ≤ M) :
    IntegrableOn f (ball par p r) μ ∧
      (∫ x in ball par p r, |f x| ∂μ) ≤
        (∫ x in ball par p r, |g x| ∂μ) + M * P := by
  unfold IntegrableOn at hgi
  have hc : Integrable (fun _ => M) (μ.restrict (ball par p r)) :=
    integrableOn_const hfin.ne
  have hmaj : Integrable (fun x => |g x| + M) (μ.restrict (ball par p r)) :=
    hgi.abs.add hc
  have hpoint : ∀ᵐ x ∂μ.restrict (ball par p r), |f x| ≤ |g x| + M := by
    filter_upwards [ae_restrict_of_ae (Measure.support_mem_ae (μ := μ))] with x hx
    calc
      |f x| = |f x - g x + g x| := by rw [sub_add_cancel]
      _ ≤ |f x - g x| + |g x| := abs_add_le _ _
      _ ≤ M + |g x| := add_le_add (herr x hx) le_rfl
      _ = |g x| + M := add_comm _ _
  have hfi : Integrable f (μ.restrict (ball par p r)) := by
    refine hmaj.mono' hf.aestronglyMeasurable ?_
    simpa only [Real.norm_eq_abs] using hpoint
  refine ⟨hfi, ?_⟩
  calc
    _ ≤ ∫ x in ball par p r, |g x| + M ∂μ :=
      integral_mono_ae hfi.abs hmaj hpoint
    _ = (∫ x in ball par p r, |g x| ∂μ) + M * μ.real (ball par p r) := by
      rw [integral_add hgi.abs hc, setIntegral_const, smul_eq_mul,
        mul_comm (μ.real (ball par p r)) M]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left hmass hM)

end Parabolic.Odd
