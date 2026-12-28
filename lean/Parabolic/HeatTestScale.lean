-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Normalize
public import Parabolic.MovingLimit
public import Parabolic.AnnularScale
public import Parabolic.Poincare
public import Parabolic.PairTail

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d : ℕ} {r L : ℝ} {g : Point d → ℝ}

theorem measurableEmbedding_normalizeMap_par (x : Point d) (hr : 0 < r) :
    MeasurableEmbedding (normalizeMap par x r) :=
  (par_homogeneous.normalizeHomeomorph par_invertibleTranslations x hr).toMeasurableEquiv.measurableEmbedding

/-- Integral of a normalized test in the original coordinates. -/
theorem integral_normalizeMeasure_par (μ : Measure (Point d)) (s : ℝ) (x : Point d)
    (hr : 0 < r) (hg : Continuous g) :
    (∫ p, g p ∂normalizeMeasure par s μ x r) =
      r ^ (-s) * (∫ p, g (normalizeMap par x r p) ∂μ) :=
  par_homogeneous.integral_normalizeMeasure hr s μ x hg

/-- The spatial and temporal changes of variables are already included in
the pushforward. Only the scalar mass normalization affects the L² norm. -/
theorem eLpNorm_comp_normalizeMap (μ : Measure (Point d)) (s : ℝ) (x : Point d)
    (hr : 0 < r) (g : Point d → ℝ) :
    eLpNorm (g ∘ normalizeMap par x r) 2 μ =
      ENNReal.ofReal (r ^ (s / 2)) * eLpNorm g 2 (normalizeMeasure par s μ x r) := by
  have hc := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr (-s))).ne'
  rw [normalizeMeasure, Annular.eLpNorm_smul_map (measurableEmbedding_normalizeMap_par x hr) hc,
    ← mul_assoc, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
    ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hr (-s)),
    ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_mul hr.le, ← Real.rpow_add hr,
    show s / 2 + -s * (2 : ℝ)⁻¹ = 0 by ring, Real.rpow_zero, ENNReal.ofReal_one, one_mul]

theorem support_comp_normalizeMap (x : Point d) (hr : 0 < r)
    (hs : Function.support g ⊆ ball par 0 L) :
    Function.support (g ∘ normalizeMap par x r) ⊆ ball par x (L * r) := by
  have he := par_homogeneous.preimage_ball_normalizeMap hr x x L
  rw [par_homogeneous.normalizeMap_center, mul_comm r L] at he
  rw [← he]
  exact fun _ hp => hs hp

theorem tsupport_comp_normalizeMap (x : Point d) (hr : 0 < r)
    (hs : tsupport g ⊆ ball par 0 L) :
    tsupport (g ∘ normalizeMap par x r) ⊆ ball par x (L * r) := by
  have he := par_homogeneous.preimage_ball_normalizeMap hr x x L
  rw [par_homogeneous.normalizeMap_center, mul_comm r L] at he
  rw [← he]
  exact (tsupport_comp_subset_preimage g (par_homogeneous.continuous_normalizeMap x r)).trans
    (preimage_mono hs)

theorem lip_comp_normalizeMap (x : Point d) (hr : 0 < r)
    (hlip : ∀ p q, |g p - g q| ≤ L * gauge (par p q)) :
    ∀ p q, |(g ∘ normalizeMap par x r) p - (g ∘ normalizeMap par x r) q| ≤
      L / r * gauge (par p q) := by
  intro p q
  refine (hlip _ _).trans_eq ?_
  rw [par_homogeneous.gauge_normalizeMap hr, div_eq_mul_inv, mul_assoc]

theorem heat_par_normalizeMap (s : ℝ) (x : Point d) (hr : 0 < r) (p q : Point d) :
    heat s (par (normalizeMap par x r p) (normalizeMap par x r q)) =
      r ^ (s + 1) * heat s (par p q) := by
  rw [normalizeMap, normalizeMap, par_homogeneous.dilate, par_homogeneous.translate,
    heat_scale s (inv_pos.mpr hr), Real.inv_rpow hr.le, Real.rpow_neg hr.le, inv_inv]

/-- Pull back each integration variable separately. The homeomorphism
gives the change of variables even for arbitrary lower integrands. -/
private theorem heat_test_double_pullback (μ : Measure (Point d)) (s : ℝ)
    (x : Point d) (hr : 0 < r) (U : Set (Point d)) (F : Point d → Point d → ℝ≥0∞) :
    let ν := normalizeMeasure par s μ x r
    let N := normalizeMap par x r
    (∫⁻ p in U, ∫⁻ q in U, F p q ∂ν ∂ν) =
      ENNReal.ofReal (r ^ (-s)) * (ENNReal.ofReal (r ^ (-s)) *
        ∫⁻ p in N ⁻¹' U, ∫⁻ q in N ⁻¹' U, F (N p) (N q) ∂μ ∂μ) := by
  intro ν N
  have hN : MeasurableEmbedding N := measurableEmbedding_normalizeMap_par x hr
  have hmap (f : Point d → ℝ≥0∞) :
      (∫⁻ p in U, f p ∂ν) = ENNReal.ofReal (r ^ (-s)) * ∫⁻ p in N ⁻¹' U, f (N p) ∂μ := by
    change (∫⁻ p in U, f p ∂(ENNReal.ofReal (r ^ (-s)) • μ.map N)) = _
    rw [setLIntegral_smul_measure, smul_eq_mul, hN.restrict_map, hN.lintegral_map]
  rw [hmap]
  simp_rw [hmap]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- The two factors of normalized mass and the factor from the heat kernel
give the same energy scaling on any region, including at infinite energy. -/
theorem heatEnergy_preimage_normalizeMap (μ : Measure (Point d)) (s : ℝ) (x : Point d)
    (hr : 0 < r) (U : Set (Point d)) (g : Point d → ℝ) :
    heatEnergy μ s (normalizeMap par x r ⁻¹' U) (g ∘ normalizeMap par x r) =
      ENNReal.ofReal (r ^ (s - 1)) * heatEnergy (normalizeMeasure par s μ x r) s U g := by
  let N := normalizeMap par x r
  let F := fun p q => ENNReal.ofReal ((g p - g q) ^ 2 * heat s (par p q))
  let E := fun p q => ENNReal.ofReal ((g (N p) - g (N q)) ^ 2 * heat s (par p q))
  have he (p q : Point d) : F (N p) (N q) = ENNReal.ofReal (r ^ (s + 1)) * E p q := by
    unfold F E N
    rw [heat_par_normalizeMap s x hr, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
      mul_left_comm]
  have hcancel : ENNReal.ofReal (r ^ (s - 1)) * ENNReal.ofReal (r ^ (-s)) *
      ENNReal.ofReal (r ^ (-s)) * ENNReal.ofReal (r ^ (s + 1)) = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_add hr, ← Real.rpow_add hr,
      ← Real.rpow_add hr, show s - 1 + -s + -s + (s + 1) = 0 by ring, Real.rpow_zero,
      ENNReal.ofReal_one]
  let ν := normalizeMeasure par s μ x r
  change (∫⁻ p in N ⁻¹' U, ∫⁻ q in N ⁻¹' U, E p q ∂μ ∂μ) / 2 =
    ENNReal.ofReal (r ^ (s - 1)) * ((∫⁻ p in U, ∫⁻ q in U, F p q ∂ν ∂ν) / 2)
  have ht : (∫⁻ p in U, ∫⁻ q in U, F p q ∂ν ∂ν) =
      ENNReal.ofReal (r ^ (-s)) * (ENNReal.ofReal (r ^ (-s)) *
        ∫⁻ p in N ⁻¹' U, ∫⁻ q in N ⁻¹' U, F (N p) (N q) ∂μ ∂μ) :=
    heat_test_double_pullback μ s x hr U F
  rw [ht]
  simp_rw [he, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp only [div_eq_mul_inv, ← mul_assoc, hcancel, one_mul]

theorem heatEnergy_comp_normalizeMap (μ : Measure (Point d)) (s : ℝ) (x : Point d)
    (hr : 0 < r) (g : Point d → ℝ) :
    heatEnergy μ s univ (g ∘ normalizeMap par x r) =
      ENNReal.ofReal (r ^ (s - 1)) * heatEnergy (normalizeMeasure par s μ x r) s univ g := by
  simpa only [preimage_univ] using heatEnergy_preimage_normalizeMap μ s x hr univ g

end Parabolic
