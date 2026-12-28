-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.BetaScale
public import Parabolic.BetaControl
public import Parabolic.HeightTelescope

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {s M σ δ R r : ℝ} {d k n : ℕ} {μ : Measure (Point d)} {p : Point d}

/-- Comparing moments on nested balls costs a power of the radius ratio.
The remaining half power accounts for the growth of the ancestor beta square. -/
theorem betaSq_normalized_of_ancestor (hs : 0 < s) (hσ : 0 < σ) (hr : 0 < r)
    (hR : 0 < R) {y : Point d} {t : ℝ} (ht : 0 < t) (htR : t ≤ 2*R/σ)
    (hsub : ball par p (r*R) ⊆ ball par y (r*t))
    (hβ : betaSq par μ s k y (r*t) ≤ ENNReal.ofReal (M^2 * δ^2 * t^(1/2 : ℝ))) :
    betaSq par (normalizeMeasure par s μ p r) s k 0 R ≤
      ENNReal.ofReal (((2/σ)^(s+2) * M^2 * (2/σ)^(1/2 : ℝ)) * δ^2 * R^(1/2 : ℝ)) := by
  have he := betaSq_normalizeMeasure (s := s) μ k hr p p hR
  rw [par_homogeneous.normalizeMap_center] at he
  have ht' : t ≤ 2/σ * R := by rwa [div_mul_eq_mul_div]
  have hratio : r*t / (r*R) ≤ 2/σ := by
    rw [mul_div_mul_left _ _ hr.ne', div_le_iff₀ hR]
    exact ht'
  have hpow := Real.rpow_le_rpow (by positivity) hratio (show 0 ≤ s+2 by positivity)
  have hhalf := Real.rpow_le_rpow ht.le ht' (show (0:ℝ) ≤ 1/2 by norm_num)
  rw [Real.mul_rpow (by positivity : 0 ≤ 2/σ) hR.le] at hhalf
  rw [he]
  refine (betaSq_le_of_ball_subset μ s k (mul_pos hr hR) (mul_pos hr ht) hsub).trans
    ((mul_le_mul_of_nonneg_left hβ zero_le).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ (2/σ)^(s+2) * (M^2 * δ^2 * ((2/σ)^(1/2 : ℝ) * R^(1/2 : ℝ))) :=
      mul_le_mul hpow (mul_le_mul_of_nonneg_left hhalf (by positivity))
        (by positivity) (by positivity)
    _ = _ := by ring

/-- Section 5.3 growth in normalized coordinates. The constant is chosen
before the dimensions, the measure and all spatial and scale data. -/
theorem dominant_growth (hs : 0 < s) (hM : 1 < M) (hσ : 0 < σ) (_hσ₁ : σ < 1) :
    ∃ A : ℝ, 0 < A ∧ ∀ (d k : ℕ) (μ : Measure (Point d)) (p : Point d) (r δ : ℝ),
      0 < r → 0 < δ → δ ≤ 1/4 → ∀ R : ℝ, 1 ≤ R → R ≤ 4*(δ⁻¹)^2 →
      (∃ (y : Point d) (t : ℝ), 2*R ≤ t ∧ t ≤ 2*R/σ ∧
        ball par p (r*R) ⊆ ball par y (r*t) ∧
        betaSq par μ s k y (r*t) ≤ ENNReal.ofReal (M^2 * δ^2 * t^(1/2 : ℝ))) →
      betaSq par (normalizeMeasure par s μ p r) s k 0 R ≤
        ENNReal.ofReal (A * δ^2 * R^(1/2 : ℝ)) := by
  have hm := zero_lt_one.trans hM
  refine ⟨(2/σ)^(s+2) * M^2 * (2/σ)^(1/2 : ℝ), by positivity, ?_⟩
  rintro d k μ p r δ hr _ _ R hR _ ⟨y, t, hl, hu, hsub, hβ⟩
  have hR' := zero_lt_one.trans_le hR
  exact betaSq_normalized_of_ancestor hs hσ hr hR' (lt_of_lt_of_le (by positivity) hl) hu hsub hβ

/-- Dominance at the top guarantees enough dyadic generations to reach
the ceiling of 2R throughout the full range R ≤ 4δ⁻². -/
theorem dominant_dyadic_depth (hM : 1 < M) (hδ : 0 < δ) (hδ₁ : δ ≤ 1/4)
    (htop : M * ((2:ℝ)^n)^(-1/4 : ℝ) ≤ δ) (hR : 1 ≤ R) (hRδ : R ≤ 4*(δ⁻¹)^2) :
    ∃ i : ℕ, i ≤ n ∧ 2*R ≤ (2:ℝ)^i ∧ (2:ℝ)^i ≤ 4*R := by
  have hpow : ((2:ℝ)^n)^(-1/4 : ℝ) ≤ δ :=
    (le_mul_of_one_le_left (by positivity) hM.le).trans htop
  rw [show (-1/4 : ℝ) = -(1/4 : ℝ) by ring, Real.rpow_neg (by positivity)] at hpow
  have hinv : δ⁻¹ ≤ ((2:ℝ)^n)^(1/4 : ℝ) := by
    simpa only [inv_inv] using inv_anti₀ (by positivity) hpow
  have hfour : (δ⁻¹)^4 ≤ (2:ℝ)^n := by
    refine (pow_le_pow_left₀ (by positivity) hinv 4).trans_eq ?_
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have h16 : 16 ≤ (δ⁻¹)^2 := by
    have h4 : 4 ≤ δ⁻¹ := by simpa using inv_anti₀ hδ hδ₁
    exact (show (16 : ℝ) = 4^2 by norm_num).trans_le (pow_le_pow_left₀ (by norm_num) h4 2)
  obtain ⟨i, hlo, hhi⟩ := exists_dyadic_ceiling (R := 2*R) (by linarith)
  have hi : (2:ℝ)^i ≤ 4*R := by linarith only [hhi]
  refine ⟨i, ?_, hlo, hi⟩
  apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp
  calc
    _ ≤ 4*R := hi
    _ ≤ 16 * (δ⁻¹)^2 := by linarith only [hRδ]
    _ ≤ (δ⁻¹)^2 * (δ⁻¹)^2 := mul_le_mul_of_nonneg_right h16 (sq_nonneg _)
    _ = (δ⁻¹)^4 := by ring
    _ ≤ _ := hfour

/-- Select an actual ancestor with its given center, scale and beta bound. -/
theorem exists_dyadic_ancestor (hM : 1 < M) (hr : 0 < r) (hδ : 0 < δ) (hδ₁ : δ ≤ 1/4)
    (htop : M * ((2:ℝ)^n)^(-1/4 : ℝ) ≤ δ) (y : ℕ → Point d)
    (hy : ∀ i ≤ n, gauge (par (y i) p) ≤ r * (2:ℝ)^i / 2)
    (hβ : ∀ i ≤ n, betaSq par μ s k (y i) (r * (2:ℝ)^i) ≤
      ENNReal.ofReal (M^2 * δ^2 * ((2:ℝ)^i)^(1/2 : ℝ)))
    (hR : 1 ≤ R) (hRδ : R ≤ 4*(δ⁻¹)^2) :
    ∃ i ≤ n, 2*R ≤ (2:ℝ)^i ∧ (2:ℝ)^i ≤ 4*R ∧
      ball par p (r*R) ⊆ ball par (y i) (r * (2:ℝ)^i) ∧
      betaSq par μ s k (y i) (r * (2:ℝ)^i) ≤
        ENNReal.ofReal (M^2 * δ^2 * ((2:ℝ)^i)^(1/2 : ℝ)) := by
  obtain ⟨i, hi, hlo, hhi⟩ := dominant_dyadic_depth hM hδ hδ₁ htop hR hRδ
  refine ⟨i, hi, hlo, hhi, ?_, hβ i hi⟩
  intro q hq
  have hq' : gauge (par p q) < r*R := hq
  exact (par_triangle (y i) p q).trans_lt (by
    linarith only [hy i hi, mul_le_mul_of_nonneg_left hlo hr.le, hq'])

/-- The dyadic chain supplies all required ancestors with σ = 1/2.
The same A works simultaneously for every radius in the prescribed range. -/
theorem dyadic_dominant_growth (hs : 0 < s) (hM : 1 < M) :
    ∃ A : ℝ, 0 < A ∧ ∀ (d k : ℕ) (μ : Measure (Point d)) (p : Point d) (r δ : ℝ)
      (n : ℕ) (y : ℕ → Point d), 0 < r → 0 < δ → δ ≤ 1/4 →
      M * ((2:ℝ)^n)^(-1/4 : ℝ) ≤ δ →
      (∀ i ≤ n, gauge (par (y i) p) ≤ r * (2:ℝ)^i / 2) →
      (∀ i ≤ n, betaSq par μ s k (y i) (r * (2:ℝ)^i) ≤
        ENNReal.ofReal (M^2 * δ^2 * ((2:ℝ)^i)^(1/2 : ℝ))) →
      ∀ R : ℝ, 1 ≤ R → R ≤ 4*(δ⁻¹)^2 →
        betaSq par (normalizeMeasure par s μ p r) s k 0 R ≤
          ENNReal.ofReal (A * δ^2 * R^(1/2 : ℝ)) := by
  obtain ⟨A, hA, hg⟩ := dominant_growth hs hM (show (0:ℝ) < 1/2 by norm_num) (by norm_num)
  refine ⟨A, hA, ?_⟩
  intro d k μ p r δ n y hr hδ hδ₁ htop hy hβ R hR hRδ
  obtain ⟨i, _, hlo, hhi, hsub, hfit⟩ :=
    exists_dyadic_ancestor hM hr hδ hδ₁ htop y hy hβ hR hRδ
  exact hg d k μ p r δ hr hδ hδ₁ R hR hRδ
    ⟨y i, (2:ℝ)^i, hlo, by linarith only [hhi], hsub, hfit⟩

end Parabolic
