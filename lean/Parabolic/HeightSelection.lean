-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeightComponentBound
public import Parabolic.HeightGrowthL1
public import Parabolic.HeightGrowth
public import Parabolic.DominantGrowth

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d k : ℕ} {C M A δ : ℝ}

/-- Conclusions about one component of the best fitting height. The constants
in the two integral bounds are independent of the ball and of δ. -/
structure HeightBounds (μ : Measure (Point d)) (s δ K B : ℝ) (f : Point d → ℝ) : Prop where
  cont : Continuous f
  lip : ∀ p q, |f p - f q| ≤ δ⁻¹ * gauge (par p q)
  coarse : ∀ p, |f p| ≤ (1 + gauge p) / δ
  growth : ∀ R : ℝ, 1 ≤ R → R ≤ (δ⁻¹)^2 →
    (∫⁻ p in ball par 0 R, ENNReal.ofReal ((f p)^2) ∂μ) ≤
      ENNReal.ofReal (K * R^(s+2+1/2))
  tail : ∀ T : ℝ, 2 ≤ T →
    (∫⁻ p in (ball par 0 T)ᶜ, ENNReal.ofReal (|f p| * gauge p ^ (-s-2)) ∂μ) ≤
      ENNReal.ofReal (B * (T^(-(3:ℝ)/4) + δ))
  mean : (∫ q in ball par 0 1, f q ∂μ) = 0
  orthogonal : ∀ (w : Space d) (t : ℝ),
    |∫ q in ball par 0 1, f q * (t + inner ℝ w q.1) ∂μ| ≤ δ * ‖w‖
  mass : 1 / (d : ℝ) ≤ ∫ q in ball par 0 1, (f q)^2 ∂μ

/-- Growth, tails and asymptotic affine orthogonality hold for a single
unit direction retaining at least a 1/d share of the unit-ball energy. -/
theorem select_height (hd : 0 < d) (hkd : k ≤ d) (hC : 0 < C) (hA : 0 < A) :
    let s := (k:ℝ)+2
    ∃ K B : ℝ, 0 < K ∧ 0 < B ∧
      ∀ μ : Measure (Point d), ADR par s C μ → 0 ∈ μ.support →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → (betaSq par μ s k 0 1).toReal = δ^2 →
      Below par μ (2*(δ⁻¹)^2) →
      (∀ r : ℝ, 1 ≤ r → r ≤ 2*(δ⁻¹)^2 →
        betaSq par μ s k 0 r ≤ ENNReal.ofReal (A * δ^2 * r^(1/2:ℝ))) →
      ∃ (U : Submodule ℝ (Space d)) (v : Space d),
        Module.finrank ℝ U = k ∧ ‖v‖ = 1 ∧
        HeightBounds μ s δ K B (heightComponent δ (spatialMean μ 0 1) U v) := by
  intro s
  have hs : 0 < s := by unfold s; positivity
  obtain ⟨K,hK,hfit⟩ := exists_growing_fit hkd hC hA
  obtain ⟨G,hG,hupper⟩ := par_upper_growth_all_centers d hs hC
  obtain ⟨B,hB,ht⟩ := height_tail_l2 d hs hG hK
  refine ⟨K,B,hK,hB,?_⟩
  intro μ hμ hz δ hδ hδ' he hm hg
  obtain ⟨U,hU,hn,hmin,hg'⟩ := hfit μ hμ 0 hz δ hδ he _ hm hg
  obtain ⟨v,hv,hmass⟩ := exists_unit_heightComponent hd hδ hμ hn
  let a := spatialMean μ 0 1
  let f := heightComponent δ a U v
  have hf : Continuous f := continuous_heightComponent _ _ _ _
  have hpt : ∀ p, |f p| ≤ (1 + gauge p)/δ := heightComponent_pointwise hμ hz hδ U hv
  have hgr (R : ℝ) (hR : 1 ≤ R) (hR' : R ≤ (δ⁻¹)^2) :
      (∫⁻ p in ball par 0 R, ENNReal.ofReal ((f p)^2) ∂μ) ≤
        ENNReal.ofReal (K * R^(s+2+1/2)) :=
    heightComponent_moment hμ hδ (zero_lt_one.trans_le hR) a U hv (hg' R hR hR')
  refine ⟨U,v,hU,hv,hf,heightComponent_lipschitz hδ a U hv,hpt,hgr,
    ht μ (hupper μ hμ 0) δ hδ hδ' f hf.measurable hpt hgr,
    integral_heightComponent_eq_zero hμ rfl U v,?_,hmass⟩
  intro w t
  simpa only [hv,mul_one] using
    abs_integral_heightComponent_affine_le hδ hμ rfl hmin hn v w t

/-- Select a height directly from a dominant dyadic chain in the original
measure. Only the enlarged top radius has to be below the diameter. -/
theorem dominant_height (hd : 0 < d) (hkd : k ≤ d) (hC : 0 < C) (hM : 1 < M) :
    let s := (k:ℝ)+2
    ∃ K B : ℝ, 0 < K ∧ 0 < B ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      ∀ p ∈ μ.support, ∀ r δ : ℝ, 0 < r → 0 < δ → δ ≤ 1/4 →
      (betaSq par μ s k p r).toReal = δ^2 →
      ∀ (n : ℕ) (y : ℕ → Point d), Below par μ (r * 2^n) →
      M * ((2:ℝ)^n)^(-1/4 : ℝ) ≤ δ →
      (∀ i ≤ n, gauge (par (y i) p) ≤ r * (2:ℝ)^i / 2) →
      (∀ i ≤ n, betaSq par μ s k (y i) (r * (2:ℝ)^i) ≤
        ENNReal.ofReal (M^2 * δ^2 * ((2:ℝ)^i)^(1/2 : ℝ))) →
      let ν := normalizeMeasure par s μ p r
      ∃ (U : Submodule ℝ (Space d)) (v : Space d),
        Module.finrank ℝ U = k ∧ ‖v‖ = 1 ∧
        HeightBounds ν s δ K B (heightComponent δ (spatialMean ν 0 1) U v) := by
  intro s
  obtain ⟨A,hA,hg⟩ := dyadic_dominant_growth (s := s) (by unfold s; positivity) hM
  obtain ⟨K,B,hK,hB,hh⟩ := select_height hd hkd hC hA
  refine ⟨K,B,hK,hB,?_⟩
  intro μ hμ p hp r δ hr hδ hδ' he n y htop hdepth hy hβ ν
  have hν : ADR par s C ν := hμ.normalize par_homogeneous p hr
  have hz := par_homogeneous.zero_mem_support_normalizeMeasure hr s hp
  have he' := betaSq_normalizeMeasure (s := s) μ k hr p p zero_lt_one
  rw [par_homogeneous.normalizeMap_center,mul_one] at he'
  have hδ1 : δ ≤ 1 := by linarith
  have hhδ : 1 ≤ (δ⁻¹)^2 := one_le_pow₀ ((one_le_inv₀ hδ).mpr hδ1)
  obtain ⟨i,hi,hi',_⟩ := dominant_dyadic_depth hM hδ hδ' hdepth hhδ (by linarith)
  refine hh ν hν hz δ hδ hδ1 ((congrArg ENNReal.toReal he').trans he) ?_ ?_
  · unfold ν
    rw [par_homogeneous.below_normalizeMeasure_iff hr]
    exact htop.mono (mul_le_mul_of_nonneg_left
      (hi'.trans (pow_le_pow_right₀ (by norm_num) hi)) hr.le)
  · intro R hR hR'
    exact hg d k μ p r δ n y hr hδ hδ' hdepth hy hβ R hR (by linarith)

end Parabolic
