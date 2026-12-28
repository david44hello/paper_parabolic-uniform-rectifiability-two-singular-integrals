-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeightChain

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d k : ℕ} {C A δ T s : ℝ} {μ : Measure (Point d)}

/-- Extend a dyadic moment bound to every radius between one and T.
The hypothesis runs to twice T so that the final dyadic ball is available. -/
theorem height_growth (hkd : k ≤ d) (hC : 0 < C) (hA : 0 < A) :
    let s := (k:ℝ)+2
    ∃ K : ℝ, 0 < K ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      ∀ x ∈ μ.support, ∀ δ : ℝ, 0 < δ →
      ∀ T : ℝ, Below par μ (2*T) →
      ∀ (a : ℕ → Space d) (V : ℕ → Submodule ℝ (Space d)),
      (∀ i, Module.finrank ℝ (V i) = k) →
      (∀ i : ℕ, (2:ℝ)^i ≤ 2*T →
        heightMoment μ x (2^i) (a i) (V i) ≤ A * δ^2 * ((2:ℝ)^i)^(s+2+1/2)) →
      ∀ R : ℝ, 1 ≤ R → R ≤ T →
        heightMoment μ x R (a 0) (V 0) ≤ δ^2 * (K * R^(s+2+1/2)) := by
  intro s
  have hs : 0 < s := by unfold s; positivity
  obtain ⟨B,hB,hchain⟩ := height_chain_moment hkd hC hA
  refine ⟨B * 2^(s+2+1/2),by positivity,?_⟩
  intro μ hμ x hx δ hδ T hd a V hv hm R hR hT
  obtain ⟨n,hlo,hhi⟩ := exists_dyadic_ceiling hR
  have htop : (2:ℝ)^n ≤ 2*T := hhi.trans (by linarith)
  refine (heightMoment_mono hμ x (by positivity) hlo _ _).trans
    ((hchain μ hμ x hx δ hδ n (hd.mono htop) a V (fun i _ => hv i)
      (fun i hi => hm i ((pow_le_pow_right₀ (by norm_num) hi).trans htop))).trans ?_)
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hhi
    (by positivity : 0 ≤ s+2+1/2)) (by positivity : 0 ≤ B*δ^2)).trans_eq ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (zero_le_one.trans hR)]
  ring

/-- A dominant comparison bound for beta yields one minimizing direction at
unit scale whose residual has the required growth on the entire range. -/
theorem exists_growing_fit (hkd : k ≤ d) (hC : 0 < C) (hA : 0 < A) :
    let s := (k:ℝ)+2
    ∃ K : ℝ, 0 < K ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      ∀ x ∈ μ.support, ∀ δ : ℝ, 0 < δ →
      (betaSq par μ s k x 1).toReal = δ^2 →
      ∀ T : ℝ, Below par μ (2*T) →
      (∀ r : ℝ, 1 ≤ r → r ≤ 2*T →
        betaSq par μ s k x r ≤ ENNReal.ofReal (A * δ^2 * r^(1/2:ℝ))) →
      let a := spatialMean μ x 1
      ∃ U : Submodule ℝ (Space d), Module.finrank ℝ U = k ∧
        heightMoment μ x 1 a U = δ^2 ∧
        (∀ V : Submodule ℝ (Space d), Module.finrank ℝ V = Module.finrank ℝ U →
          fitEnergy μ x 1 a U.starProjection ≤ fitEnergy μ x 1 a V.starProjection) ∧
        ∀ R : ℝ, 1 ≤ R → R ≤ T →
          heightMoment μ x R a U ≤ δ^2 * (K * R^(s+2+1/2)) := by
  intro s
  obtain ⟨K,hK,hfit⟩ := height_growth hkd hC hA
  refine ⟨K,hK,?_⟩
  intro μ hμ x hx δ hδ heq T hd hb a
  choose V hv hm hmin using fun i : ℕ =>
    exists_height_fit hμ hkd x (by positivity : 0 < (2:ℝ)^i)
  let b := fun i : ℕ => spatialMean μ x ((2:ℝ)^i)
  have hbound (i : ℕ) (hi : (2:ℝ)^i ≤ 2*T) :
      heightMoment μ x (2^i) (b i) (V i) ≤ A * δ^2 * ((2:ℝ)^i)^(s+2+1/2) := by
    let r := (2:ℝ)^i
    have hr : 0 < r := by unfold r; positivity
    have hβ := ENNReal.toReal_le_of_le_ofReal (by positivity)
      (hb r (one_le_pow₀ (by norm_num)) hi)
    refine (hm i).le.trans ((mul_le_mul_of_nonneg_right hβ (by positivity)).trans_eq ?_)
    rw [Real.rpow_add hr (s+2) (1/2)]
    unfold r
    ring
  refine ⟨V 0,hv 0,?_,?_,?_⟩
  · simpa only [pow_zero,Real.one_rpow,mul_one,heq,a] using hm 0
  · intro U hu
    simpa only [pow_zero,a] using hmin 0 U (hu.trans (hv 0))
  · have h := hfit μ hμ x hx δ hδ T hd b V hv hbound
    simpa only [b,pow_zero,a] using h

end Parabolic
