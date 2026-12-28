-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeightCompare
public import Parabolic.ScalarTest

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d k : ℕ} {C A δ : ℝ}

/-- Comparison along the whole dyadic chain, evaluated on the final ball.
Only upper bounds for the individual moments are required. -/
theorem height_chain (hkd : k ≤ d) (hC : 0 < C) (hA : 0 < A) :
    let s := (k:ℝ)+2
    ∃ K : ℝ, 0 < K ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      ∀ x ∈ μ.support, ∀ δ : ℝ, 0 < δ →
      ∀ n : ℕ, Below par μ (2^n) →
      ∀ (a : ℕ → Space d) (V : ℕ → Submodule ℝ (Space d)),
      (∀ i ≤ n, Module.finrank ℝ (V i) = k) →
      (∀ i ≤ n, heightMoment μ x (2^i) (a i) (V i) ≤ A * δ^2 * ((2:ℝ)^i)^(s+2+1/2)) →
      ∀ q ∈ ball par x (2^n),
        spatialDistance (a 0) (V 0) q ≤ spatialDistance (a n) (V n) q +
          K * δ * (2:ℝ)^n * ((2:ℝ)^n)^(1/4:ℝ) := by
  intro s
  have hs : 0 < s := by unfold s; positivity
  obtain ⟨B,hB,hcmp⟩ := height_compare hkd hC
  let D := (2:ℝ)^(1/4:ℝ)
  let J := Real.sqrt (A * 2^(s+2+1/2))
  have hD : 1 < D := Real.one_lt_rpow (by norm_num) (by norm_num)
  have hJ : 0 < J := by unfold J; positivity
  refine ⟨B * J / (D-1),div_pos (mul_pos hB hJ) (by linarith),?_⟩
  intro μ hμ x hx δ hδ n hd a V hv hm q hq
  let f := fun i => spatialDistance (a i) (V i) q
  have hstep (i : ℕ) (hi : i < n) : f i ≤ f (i+1) + (B*J*δ*2^n)*D^i := by
    let r := (2:ℝ)^i
    have hr : 0 < r := by unfold r; positivity
    have hle : r ≤ (2:ℝ)^n := pow_le_pow_right₀ (by norm_num) hi.le
    have hstepR : (2:ℝ)^(i+1) = 2*r := pow_succ' _ _
    let ε := J * δ * r^(1/4:ℝ)
    have ht : 0 ≤ ε := by unfold ε; positivity
    obtain ⟨hsmall,hbig⟩ := dyadic_moment_conversion hA hδ hr hs
    have h₁ : heightMoment μ x r (a i) (V i) ≤ ε^2 * r^(s+2) :=
      (hm i hi.le).trans hsmall
    have h₂ : heightMoment μ x r (a (i+1)) (V (i+1)) ≤ ε^2 * r^(s+2) := by
      have hb := hm (i+1) hi
      rw [hstepR] at hb
      exact (heightMoment_mono hμ x (by positivity : 0 < 2*r) (by linarith : r ≤ 2*r) _ _).trans
        (hb.trans_eq hbig)
    refine (hcmp μ hμ x hx r hr (hd.mono hle) _ _ _ _ (hv (i+1) hi) ε ht h₁ h₂
      _ hle q hq).trans_eq ?_
    unfold ε r f D
    rw [quarter_dyadic]
    ring
  refine (height_telescope (by positivity) hD n hstep).trans_eq ?_
  rw [quarter_dyadic]
  unfold f D
  ring

/-- The first plane controls heights at every larger dyadic radius up to
the last one where the moment hypothesis and regularity hold. -/
theorem height_chain_moment (hkd : k ≤ d) (hC : 0 < C) (hA : 0 < A) :
    let s := (k:ℝ)+2
    ∃ K : ℝ, 0 < K ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      ∀ x ∈ μ.support, ∀ δ : ℝ, 0 < δ →
      ∀ n : ℕ, Below par μ (2^n) →
      ∀ (a : ℕ → Space d) (V : ℕ → Submodule ℝ (Space d)),
      (∀ i ≤ n, Module.finrank ℝ (V i) = k) →
      (∀ i ≤ n, heightMoment μ x (2^i) (a i) (V i) ≤ A * δ^2 * ((2:ℝ)^i)^(s+2+1/2)) →
      heightMoment μ x (2^n) (a 0) (V 0) ≤ K * δ^2 * ((2:ℝ)^n)^(s+2+1/2) := by
  intro s
  obtain ⟨B,hB,hchain⟩ := height_chain hkd hC hA
  refine ⟨2*(A+C*B^2),by positivity,?_⟩
  intro μ hμ x hx δ hδ n hd a V hv hm
  let R := (2:ℝ)^n
  have hR : 0 < R := by unfold R; positivity
  have hu : μ.real (ball par x R) ≤ C * R^s :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) (hμ.bounds x hx R hR hd).2
  refine (heightMoment_comparison hμ x hR _ _ _ _ _
    (hchain μ hμ x hx δ hδ n hd a V hv hm)).trans ?_
  refine (mul_le_mul_of_nonneg_left (add_le_add (hm n le_rfl)
    (mul_le_mul_of_nonneg_right hu (sq_nonneg _))) (by norm_num)).trans_eq ?_
  change 2*(A*δ^2*R^(s+2+1/2) + C*R^s*(B*δ*R*R^(1/4:ℝ))^2) =
    2*(A+C*B^2)*δ^2*R^(s+2+1/2)
  rw [mul_pow (B*δ*R),quarter_sq hR, Real.rpow_add hR (s+2) (1/2),
    Real.rpow_add hR s 2,Real.rpow_two]
  ring

end Parabolic
