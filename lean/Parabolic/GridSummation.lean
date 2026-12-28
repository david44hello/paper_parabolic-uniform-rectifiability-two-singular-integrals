-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.GridDetects
public import Parabolic.GridBudget
public import Parabolic.GridDescendant
public import Parabolic.TreeSquare
public import Parabolic.StoppingParameters
public import Parabolic.NetOperators
public import Parabolic.LatticeIntegral

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d k : ℕ} {s C h c J Q ρ M a b τ P W : ℝ} {f : ℝ → ℝ}

theorem StopGrid.Detects.transfer {X : Type} {S : Set X}
    {β α α' Θ : ℕ → X → ℝ} {a' τ' : ℝ}
    (hd : StopGrid.Detects S β α Θ ρ M a b τ)
    (h : ∀ i, ∀ p ∈ S, a ≤ α i p → a' ≤ α' i p) (ht : τ' ≤ τ) :
    StopGrid.Detects S β α' Θ ρ M a' b τ' := by
  intro p hp i t hpos hsmall htop hanc
  exact (hd p hp i t hpos (hsmall.trans ht) htop hanc).imp_right (h (i+t) p hp)

/-- Combine the finite stopping argument and flat descendants. The
parameters are chosen before the measure, top and depth are specified. -/
theorem grid_summation (hkd : k ≤ d) (hs : 0 < s) (hC : 0 < C)
    (hQ : 2 ≤ Q) (hc : 0 < c) (hc' : c ≤ 1) (hJ : 1 ≤ J) (hh : 2*J ≤ h)
    (hf : ∀ ε : ℝ, 0 < ε → 0 < f ε)
    (hρ : 0 < ρ) (hρ' : ρ < 1) (hM : 1 < M)
    (hsmall : (M^2)⁻¹ * (1-ρ^2)⁻¹ ≤ 1/4)
    (ha : 0 < a) (hb : 0 < b) (hτ : 0 < τ) (hP : 0 < P) (hW : 0 < W) :
    ∃ K : ℝ, 0 < K ∧ ∀ μ : Measure (Point d), ADR par s C μ → Flat μ k f →
      ∀ R : ℝ, 0 < R → Below par μ (h*R) →
      ∀ (S : Set (Point d)) (G : Lattice μ S Q R c J) (α Θ : ℕ → Point d → ℝ),
      G.toStopGrid.Adapted α → G.toStopGrid.Adapted Θ →
      (∀ i, Measurable (α i)) → (∀ i, Measurable (Θ i)) →
      StopGrid.Detects S (G.beta k s h) α Θ ρ M a b τ →
      G.toStopGrid.PlanePacking μ (G.beta k s h) α P →
      G.toStopGrid.TestPacking μ Θ W →
      ∀ n : ℕ, (∑ i ∈ Finset.range n, ∫ p in S, (G.beta k s h i p)^2 ∂μ) ≤ K * μ.real S := by
  let D := Real.sqrt (Q^(s+2))+1
  have hQ0 := zero_lt_two.trans_le hQ
  have hD : 1 < D := lt_add_of_pos_left _ (by positivity)
  have hD0 := one_pos.trans hD
  have hh1 : 1 ≤ h := by linarith
  obtain ⟨t,N,d0,l,ht,ht',habs,hN,hcount,h0,hgap,hdeep⟩ :=
    stopping_parameters hρ hρ' ha hb hP hW hM hD hτ
  obtain ⟨m,u,hu,hdesc⟩ := grid_descendant d k hs hC (one_pos.trans_le hh1)
    hc hc' hJ hQ hf (d0 / D^l) (by positivity)
  obtain ⟨A,hA,hbeta⟩ := betaSq_control hkd hs hC
  let K := 2*(M^2/(1-ρ^2) + W/b^2 + 1/4) +
        2*(Real.sqrt A)^2 * (((m:ℝ)+1) * (1+W/(b*d0)^2) / (u/2))
  have hden : 0 < 1-ρ^2 := sub_pos.mpr (pow_lt_one₀ hρ.le hρ' (by decide))
  refine ⟨K,by unfold K; positivity,?_⟩
  intro μ hμ hflat R hR hdiam S G α Θ hα hΘ hm hm' hd hp hw n
  have hr := hdiam.mono (le_mul_of_one_le_left hR.le hh1)
  have hbnd (i : ℕ) (p) (hps : p ∈ S) :
      0 ≤ G.beta k s h i p ∧ G.beta k s h i p ≤ Real.sqrt A := by
    rw [Lattice.beta,indicator_of_mem hps]
    exact ⟨Real.sqrt_nonneg _,Real.sqrt_le_sqrt
      (ENNReal.toReal_le_of_le_ofReal hA.le (hbeta _ hμ _ _ (by positivity)).1)⟩
  have hd' := hd.transfer (α' := α) (a' := a) (fun _ _ _ h => h) ht'
  have hstep (i : ℕ) (p) (hps : p ∈ S) : G.beta k s h (i+1) p ≤ D * G.beta k s h i p :=
    (G.beta_child hkd hs hμ hQ hR hJ hh hps i).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (hbnd i p hps).1)
  exact StopGrid.tree_square (G.top_lt_top hμ) (G.measurable_beta k s h) hm hm' hbnd
    (G.beta_adapted k s h) hα hΘ hρ hρ' hM hb ha ht hsmall hP habs hd' hp hw hD hstep
    hN hcount h0 hgap hdeep hu (hdesc μ hμ hflat R hR hr G) G.inhabited n

end Parabolic
