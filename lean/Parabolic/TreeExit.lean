-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.StoppedEstimate
public import Parabolic.ExitSelection

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {X : Type} [MeasurableSpace X] {S : Set X} {μ : Measure X} {G : StopGrid S}
  {β α Θ : ℕ → X → ℝ} {A P W a b τ M ρ D d0 c : ℝ} {m N h : ℕ}

namespace StopGrid

/-- A smaller cube at a bounded depth and with positive relative mass. -/
def Descendants (G : StopGrid S) (μ : Measure X) (β : ℕ → X → ℝ)
    (m : ℕ) (c ε : ℝ) : Prop :=
  ∀ x ∈ S, ∀ i : ℕ, ∃ y ∈ G.cell i x, ∃ j : ℕ, i ≤ j ∧ j ≤ i+m ∧
    G.cell j y ⊆ G.cell i x ∧ c * μ.real (G.cell i x) ≤ μ.real (G.cell j y) ∧ β j y ≤ ε

/-- On a fixed fraction of every large-beta cell, the next large-beta level after
the depth allowance has a large testing level strictly before it. -/
theorem tree_exit (hfin : μ S < ∞)
    (hm : ∀ i, Measurable (β i)) (hm' : ∀ i, Measurable (α i))
    (hβ : ∀ i, ∀ p ∈ S, 0 ≤ β i p ∧ β i p ≤ A)
    (hβ' : G.Adapted β) (hα' : G.Adapted α) (hΘ' : G.Adapted Θ)
    (hρ : 0 < ρ) (hρ' : ρ < 1) (hM : 1 < M)
    (hb : 0 < b) (ha : 0 < a) (hτ : 0 < τ)
    (hsmall : (M^2)⁻¹ * (1-ρ^2)⁻¹ ≤ 1/4)
    (hP : 0 < P) (habs : τ^2/a^2*P ≤ 1/4)
    (hd : Detects S β α Θ ρ M a b τ)
    (hp : G.PlanePacking μ β α P) (hw : G.TestPacking μ Θ W)
    (hD : 1 < D) (hstep : ∀ i, ∀ p ∈ S, β (i+1) p ≤ D * β i p)
    (hN : 1 ≤ N)
    (hcount : P * (1+2*(M^2/(1-ρ^2)+W/b^2+1/4))/a^2 ≤ (N:ℝ)/2)
    (h0 : 0 < d0) (hgap : d0 * D^(N+2) < τ) (hdeep : M * ρ^h < d0)
    (hdesc : G.Descendants μ β m c (d0/D^h))
    (n i : ℕ) {p : X} (hx : p ∈ S) (hbad : τ < β i p) :
    ∃ E : Set X, MeasurableSet E ∧ E ⊆ G.cell i p ∧
      c/2 * μ.real (G.cell i p) ≤ μ.real E ∧
      ∀ q ∈ E, ∀ k < n, i + m < k → τ < β k q → ∃ t, i < t ∧ t < k ∧ b*d0 ≤ Θ t q := by
  obtain ⟨u,hu,j,hij,hjm,hsub,hrel,hflat⟩ := hdesc p hx i
  have hus := G.sub i p hx hu
  have hmass := stopped_estimate hfin hm hm' hβ hβ' hα' hΘ' hρ hρ' hM hb ha hτ
    hsmall hP habs hd hp hw hus j n
  have hd' := one_pos.trans hD
  have hinit (q) (hq : q ∈ G.cell j u) (l : ℕ) (hl : l ≤ h) : β (j+l) q ≤ d0 := by
    have hq' := G.sub j u hus hq
    have hiter (t : ℕ) : β (j+t) q ≤ D^t * β j u := by
      induction t with
      | zero => simp only [Nat.add_zero,pow_zero,one_mul,hβ' j u hus q hq,le_refl]
      | succ t ih =>
        refine (hstep (j+t) q hq').trans ((mul_le_mul_of_nonneg_left ih hd'.le).trans_eq ?_)
        rw [pow_succ',mul_assoc]
    refine (hiter l).trans ?_
    refine (mul_le_mul (pow_le_pow_right₀ hD.le hl) hflat (hβ j u hus).1
      (by positivity)).trans_eq ?_
    exact mul_div_cancel₀ _ (pow_pos hd' h).ne'
  obtain ⟨E,hE,hEs,hEm,hq⟩ := G.exit_selection hfin hus hβ' hm hm' hN h0 hD hM
    hρ hρ' hb hgap hdeep hinit
    (fun t _ q hq => hstep (j+t) q (G.sub j u hus hq.1))
    (fun t _ q hq => hd q (G.sub j u hus hq.1) j t)
    (hmass.trans (mul_le_mul_of_nonneg_right hcount measureReal_nonneg))
  refine ⟨E,hE,hEs.trans hsub,by linarith only [hrel,hEm],?_⟩
  intro q hq' k hk hmk hlarge
  have heq : j+(k-j) = k := by omega
  obtain ⟨l,hlt,hl⟩ := hq q hq' (k-j) (by omega) (by rwa [heq])
  refine ⟨j+l,?_,by omega,hl⟩
  have hji : i ≠ j := by
    rintro rfl
    have hui := hβ' i p hx u hu
    have ht : d0 ≤ τ := (le_mul_of_one_le_right h0.le (one_le_pow₀ hD.le)).trans hgap.le
    have hle := div_le_self h0.le (one_le_pow₀ (n := h) hD.le)
    linarith
  omega

end StopGrid

end Parabolic
