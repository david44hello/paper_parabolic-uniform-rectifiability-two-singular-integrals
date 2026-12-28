-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.StopGrid
public import Parabolic.DominanceIntegral

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {X : Type} [MeasurableSpace X] {S : Set X} {μ : Measure X} {G : StopGrid S}
  {β α Θ : ℕ → X → ℝ} {A P W a b τ M ρ : ℝ}

namespace StopGrid

/-- Detection on arbitrary chains starting at any level of the grid. -/
def Detects (S : Set X) (β α Θ : ℕ → X → ℝ) (ρ M a b τ : ℝ) : Prop :=
  ∀ p ∈ S, ∀ i t : ℕ, 0 < β (i+t) p → β (i+t) p ≤ τ → M*ρ^t ≤ β (i+t) p →
    (∀ j ≤ t, ρ^(t-j)*β (i+j) p ≤ M*β (i+t) p) →
      b*β (i+t) p ≤ Θ (i+t) p ∨ a ≤ α (i+t) p

def TestPacking (G : StopGrid S) (μ : Measure X) (Θ : ℕ → X → ℝ) (W : ℝ) : Prop :=
  ∀ x ∈ S, ∀ i n D, G.Tree x i n D → cost μ Θ D i n ≤ W * μ.real (G.cell i x)

/-- The finite tree inequality before stopping. -/
theorem tree_bound (hfin : μ S < ∞)
    (hm : ∀ i, Measurable (β i)) (hβ : ∀ i, ∀ p ∈ S, 0 ≤ β i p ∧ β i p ≤ A)
    (hi : ∀ i, IntegrableOn (fun p => (β i p)^2) S μ)
    (hj : ∀ i, IntegrableOn (fun p => (α i p)^2) S μ)
    (hk : ∀ i, IntegrableOn (fun p => (Θ i p)^2) S μ)
    (hρ : 0 < ρ) (hρ' : ρ < 1) (hM : 1 < M)
    (hb : 0 < b) (ha : 0 < a) (hτ : 0 < τ)
    (hsmall : (M^2)⁻¹ * (1-ρ^2)⁻¹ ≤ 1/4)
    (habs : τ^2/a^2*P ≤ 1/4)
    (hd : Detects S β α Θ ρ M a b τ)
    (hp : G.PlanePacking μ β α P) (hw : G.TestPacking μ Θ W)
    {x : X} (hx : x ∈ S) {i n : ℕ} {D : ℕ → Set X} (ht : G.Tree x i n D) :
    cost μ β D i n ≤ 2 * (M^2/(1-ρ^2) + W/b^2 + 1/4) * μ.real (G.cell i x) +
      2*A^2 * ∑ t ∈ Finset.range n, μ.real (D t ∩ {p | τ < β (i+t) p}) := by
  have hsub (t) (hh : t < n) : D t ⊆ S := (ht.1 _ hh).2.1.trans (G.sub i x hx)
  have hpos : 0 ≤ cost μ β D i n := Finset.sum_nonneg fun _ _ =>
    integral_nonneg fun _ => sq_nonneg _
  have h := dominance_integral (μ := μ) (n := n) (D := D)
    (β := fun t => β (i+t)) (α := fun t => α (i+t)) (Θ := fun t => Θ (i+t))
    hρ hρ' hM hb ha hτ hsmall (G.meas i x hx)
    ((measure_mono (G.sub i x hx)).trans_lt hfin).ne
    (fun t hh => (ht.1 t hh).1) (fun t hh => (ht.1 t hh).2.1) ht.2
    (fun t _ => hm _) (fun t hh p hpt => hβ _ _ (hsub t hh hpt))
    (fun t hh => (hi _).mono_set (hsub t hh)) (fun t hh => (hj _).mono_set (hsub t hh))
    (fun t hh => (hk _).mono_set (hsub t hh))
    (fun p hps t _ _ => hd p (G.sub i x hx hps) i t)
  have hθ := div_le_div_of_nonneg_right (hw x hx i n D ht) (sq_nonneg b)
  have hα : τ^2/a^2 * cost μ α D i n ≤ 1/4 * (μ.real (G.cell i x) + cost μ β D i n) := by
    refine (mul_le_mul_of_nonneg_left (hp x hx i n D ht) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right habs (add_nonneg measureReal_nonneg hpos)
  rw [mul_div_right_comm W] at hθ
  unfold cost at hθ hα ⊢
  linarith only [h,hθ,hα]

end StopGrid

end Parabolic
