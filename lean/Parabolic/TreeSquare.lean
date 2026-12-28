-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.TreeExit
public import Parabolic.GridGood

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {X : Type} [MeasurableSpace X] {S : Set X} {μ : Measure X} {G : StopGrid S}
  {β α Θ : ℕ → X → ℝ} {A P W a b τ M ρ D d0 c : ℝ} {m N h : ℕ}

namespace StopGrid

/-- No stopping at any level. -/
theorem whole_tree {x : X} (hx : x ∈ S) (G : StopGrid S) (n : ℕ) :
    G.Tree x 0 n (fun _ => S) := by
  have hm := G.meas 0 x hx
  rw [G.root x hx] at hm
  refine ⟨fun j _ => ⟨hm,?_,fun y hy => G.sub _ y hy⟩,fun _ _ _ _ => Subset.rfl⟩
  exact (G.root x hx).ge

/-- The square sum on every finite initial segment of the grid. The
bound depends on the data of the two packing estimates, detection and
the frequency and mass of the small-beta descendants. -/
theorem tree_square (hfin : μ S < ∞)
    (hm : ∀ i, Measurable (β i)) (hm' : ∀ i, Measurable (α i))
    (hm'' : ∀ i, Measurable (Θ i))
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
    (hc : 0 < c) (hdesc : G.Descendants μ β m c (d0/D^h))
    (hne : S.Nonempty) (n : ℕ) :
    (∑ i ∈ Finset.range n, ∫ p in S, (β i p)^2 ∂μ) ≤
      (2*(M^2/(1-ρ^2) + W/b^2 + 1/4) +
        2*A^2 * (((m:ℝ)+1) * (1+W/(b*d0)^2) / (c/2))) * μ.real S := by
  obtain ⟨x,hx⟩ := hne
  have ht := whole_tree hx G n
  have hS := G.meas 0 x hx
  have hsum := tree_bound hfin hm hβ (hβ'.integrable_sq hfin)
    (hα'.integrable_sq hfin) (hΘ'.integrable_sq hfin) hρ hρ' hM hb ha hτ hsmall habs hd hp hw hx ht
  have hW := hw x hx 0 n _ ht
  rw [G.root x hx] at hS
  simp only [cost,G.root x hx,Nat.zero_add] at hsum hW
  have he := tree_exit hfin hm hm' hβ hβ' hα' hΘ' hρ hρ' hM hb ha hτ hsmall hP habs
    hd hp hw hD hstep hN hcount h0 hgap hdeep hdesc n
  have hmss := G.good_mass_of_sq hS hfin hβ' (fun i _ => hm'' i) (mul_pos hb h0)
    (fun i _ _ hq hbad => he i hq hbad) (fun i _ => hΘ'.integrable_sq hfin i) hW
  have hbad := (le_div_iff₀' (half_pos hc)).mpr hmss
  refine hsum.trans ?_
  rw [add_mul,mul_assoc (2*A^2),div_mul_eq_mul_div]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hbad (by positivity))

end StopGrid

end Parabolic
