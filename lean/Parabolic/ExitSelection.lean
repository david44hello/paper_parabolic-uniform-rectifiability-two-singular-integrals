-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.StopGrid
public import Parabolic.RecordGrowth

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Classical
noncomputable section
namespace Parabolic
namespace StopGrid

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {S : Set X}
  {j n N h : ℕ} {C M ρ d0 τ a b : ℝ}

/-- Markov selection on a finite family of measurable subsets of one cell.
The strict bound on the retained count is pointwise, including on null cells. -/
private theorem select_low_count {Q : Set X} (hQ : MeasurableSet Q) (hfin : μ Q < ∞)
    (D : ℕ → Set X) (hm : ∀ i < n, MeasurableSet (D i)) (hsub : ∀ i < n, D i ⊆ Q)
    (hN : 1 ≤ N) (hsum : (∑ i ∈ Finset.range n, μ.real (D i)) ≤ (N : ℝ) / 2 * μ.real Q) :
    ∃ E : Set X, MeasurableSet E ∧ E ⊆ Q ∧ μ.real Q / 2 ≤ μ.real E ∧
      ∀ p ∈ E, ∀ J : Finset ℕ, (∀ i ∈ J, i < n ∧ p ∈ D i) → J.card < N := by
  let F := fun p => ∑ i ∈ Finset.range n, (D i).indicator (1 : X → ℝ) p
  have hcount (p : X) : F p = (((Finset.range n).filter fun i => p ∈ D i).card : ℝ) := by
    simp only [F, Set.indicator, Pi.one_apply, Finset.sum_boole]
  have hmeas : Measurable F :=
    Finset.measurable_fun_sum (Finset.range n) (f := fun i => (D i).indicator (1 : X → ℝ))
      (fun i hi => measurable_one.indicator (hm i (Finset.mem_range.mp hi)))
  have hnn : 0 ≤ᵐ[μ] F := by
    refine Eventually.of_forall fun p => ?_
    change 0 ≤ F p
    rw [hcount]
    positivity
  have hi (i) (hi : i ∈ Finset.range n) : Integrable ((D i).indicator (1 : X → ℝ)) μ := by
    have hi' := Finset.mem_range.mp hi
    exact (integrable_indicator_iff (hm i hi')).mpr
      (integrableOn_const ((measure_mono (hsub i hi')).trans_lt hfin).ne)
  have hF : Integrable F μ := integrable_finsetSum _ hi
  have hint : (∫ p, F p ∂μ) = ∑ i ∈ Finset.range n, μ.real (D i) := by
    unfold F
    rw [integral_finsetSum _ hi]
    exact Finset.sum_congr rfl fun i hi' => integral_indicator_one (hm i (Finset.mem_range.mp hi'))
  let T := {p | (N : ℝ) ≤ F p}
  have hpos : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hT : MeasurableSet T := measurableSet_le measurable_const hmeas
  have hTQ : T ⊆ Q := by
    intro p hp
    by_contra h
    have hz : F p = 0 := Finset.sum_eq_zero fun i hi' =>
      indicator_of_notMem (fun hpi => h (hsub i (Finset.mem_range.mp hi') hpi)) _
    exact hpos.not_ge ((show (N : ℝ) ≤ F p from hp).trans_eq hz)
  have hhalf : μ.real T ≤ μ.real Q / 2 := by
    apply le_of_mul_le_mul_left _ hpos
    calc
      _ ≤ ∫ p, F p ∂μ := mul_meas_ge_le_integral_of_nonneg hnn hF N
      _ ≤ (N : ℝ) / 2 * μ.real Q := hint.trans_le hsum
      _ = _ := by ring
  refine ⟨Q \ T, hQ.diff hT, sdiff_subset, ?_, ?_⟩
  · rw [measureReal_sdiff hTQ hT hfin.ne]
    linarith only [hhalf]
  · intro p hp J hJ
    have hlt : F p < N := lt_of_not_ge hp.2
    rw [hcount] at hlt
    have hinc : J ⊆ (Finset.range n).filter (fun i => p ∈ D i) := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hJ i hi).1, (hJ i hi).2⟩
    exact (Finset.card_le_card hinc).trans_lt (by exact_mod_cast hlt)

variable (G : StopGrid S) {u : X} {β α Θ : ℕ → X → ℝ}

/-- The path hypotheses need only hold at the first exit before depth n.
The selected set depends only on the pre-exit α count. -/
theorem exit_selection_of_first_exit
    (hfin : μ S < ∞) (hu : u ∈ S)
    (hadapt : G.Adapted β) (hβ : ∀ i, Measurable (β i)) (hα : ∀ i, Measurable (α i))
    (hN : 1 ≤ N) (hd : 0 < d0) (hC : 1 < C) (hM : 1 < M)
    (hρ : 0 < ρ) (hρ' : ρ < 1) (hb : 0 < b)
    (hgap : d0 * C ^ (N + 2) < τ) (hdeep : M * ρ ^ h < d0)
    (hpath : ∀ p ∈ G.cell j u, ∀ I < n, τ < β (j + I) p →
      (∀ i < I, β (j + i) p ≤ τ) →
      (∀ i ≤ h, β (j + i) p ≤ d0) ∧
      (∀ i < I, β (j + (i + 1)) p ≤ C * β (j + i) p) ∧
      (∀ i < I, 0 < β (j + i) p → β (j + i) p ≤ τ → M * ρ ^ i ≤ β (j + i) p →
        (∀ l ≤ i, ρ ^ (i - l) * β (j + l) p ≤ M * β (j + i) p) →
        b * β (j + i) p ≤ Θ (j + i) p ∨ a ≤ α (j + i) p))
    (hsum : (∑ i ∈ Finset.range n,
      μ.real (G.before β τ u j i ∩ {p | a ≤ α (j + i) p})) ≤
        (N : ℝ) / 2 * μ.real (G.cell j u)) :
    ∃ E : Set X, MeasurableSet E ∧ E ⊆ G.cell j u ∧ μ.real (G.cell j u) / 2 ≤ μ.real E ∧
      ∀ p ∈ E, ∀ t < n, τ < β (j + t) p → ∃ l < t, b * d0 ≤ Θ (j + l) p := by
  let D := fun i => G.before β τ u j i ∩ {p | a ≤ α (j + i) p}
  have htree := G.before_tree hadapt hβ τ hu j n
  have hm (i) (hi : i < n) : MeasurableSet (D i) :=
    (htree.1 i hi).1.inter (measurableSet_le measurable_const (hα _))
  have hsub (i) (hi : i < n) : D i ⊆ G.cell j u :=
    inter_subset_left.trans (htree.1 i hi).2.1
  have hQfin := (measure_mono (G.sub j u hu)).trans_lt hfin
  obtain ⟨E, hE, hEQ, hhalf, hcount⟩ :=
    select_low_count (G.meas j u hu) hQfin D hm hsub hN hsum
  refine ⟨E, hE, hEQ, hhalf, ?_⟩
  intro p hp t ht hlarge
  have hex : ∃ i, τ < β (j + i) p := ⟨t, hlarge⟩
  let I := Nat.find hex
  have hexit : τ < β (j + I) p := Nat.find_spec hex
  have hIt : I ≤ t := Nat.find_min' hex hlarge
  have hIn : I < n := hIt.trans_lt ht
  have hbefore (i) (hi : i < I) : β (j + i) p ≤ τ :=
    le_of_not_gt (Nat.find_min hex hi)
  obtain ⟨hinit, hstep, hdetect⟩ := hpath p (hEQ hp) I hIn hexit hbefore
  rcases RecordGrowth.theta_or_alpha_count (β := fun i => β (j + i) p)
      (α := fun i => α (j + i) p) (Θ := fun i => Θ (j + i) p)
      hd hC hM hρ hρ' hgap hdeep hinit hexit hbefore hstep hb hdetect with hΘ | hmany
  · obtain ⟨l, hl, hθ⟩ := hΘ
    exact ⟨l, hl.trans_le hIt, hθ⟩
  · exfalso
    refine hmany.not_gt (hcount p hp _ ?_)
    intro i hi
    obtain ⟨hiI, hia⟩ := Finset.mem_filter.mp hi
    have hi' := Finset.mem_range.mp hiI
    exact ⟨hi'.trans hIn,
      ⟨hEQ hp, fun l hl => hbefore l (hl.trans_lt hi')⟩, hia⟩

/-- Pointwise version of the selection lemma. Growth and detection need
only be checked on active cells, before any threshold crossing. -/
theorem exit_selection
    (hfin : μ S < ∞) (hu : u ∈ S)
    (hadapt : G.Adapted β) (hβ : ∀ i, Measurable (β i)) (hα : ∀ i, Measurable (α i))
    (hN : 1 ≤ N) (hd : 0 < d0) (hC : 1 < C) (hM : 1 < M)
    (hρ : 0 < ρ) (hρ' : ρ < 1) (hb : 0 < b)
    (hgap : d0 * C ^ (N + 2) < τ) (hdeep : M * ρ ^ h < d0)
    (hinit : ∀ p ∈ G.cell j u, ∀ i ≤ h, β (j + i) p ≤ d0)
    (hstep : ∀ i < n, ∀ p ∈ G.before β τ u j i, β (j + (i + 1)) p ≤ C * β (j + i) p)
    (hdetect : ∀ i < n, ∀ p ∈ G.before β τ u j i,
      0 < β (j + i) p → β (j + i) p ≤ τ → M * ρ ^ i ≤ β (j + i) p →
      (∀ l ≤ i, ρ ^ (i - l) * β (j + l) p ≤ M * β (j + i) p) →
      b * β (j + i) p ≤ Θ (j + i) p ∨ a ≤ α (j + i) p)
    (hsum : (∑ i ∈ Finset.range n,
      μ.real (G.before β τ u j i ∩ {p | a ≤ α (j + i) p})) ≤
        (N : ℝ) / 2 * μ.real (G.cell j u)) :
    ∃ E : Set X, MeasurableSet E ∧ E ⊆ G.cell j u ∧ μ.real (G.cell j u) / 2 ≤ μ.real E ∧
      ∀ p ∈ E, ∀ t < n, τ < β (j + t) p → ∃ l < t, b * d0 ≤ Θ (j + l) p := by
  refine G.exit_selection_of_first_exit hfin hu hadapt hβ hα hN hd hC hM hρ hρ' hb
    hgap hdeep ?_ hsum
  intro p hp I hI _ hbefore
  have hactive (i) (hi : i < I) : p ∈ G.before β τ u j i :=
    ⟨hp, fun l hl => hbefore l (hl.trans_lt hi)⟩
  exact ⟨hinit p hp, fun i hi => hstep i (hi.trans hI) p (hactive i hi),
    fun i hi => hdetect i (hi.trans hI) p (hactive i hi)⟩

end StopGrid
end Parabolic
