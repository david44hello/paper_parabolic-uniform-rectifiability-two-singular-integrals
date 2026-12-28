-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Partition
public import Parabolic.Sample
public import Parabolic.BumpCut
public import Parabolic.Testing

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Classical
noncomputable section
namespace Parabolic
variable {n k : ℕ} {C s : ℝ} {μ : Measure (Point (n+n))}

theorem group_partition (n : ℕ) :
    let δ := groupDiff n
    ∃ (N : ℕ) (B : ℝ), 0 < B ∧ ∀ (E : Set (Point (n+n))) (p : Point (n+n)),
    p ∈ E → ∀ R r : ℝ, 0 < R → 0 < r →
      ∃ (J : Finset (Point (n+n))) (θ τ : Point (n+n) → Point (n+n) → ℝ),
        (↑J : Set (Point (n+n))) ⊆ E ∩ closedBall δ p R ∧
        (∀ x, (J.filter (fun u => x ∈ closedBall δ u (2*r))).card ≤ N) ∧
        TimePartition δ J (E ∩ closedBall δ p R) r B N θ τ := by
  intro δ
  obtain ⟨N,hn⟩ := (group_homogeneous n).finite_net_partition gauge_groupDiff_comm
  obtain ⟨B,hB,hb⟩ := exists_group_bump_cut n
  refine ⟨N,B,hB,?_⟩
  intro E p hp R r hR hr
  obtain ⟨J,_,hJ,_,_,hov,ht⟩ := hn E p hp R r hR hr
  obtain ⟨φ,ψ,hrange,hone,hzero,hder,hsize,hlip,hlip',_⟩ := hb r hr
  have hnb : NetBumps δ J r B φ ψ :=
    ⟨fun u _ => hrange u,fun u _ x hx => hone u x (le_of_lt hx),
      fun u _ x hx => hzero u x hx.le,fun u _ => hder u,fun u _ => hsize u,
      fun u _ => hlip u,fun u _ => hlip' u⟩
  refine ⟨J,_,_,hJ,?_,ht B hB.le φ ψ hnb⟩
  intro x
  refine (Finset.card_le_card ?_).trans (hov x)
  intro y hy
  obtain ⟨hy,hd⟩ := Finset.mem_filter.mp hy
  refine Finset.mem_filter.mpr ⟨hy,?_⟩
  rw [gauge_groupDiff_comm]
  exact (show gauge (groupDiff n y x) ≤ 2*r from hd).trans (by linarith)

/-- Select the comparison points separately in the net balls. The constants
are independent of the truncation interval and of the local test ball. -/
theorem group_fitted_partition {S : Set (Measure (Point (n+n)))} {M : ℝ}
    (hc : Inputs.Cao43_44On n k S) (hn : 0 < n) (hk : k < n+n)
    (hs : s = (k:ℝ)+2) (hC : 0 < C) (hM : 0 < M) :
    let δ := groupDiff n
    ∃ (L A B : ℝ) (N : ℕ), 1000 ≤ L ∧ 0 < A ∧ 0 < B ∧
      ∀ μ ∈ S, ADR δ s C μ → Square δ μ s k M →
      ∀ p ∈ μ.support, ∀ R : ℝ, 0 < R → Below δ μ (R/2) →
        ∀ I : Finset ℤ, (∀ i ∈ I, dyadicRadius i ≤ R ∧ Below δ μ (L * dyadicRadius i)) →
        ∃ (J : ℤ → Finset (Point (n+n))) (θ τ : ℤ → Point (n+n) → Point (n+n) → ℝ)
          (a : ℤ → Point (n+n) → ℝ),
        (∀ i ∈ I, ∀ U ∈ J i, U ∈ μ.support ∩ closedBall δ p R ∧ 0 ≤ a i U ∧
          ∃ y ∈ μ.support ∩ ball δ U (dyadicRadius i), Inputs.PlaneFit δ μ k s y (dyadicRadius i) (a i U)) ∧
        (∀ i ∈ I, ∀ x, ((J i).filter (fun u => x ∈ closedBall δ u (2*dyadicRadius i))).card ≤ N) ∧
        (∀ i ∈ I, TimePartition δ (J i) (μ.support ∩ closedBall δ p R)
          (dyadicRadius i) B N (θ i) (τ i)) ∧
        (∑ i ∈ I, ∑ U ∈ J i, (dyadicRadius i)^s * (a i U)^2) ≤ A * R^s := by
  intro δ
  subst s
  obtain ⟨L,A,hL,hA,hf⟩ := hc hn hk C M hC hM
  obtain ⟨N,B,hB,hpart⟩ := group_partition n
  refine ⟨L,C * ((N:ℝ)+1) * A,B,N,hL,by positivity,hB,?_⟩
  intro μ hmem hμ hS p hp R hR hdiam I hI
  obtain ⟨e,he,henergy⟩ := hf μ hmem hμ hS
  choose J θ τ hJ hov ht using fun i => hpart μ.support p hp R _ hR (dyadic_pos i)
  have hD (i : ℤ) (hi : i ∈ I) : Below δ μ (dyadicRadius i) := by
    exact (hI i hi).2.mono (le_mul_of_one_le_left (dyadic_pos i).le (by linarith))
  have hov' (i : ℤ) (_ : i ∈ I) (x : Point (n+n)) :
      ((J i).filter (fun u => x ∈ ball δ u (dyadicRadius i))).card ≤ N := by
    refine (Finset.card_le_card ?_).trans (hov i x)
    intro y hy
    obtain ⟨hy,hd⟩ := Finset.mem_filter.mp hy
    exact Finset.mem_filter.mpr ⟨hy,(show gauge (δ y x) < dyadicRadius i from hd).le.trans
      (by linarith [dyadic_pos i] : dyadicRadius i ≤ 2 * dyadicRadius i)⟩
  obtain ⟨y,hy,hcost⟩ := hμ.sample_nets_pos (group_homogeneous n).continuous (group_triangle n)
    (fun i _ U hU => hJ i hU) (fun i hi => (hI i hi).1) hD hov'
    (by positivity) (henergy p hp R hR hdiam I hI)
  refine ⟨J,θ,τ,fun i U => e i (y i U),?_,fun i _ => hov i,fun i _ => ht i,?_⟩
  · intro i hi U hU
    have hy' := hy i hi U hU
    obtain ⟨hnn,hfit⟩ := he i (hI i hi).2 (y i U) hy'.1
    exact ⟨hJ i hU,hnn,y i U,hy',hfit⟩
  · rw [mul_assoc (C * ((N:ℝ)+1))]
    exact hcost

end Parabolic
