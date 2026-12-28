-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddSelected
public import Parabolic.OddPartition
public import Parabolic.Retained
public import Parabolic.HOddPartition
public import Parabolic.HOddSelected

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic.Odd.Heis

open scoped Classical
variable {n k : ℕ} {s C M A B R : ℝ} {μ : Measure (Point (n+n))} {p : Point (n+n)}
  {N : ℕ} {I : Finset ℤ}

/-- A finite family of scale-wise partitions, with an approximation error at
each center controlling both the discrepancy and the squared distance. -/
structure LocalGrid (μ : Measure (Point (n+n))) (k : ℕ) (s A B : ℝ) (N : ℕ)
    (p : Point (n+n)) (R : ℝ) (I : Finset ℤ) where
  J : ℤ → Finset (Point (n+n))
  θ : ℤ → Point (n+n) → Point (n+n) → ℝ
  τ : ℤ → Point (n+n) → Point (n+n) → ℝ
  e : ℤ → Point (n+n) → ℝ
  small : ∀ i ∈ I, dyadicRadius i ≤ R/100
  below : ∀ i ∈ I, Below (groupDiff n) μ (2 * dyadicRadius i)
  centers : ∀ i ∈ I, ∀ U ∈ J i, U ∈ μ.support ∩ closedBall (groupDiff n) p R
  sep : ∀ i ∈ I, (↑(J i) : Set (Point (n+n))).Pairwise
    (fun x y => dyadicRadius i ≤ gauge ((groupDiff n) x y))
  overlap : ∀ i ∈ I, ∀ x, ((J i).filter
    (fun U => x ∈ closedBall (groupDiff n) U (10 * dyadicRadius i))).card ≤ N
  partition : ∀ i ∈ I, TimePartition (groupDiff n) (J i) (μ.support ∩ closedBall (groupDiff n) p R)
    (dyadicRadius i) B N (θ i) (τ i)
  test : ∀ i ∈ I, ∀ U ∈ J i, Test (dyadicRadius i) B (θ i U)
  nonneg : ∀ i ∈ I, ∀ U ∈ J i, 0 ≤ e i U
  fits : ∀ i ∈ I, ∀ U ∈ J i, ∃ (a : Space (n+n)) (P : Space k →ₗᵢ[ℝ] Space (n+n)) (c : ℝ),
    Fits (groupDiff n) μ s U (dyadicRadius i) 90 A (e i U) a P c
  energy : (∑ i ∈ I, ∑ U ∈ J i, dyadicRadius i ^ s * (e i U) ^ 2) ≤
    A * ((N : ℝ) + 1) * R ^ s

theorem LocalGrid.below_one (G : LocalGrid μ k s A B N p R I) {i : ℤ} (hi : i ∈ I) :
    Below (groupDiff n) μ (dyadicRadius i) := by
  obtain ⟨x,hx,y,hy,h⟩ := G.below i hi
  exact ⟨x,hx,y,hy,by linarith [dyadic_pos i]⟩

theorem LocalGrid.slice (G : LocalGrid μ k s A B N p R I) {i : ℤ} (hi : i ∈ I)
    {U : Point (n+n)} (hU : U ∈ G.J i) :
    Function.support (G.θ i U) ⊆ closedBall (groupDiff n) U (2 * dyadicRadius i) :=
  (subset_tsupport _).trans ((G.partition i hi).support U hU).1

theorem local_grid (hc : Inputs.CaoFits n k)
    (hk : k < n+n) (hs : s = (k : ℝ) + 2) (hC : 0 < C) (hM : 0 < M) :
    ∃ L A B : ℝ, 1000 ≤ L ∧ 0 < A ∧ 0 < B ∧ ∃ N : ℕ,
      ∀ μ : Measure (Point (n+n)), ADR (groupDiff n) s C μ → Square (groupDiff n) μ s k M →
      ∀ p ∈ μ.support, ∀ R : ℝ, 0 < R → Below (groupDiff n) μ (R / 2) →
      ∀ I : Finset ℤ, (∀ i ∈ I, dyadicRadius i ≤ R/100 ∧ Below (groupDiff n) μ (L * dyadicRadius i)) →
      Nonempty (LocalGrid μ k s A B N p R I) := by
  obtain ⟨L,A,hL,hA,hfit⟩ := selected_fits hc hk hs hC hM
  obtain ⟨B,hB,N,hnet⟩ := odd_partition n
  refine ⟨L,A,B,hL,zero_lt_one.trans_le hA,hB,N,?_⟩
  intro μ hμ hsq p hp R hR hD I hI
  choose J θ τ hcen hsep hov hpart htest using
    fun i => hnet μ.support p hp R (dyadicRadius i) hR (dyadic_pos i)
  have hbelow (i) (hi : i ∈ I) : Below (groupDiff n) μ (2 * dyadicRadius i) := by
    obtain ⟨x,hx,y,hy,h⟩ := (hI i hi).2
    exact ⟨x,hx,y,hy,lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (show 2 ≤ L by linarith) (dyadic_pos i).le) h⟩
  have hover (i) (_ : i ∈ I) (x) :
      ((J i).filter (fun U => x ∈ ball (groupDiff n) U (dyadicRadius i))).card ≤ N := by
    refine (Finset.card_le_card ?_).trans (hov i x)
    intro U hU
    obtain ⟨hu, hx⟩ := Finset.mem_filter.mp hU
    exact Finset.mem_filter.mpr ⟨hu, show gauge ((groupDiff n) U x) ≤ 10 * dyadicRadius i by
      linarith [show gauge ((groupDiff n) U x) < dyadicRadius i from hx, dyadic_pos i]⟩
  obtain ⟨e,he,hen⟩ := hfit μ hμ hsq p hp R hR hD I
    (fun i hi => ⟨by linarith [(hI i hi).1], (hI i hi).2⟩) N J
    (fun i _ _ hu => hcen i hu) hover
  exact ⟨⟨J, θ, τ, e, fun i hi => (hI i hi).1, hbelow, fun i _ _ hu => hcen i hu,
    fun i _ => hsep i, fun i _ => hov i, fun i _ => hpart i, fun i _ => htest i,
    fun i hi U hu => (he i hi U hu).1, fun i hi U hu => (he i hi U hu).2, hen⟩⟩


end Parabolic.Odd.Heis
