-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddSelected
public import Parabolic.OddPartition
public import Parabolic.Retained

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

namespace Odd
open scoped Classical
variable {d k : ℕ} {s C M A B R : ℝ} {μ : Measure (Point d)} {p : Point d}
  {N : ℕ} {I : Finset ℤ}

/-- A finite family of scale-wise partitions, with an approximation error at
each center controlling both the discrepancy and the squared distance. -/
structure LocalGrid (μ : Measure (Point d)) (k : ℕ) (s A B : ℝ) (N : ℕ)
    (p : Point d) (R : ℝ) (I : Finset ℤ) where
  J : ℤ → Finset (Point d)
  θ : ℤ → Point d → Point d → ℝ
  τ : ℤ → Point d → Point d → ℝ
  e : ℤ → Point d → ℝ
  small : ∀ i ∈ I, dyadicRadius i ≤ R/100
  below : ∀ i ∈ I, Below par μ (2 * dyadicRadius i)
  centers : ∀ i ∈ I, ∀ U ∈ J i, U ∈ μ.support ∩ closedBall par p R
  sep : ∀ i ∈ I, (↑(J i) : Set (Point d)).Pairwise
    (fun x y => dyadicRadius i ≤ gauge (par x y))
  overlap : ∀ i ∈ I, ∀ x, ((J i).filter
    (fun U => x ∈ closedBall par U (10 * dyadicRadius i))).card ≤ N
  partition : ∀ i ∈ I, TimePartition par (J i) (μ.support ∩ closedBall par p R)
    (dyadicRadius i) B N (θ i) (τ i)
  test : ∀ i ∈ I, ∀ U ∈ J i, Test (dyadicRadius i) B (θ i U)
  nonneg : ∀ i ∈ I, ∀ U ∈ J i, 0 ≤ e i U
  fits : ∀ i ∈ I, ∀ U ∈ J i, ∃ (a : Space d) (P : Space k →ₗᵢ[ℝ] Space d) (c : ℝ),
    Fits par μ s U (dyadicRadius i) 90 A (e i U) a P c
  energy : (∑ i ∈ I, ∑ U ∈ J i, dyadicRadius i ^ s * (e i U) ^ 2) ≤
    A * ((N : ℝ) + 1) * R ^ s

theorem LocalGrid.below_one (G : LocalGrid μ k s A B N p R I) {i : ℤ} (hi : i ∈ I) :
    Below par μ (dyadicRadius i) := by
  obtain ⟨x,hx,y,hy,h⟩ := G.below i hi
  exact ⟨x,hx,y,hy,by linarith [dyadic_pos i]⟩

theorem LocalGrid.slice (G : LocalGrid μ k s A B N p R I) {i : ℤ} (hi : i ∈ I)
    {U : Point d} (hU : U ∈ G.J i) :
    Function.support (G.θ i U) ⊆ closedBall par U (2 * dyadicRadius i) :=
  (subset_tsupport _).trans ((G.partition i hi).support U hU).1

theorem local_grid (hc : Inputs.CaoBestOn d k (range (lifted (d := d))))
    (hk : k < d) (hs : s = (k : ℝ) + 2) (hC : 0 < C) (hM : 0 < M) :
    ∃ L A B : ℝ, 1000 ≤ L ∧ 0 < A ∧ 0 < B ∧ ∃ N : ℕ,
      ∀ μ : Measure (Point d), ADR par s C μ → Square par μ s k M →
      ∀ p ∈ μ.support, ∀ R : ℝ, 0 < R → Below par μ (R / 2) →
      ∀ I : Finset ℤ, (∀ i ∈ I, dyadicRadius i ≤ R/100 ∧ Below par μ (L * dyadicRadius i)) →
      Nonempty (LocalGrid μ k s A B N p R I) := by
  obtain ⟨L,A,hL,hA,hfit⟩ := selected_fits hc hk hs hC hM
  obtain ⟨B,hB,N,hnet⟩ := odd_partition d
  refine ⟨L,A,B,hL,zero_lt_one.trans_le hA,hB,N,?_⟩
  intro μ hμ hsq p hp R hR hD I hI
  choose J θ τ hcen hsep hov hpart htest using
    fun i => hnet μ.support p hp R (dyadicRadius i) hR (dyadic_pos i)
  have hbelow (i) (hi : i ∈ I) : Below par μ (2 * dyadicRadius i) := by
    obtain ⟨x,hx,y,hy,h⟩ := (hI i hi).2
    exact ⟨x,hx,y,hy,lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (show 2 ≤ L by linarith) (dyadic_pos i).le) h⟩
  have hover (i) (_ : i ∈ I) (x) :
      ((J i).filter (fun U => x ∈ ball par U (dyadicRadius i))).card ≤ N := by
    refine (Finset.card_le_card ?_).trans (hov i x)
    intro U hU
    obtain ⟨hu, hx⟩ := Finset.mem_filter.mp hU
    exact Finset.mem_filter.mpr ⟨hu, show gauge (par U x) ≤ 10 * dyadicRadius i by
      linarith [show gauge (par U x) < dyadicRadius i from hx, dyadic_pos i]⟩
  obtain ⟨e,he,hen⟩ := hfit μ hμ hsq p hp R hR hD I
    (fun i hi => ⟨by linarith [(hI i hi).1], (hI i hi).2⟩) N J
    (fun i _ _ hu => hcen i hu) hover
  exact ⟨⟨J, θ, τ, e, fun i hi => (hI i hi).1, hbelow, fun i _ _ hu => hcen i hu,
    fun i _ => hsep i, fun i _ => hov i, fun i _ => hpart i, fun i _ => htest i,
    fun i hi U hu => (he i hi U hu).1, fun i hi U hu => (he i hi U hu).2, hen⟩⟩

end Odd

end Parabolic
