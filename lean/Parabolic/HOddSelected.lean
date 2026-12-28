-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HOddBase
public import Parabolic.OddFit
public import Parabolic.GroupNet
public import Parabolic.Sample

@[expose] public section
open MeasureTheory Set
open scoped ENNReal Classical
noncomputable section
namespace Parabolic.Odd.Heis

variable {n k : ℕ} {s C M : ℝ}

/-- Moving the center by less than one radius preserves both estimates
on the smaller ball, with the same plane and density. -/
theorem fits_recenter {μ : Measure (Point (n+n))} {U y : Point (n+n)} {r A B e c : ℝ}
    {a : Space (n+n)} {P : Space k →ₗᵢ[ℝ] Space (n+n)}
    (h : Fits (groupDiff n) μ s y r 200 B e a P c)
    (hy : y ∈ ball (groupDiff n) U r)
    (hr : 0 < r) (hBA : B ≤ A) :
    Fits (groupDiff n) μ s U r 90 A e a P c := by
  have hsub : ball (groupDiff n) U (90 * r) ⊆ ball (groupDiff n) y (200 * r) := by
    intro q hq
    refine (group_triangle n y U q).trans_lt ?_
    rw [gauge_groupDiff_comm y U]
    linarith only [hr, show gauge (groupDiff n U y) < r from hy,
      show gauge (groupDiff n U q) < 90 * r from hq]
  obtain ⟨hc, hcB, hdist, ht⟩ := h
  exact ⟨hc, hcB.trans hBA, (lintegral_mono_set hsub).trans hdist,
    fun f hf hs => ht f hf (hs.trans hsub)⟩

/-- Sample the fitting errors on the prescribed group nets and transfer
the selected planes to the original centers. -/
theorem selected_fits (hc : Inputs.CaoFits n k)
    (hk : k < n+n) (hs : s = (k : ℝ) + 2) (hC : 0 < C) (hM : 0 < M) :
    ∃ L A : ℝ, 1000 ≤ L ∧ 1 ≤ A ∧
      ∀ μ : Measure (Point (n+n)), ADR (groupDiff n) s C μ → Square (groupDiff n) μ s k M →
      ∀ p ∈ μ.support, ∀ R : ℝ, 0 < R → Below (groupDiff n) μ (R / 2) →
      ∀ I : Finset ℤ,
        (∀ i ∈ I, dyadicRadius i ≤ R ∧ Below (groupDiff n) μ (L * dyadicRadius i)) →
      ∀ N : ℕ, ∀ J : ℤ → Finset (Point (n+n)),
        (∀ i ∈ I, ∀ U ∈ J i, U ∈ μ.support ∩ closedBall (groupDiff n) p R) →
        (∀ i ∈ I, ∀ x,
          ((J i).filter (fun U => x ∈ ball (groupDiff n) U (dyadicRadius i))).card ≤ N) →
      ∃ e : ℤ → Point (n+n) → ℝ,
        (∀ i ∈ I, ∀ U ∈ J i, 0 ≤ e i U ∧
          ∃ (a : Space (n+n)) (P : Space k →ₗᵢ[ℝ] Space (n+n)) (c : ℝ),
            Fits (groupDiff n) μ s U (dyadicRadius i) 90 A (e i U) a P c) ∧
        (∑ i ∈ I, ∑ U ∈ J i, dyadicRadius i ^ s * (e i U) ^ 2) ≤
          A * ((N : ℝ) + 1) * R ^ s := by
  obtain ⟨L, A, hL, hA, hfit⟩ := hc (by omega) hk C M hC hM
  rw [← hs] at hfit
  have hA₀ : 0 < A := by linarith
  refine ⟨10 * L, max A (C * A), by linarith, hA.trans (le_max_left _ _), ?_⟩
  intro μ hμ hsq p hp R hR hdiam I hI N J hJ hov
  obtain ⟨E, hE, henergy⟩ := hfit μ hμ hsq
  have hcost := henergy p hp R hR hdiam I hI
  have hsmall (i : ℤ) (hi : i ∈ I) : Below (groupDiff n) μ (dyadicRadius i) :=
    (hI i hi).2.mono (le_mul_of_one_le_left (dyadic_pos i).le (by linarith))
  obtain ⟨y, hy, hsum⟩ := hμ.sample_nets_pos (a := E)
    (group_homogeneous n).continuous (group_triangle n)
    hJ (fun i hi => (hI i hi).1) hsmall hov (by positivity : 0 < A * R ^ s) hcost
  refine ⟨fun i U => E i (y i U), ?_, ?_⟩
  · intro i hi U hU
    obtain ⟨hys, hyb⟩ := hy i hi U hU
    obtain ⟨hnn, a, P, c, hF⟩ := hE i (hI i hi).2 (y i U) hys
    exact ⟨hnn, a, P, c,
      Heis.fits_recenter hF hyb (dyadic_pos i) (le_max_left _ _)⟩
  · calc
      _ ≤ C * ((N : ℝ) + 1) * (A * R ^ s) := hsum
      _ = C * A * ((N : ℝ) + 1) * R ^ s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)

end Parabolic.Odd.Heis
