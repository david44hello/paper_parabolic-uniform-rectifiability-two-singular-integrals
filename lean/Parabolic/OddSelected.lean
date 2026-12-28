-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddDescent
public import Parabolic.Net
public import Parabolic.Sample
public import Parabolic.GroupNet

@[expose] public section
open MeasureTheory Set
open scoped ENNReal Classical
noncomputable section
namespace Parabolic.Odd

variable {d k : ℕ} {s C M : ℝ}

/-- Moving the center by less than one radius preserves both estimates
on the smaller ball, with the same plane and density. -/
theorem fits_recenter {μ : Measure (Point d)} {U y : Point d} {r A B e c : ℝ}
    {a : Space d} {P : Space k →ₗᵢ[ℝ] Space d}
    (h : Fits par μ s y r 100 B e a P c) (hy : y ∈ ball par U r)
    (hr : 0 < r) (hBA : B ≤ A) : Fits par μ s U r 90 A e a P c := by
  have hsub : ball par U (90 * r) ⊆ ball par y (100 * r) := by
    intro q hq
    refine (par_triangle y U q).trans_lt ?_
    rw [gauge_par_comm y U]
    linarith only [hr, show gauge (par U y) < r from hy,
      show gauge (par U q) < 90 * r from hq]
  obtain ⟨hc, hcB, hdist, ht⟩ := h
  exact ⟨hc, hcB.trans hBA, (lintegral_mono_set hsub).trans hdist,
    fun f hf hs => ht f hf (hs.trans hsub)⟩

/-- Sample the lifted fitting errors on the prescribed intrinsic nets and
transfer the selected minimizing planes back to their original centers. -/
theorem selected_fits (hc : Inputs.CaoBestOn d k (range (lifted (d := d))))
    (hk : k < d) (hs : s = (k : ℝ) + 2) (hC : 0 < C) (hM : 0 < M) :
    ∃ L A : ℝ, 1000 ≤ L ∧ 1 ≤ A ∧
      ∀ μ : Measure (Point d), ADR par s C μ → Square par μ s k M →
      ∀ p ∈ μ.support, ∀ R : ℝ, 0 < R → Below par μ (R / 2) →
      ∀ I : Finset ℤ, (∀ i ∈ I, dyadicRadius i ≤ R ∧ Below par μ (L * dyadicRadius i)) →
      ∀ N : ℕ, ∀ J : ℤ → Finset (Point d),
        (∀ i ∈ I, ∀ U ∈ J i, U ∈ μ.support ∩ closedBall par p R) →
        (∀ i ∈ I, ∀ x, ((J i).filter (fun U => x ∈ ball par U (dyadicRadius i))).card ≤ N) →
      ∃ e : ℤ → Point d → ℝ,
        (∀ i ∈ I, ∀ U ∈ J i, 0 ≤ e i U ∧
          ∃ (a : Space d) (P : Space k →ₗᵢ[ℝ] Space d) (c : ℝ),
            Fits par μ s U (dyadicRadius i) 90 A (e i U) a P c) ∧
        (∑ i ∈ I, ∑ U ∈ J i, dyadicRadius i ^ s * (e i U) ^ 2) ≤
          A * ((N : ℝ) + 1) * R ^ s := by
  obtain ⟨L, A, hL, hA, hfit⟩ := hc (by omega) (by omega) C M hC hM
  rw [← hs] at hfit
  have hL₀ : 0 < L := by linarith
  have hA₀ : 0 < A := by linarith
  refine ⟨10 * L, max A (100 * C * A), by linarith, hA.trans (le_max_left _ _), ?_⟩
  intro μ hμ hsq p hp R hR hdiam I hI N J hJ hov
  obtain ⟨E, hE, henergy⟩ := hfit (lifted μ) (mem_range_self μ) hμ.lifted hsq.lifted
  have hmem (x : Point d) (hx : x ∈ μ.support) : subgroup d x ∈ (lifted μ).support := by
    rw [support_lifted]
    exact mem_image_of_mem _ hx
  have hd (i : ℤ) (hi : i ∈ I) : Below (groupDiff d) (lifted μ) (10 * L * dyadicRadius i) :=
    (below_lifted μ _).mpr (hI i hi).2
  have hcost := henergy (subgroup d p) (hmem p hp) R hR ((below_lifted μ _).mpr hdiam)
    I (fun i hi => ⟨(hI i hi).1, hd i hi⟩)
  simp_rw [subgroup_lintegral] at hcost
  have hsmall (i : ℤ) (hi : i ∈ I) : Below par μ (dyadicRadius i) :=
    (hI i hi).2.mono (le_mul_of_one_le_left (dyadic_pos i).le (by linarith))
  let b (i : ℤ) (q : Point d) := E i (subgroup d q)
  obtain ⟨y, hy, hsum⟩ := hμ.sample_nets_pos (a := b) continuous_uncurry_par par_triangle
    hJ (fun i hi => (hI i hi).1) hsmall hov (by positivity : 0 < A * R ^ s) hcost
  refine ⟨fun i U => 10 * b i (y i U), ?_, ?_⟩
  · intro i hi U hU
    obtain ⟨hys, hyb⟩ := hy i hi U hU
    obtain ⟨hnn, hmin⟩ := hE i (hd i hi) _ (hmem _ hys)
    obtain ⟨a, P, hP⟩ := exists_lifted_minimizer hμ hk.le (y i U) (mul_pos hL₀ (dyadic_pos i))
    obtain ⟨c, hF⟩ := hmin _ _ hP
    exact ⟨mul_nonneg (by norm_num) hnn, a, P, c,
      fits_recenter (fits_of_lifted hF hnn (dyadic_pos i)) hyb (dyadic_pos i) (le_max_left _ _)⟩
  · calc
      _ = 100 * ∑ i ∈ I, ∑ U ∈ J i, dyadicRadius i ^ s * (b i (y i U)) ^ 2 := by
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun U _ => by ring
      _ ≤ 100 * (C * ((N : ℝ) + 1) * (A * R ^ s)) :=
        mul_le_mul_of_nonneg_left hsum (by norm_num)
      _ = 100 * C * A * ((N : ℝ) + 1) * R ^ s := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)

end Parabolic.Odd
