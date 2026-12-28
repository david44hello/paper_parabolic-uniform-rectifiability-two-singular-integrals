-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Definitions

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Parabolic

/-- Sum the square estimates of disjoint tops covering the support in
the testing ball. Extend the scale integral to R and bound the total
mass of the tops by the mass of the ball of radius D*r. -/
theorem top_cover {d k : ℕ} {μ : Measure (Point d)} {s A W D r R : ℝ}
    (_hs : 0 < s) (_hA : 0 < A) (hW : 0 < W) (hD : 0 < D)
    (hu : ∀ y t, 0 < t → μ (ball par y t) ≤ ENNReal.ofReal (A * t^s))
    (x : Point d) (hr : 0 < r) (hrR : r ≤ R) (I : Finset (Set (Point d)))
    (hm : ∀ S ∈ I, MeasurableSet S)
    (hd : (↑I : Set (Set (Point d))).PairwiseDisjoint id)
    (hsub : ∀ S ∈ I, S ⊆ ball par x (D*r))
    (hcover : μ.support ∩ ball par x r ⊆ ⋃ S ∈ I, S)
    (htop : ∀ S ∈ I, (∫⁻ p in S,
      (∫⁻ t in Ioo (0:ℝ) R, betaSq par μ s k p t / ENNReal.ofReal t) ∂μ) ≤
        ENNReal.ofReal W * μ S) :
    (∫⁻ p in ball par x r,
      (∫⁻ t in Ioo (0:ℝ) r, betaSq par μ s k p t / ENNReal.ofReal t) ∂μ) ≤
        ENNReal.ofReal ((W*A*D^s)*r^s) := by
  let F := fun p => ∫⁻ t in Ioo (0:ℝ) R, betaSq par μ s k p t / ENNReal.ofReal t
  have hae : ball par x r ≤ᵐ[μ] ⋃ S ∈ I, S := by
    filter_upwards [Measure.support_mem_ae (μ := μ)] with p hp
    exact fun hp' => hcover ⟨hp,hp'⟩
  have hmass : μ (⋃ S ∈ I, S) ≤ ENNReal.ofReal (A * (D*r)^s) :=
    (measure_mono (iUnion₂_subset hsub)).trans (hu x _ (mul_pos hD hr))
  calc
    _ ≤ ∫⁻ p in ball par x r, F p ∂μ :=
      lintegral_mono fun _ => lintegral_mono_set (Ioo_subset_Ioo_right hrR)
    _ ≤ ∫⁻ p in ⋃ S ∈ I, S, F p ∂μ := lintegral_mono_set' hae
    _ = ∑ S ∈ I, ∫⁻ p in S, F p ∂μ := lintegral_biUnion_finset hd hm F
    _ ≤ ∑ S ∈ I, ENNReal.ofReal W * μ S := Finset.sum_le_sum htop
    _ = ENNReal.ofReal W * μ (⋃ S ∈ I, S) := by
      rw [← Finset.mul_sum]
      exact congrArg (ENNReal.ofReal W * ·) (measure_biUnion_finset hd hm).symm
    _ ≤ ENNReal.ofReal W * ENNReal.ofReal (A * (D*r)^s) :=
      mul_le_mul_of_nonneg_left hmass zero_le
    _ = _ := by
      rw [← ENNReal.ofReal_mul hW.le, Real.mul_rpow hD.le hr.le]
      exact congrArg ENNReal.ofReal (by ring)

end Parabolic
