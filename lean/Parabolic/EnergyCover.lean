-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Poincare

@[expose] public section
open MeasureTheory Set
open scoped ENNReal Classical
noncomputable section
namespace Parabolic

variable {ι : Type*} {N : ℕ}

/-- Bounded overlap for lower integrals. Superadditivity allows an arbitrary
integrand, and only the members of the finite family need to be measurable. -/
theorem sum_setLIntegral_le_overlap {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (J : Finset ι) (U : ι → Set X) {V : Set X}
    (hU : ∀ i ∈ J, MeasurableSet (U i)) (hsub : ∀ i ∈ J, U i ⊆ V)
    (hover : ∀ x, (J.filter (fun i => x ∈ U i)).card ≤ N) (F : X → ℝ≥0∞) :
    (∑ i ∈ J, ∫⁻ x in U i, F x ∂μ) ≤ N * ∫⁻ x in V, F x ∂μ := by
  have hsum (I : Finset ι) :
      (∑ i ∈ I, ∫⁻ x in V, (U i).indicator F x ∂μ) ≤
        ∫⁻ x in V, ∑ i ∈ I, (U i).indicator F x ∂μ := by
    induction I using Finset.induction_on with
    | empty => simp
    | @insert i I hi ih =>
      simp only [Finset.sum_insert hi]
      exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)
  calc
    _ = ∑ i ∈ J, ∫⁻ x in V, (U i).indicator F x ∂μ := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [lintegral_indicator (hU i hi), Measure.restrict_restrict_of_subset (hsub i hi)]
    _ ≤ ∫⁻ x in V, ∑ i ∈ J, (U i).indicator F x ∂μ := hsum J
    _ ≤ ∫⁻ x in V, (N : ℝ≥0∞) * F x ∂μ := by
      refine lintegral_mono fun x => ?_
      simp only [Set.indicator, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hover x)) zero_le
    _ = _ := lintegral_const_mul' _ _ (by finiteness)

variable {d : ℕ}

/-- Enlarge the inner integration region first. Counting only the outer
variable then costs one factor of the multiplicity, including at infinite energy. -/
theorem heatEnergy_cover (μ : Measure (Point d)) (s : ℝ) (f : Point d → ℝ)
    (J : Finset ι) (U : ι → Set (Point d)) {V : Set (Point d)}
    (hU : ∀ i ∈ J, MeasurableSet (U i)) (hsub : ∀ i ∈ J, U i ⊆ V)
    (hover : ∀ x, (J.filter (fun i => x ∈ U i)).card ≤ N) :
    (∑ i ∈ J, heatEnergy μ s (U i) f) ≤ N * heatEnergy μ s V f := by
  let G := fun p q => ENNReal.ofReal ((f p - f q) ^ 2 * heat s (par p q))
  have hinner (i) (hi : i ∈ J) (p : Point d) :
      (∫⁻ q in U i, G p q ∂μ) ≤ ∫⁻ q in V, G p q ∂μ :=
    lintegral_mono_set (hsub i hi)
  unfold heatEnergy
  simp only [div_eq_mul_inv, ← Finset.sum_mul, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ zero_le
  refine le_trans ?_ (sum_setLIntegral_le_overlap J U hU hsub hover
    (fun p => ∫⁻ q in V, G p q ∂μ))
  exact Finset.sum_le_sum fun i hi => lintegral_mono (hinner i hi)

theorem heatEnergy_cover_univ (μ : Measure (Point d)) (s : ℝ) (f : Point d → ℝ)
    (J : Finset ι) (U : ι → Set (Point d))
    (hU : ∀ i ∈ J, MeasurableSet (U i))
    (hover : ∀ x, (J.filter (fun i => x ∈ U i)).card ≤ N) :
    (∑ i ∈ J, heatEnergy μ s (U i) f) ≤ N * heatEnergy μ s univ f :=
  heatEnergy_cover μ s f J U hU (fun _ _ => subset_univ _) hover

end Parabolic
