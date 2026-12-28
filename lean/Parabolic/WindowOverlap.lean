-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.LineMeasure
public import Parabolic.ShiftedTime

@[expose] public section
open MeasureTheory Set
open scoped Classical
noncomputable section
namespace Parabolic.TimeTent

variable {d N : ℕ} {μ : Measure (Point d)} {s C r w : ℝ}

/-- On the lifted support the local time of a point is its time coordinate. -/
theorem time_near_lifted {U q : Point (d + d)}
    (hU : U ∈ (lifted μ).support) (hq : q ∈ (lifted μ).support)
    (hne : q ∈ closedBall (groupDiff d) U (2 * r)) :
    |q.2 - U.2| ≤ r ^ 2 := by
  rw [support_lifted] at hU hq
  obtain ⟨u, _, rfl⟩ := hU
  obtain ⟨x, _, rfl⟩ := hq
  have ht := localTime_near hne
  rw [localTime_subgroup] at ht
  exact ht

/-- The overlap count only needs to be integrated on the support, where each
selected set is contained in the comparison set. -/
private theorem integral_overlap {X ι : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] {ν : Measure X} {f : X → ℝ}
    (hi : Integrable f ν) (hn : ∀ x, 0 ≤ f x)
    (I : Finset ι) (B : ι → Set X) {S : Set X} (hS : MeasurableSet S)
    (hB : ∀ i ∈ I, MeasurableSet (B i))
    (hsub : ∀ i ∈ I, ∀ x ∈ ν.support, x ∈ B i → x ∈ S)
    (hov : ∀ x, (I.filter (fun i => x ∈ B i)).card ≤ N) :
    (∑ i ∈ I, ∫ x in B i, f x ∂ν) ≤ (N : ℝ) * ∫ x in S, f x ∂ν := by
  have hint (i) (hiI : i ∈ I) : Integrable ((B i).indicator f) ν :=
    hi.indicator (hB i hiI)
  calc
    _ = ∫ x, ∑ i ∈ I, (B i).indicator f x ∂ν := by
      rw [integral_finsetSum I hint]
      exact Finset.sum_congr rfl fun i hiI => (integral_indicator (hB i hiI)).symm
    _ ≤ ∫ x, (N : ℝ) * S.indicator f x ∂ν := by
      refine integral_mono_ae (integrable_finsetSum I hint) ((hi.indicator hS).const_mul _) ?_
      filter_upwards [Measure.support_mem_ae (μ := ν)] with x hx
      by_cases hxs : x ∈ S
      · rw [indicator_of_mem hxs]
        simp only [Set.indicator, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hov x)) (hn x)
      · rw [indicator_of_notMem hxs, mul_zero]
        exact le_of_eq (Finset.sum_eq_zero fun i hiI =>
          indicator_of_notMem (fun h => hxs (hsub i hiI x hx h)) _)
    _ = _ := by rw [integral_const_mul, integral_indicator hS]

/-- Centers close to the time of a tent contribute at most the overlap
multiplicity times the mass in its window. -/
theorem window_overlap (hμ : ADR par s C μ) (J : Finset (Point (d + d)))
    (hJ : ∀ U ∈ J, U ∈ (lifted μ).support)
    (hov : ∀ x, (J.filter (fun U => x ∈ closedBall (groupDiff d) U (2 * r))).card ≤ N)
    (hr : 0 < r) (hw : r ^ 2 / 2 ≤ w) (j : ℤ) :
    (∑ U ∈ J, if |U.2 - (j : ℝ) * w| < 3 * r ^ 2 then
      (∫ q in closedBall (groupDiff d) U (2 * r), weight q ^ 2 ∂(lifted μ)) else 0) ≤
      (N : ℝ) * W (mass (lineMeasure (lifted μ)) w) j := by
  have : (lifted μ).Regular := hμ.lifted.regular
  have hw₀ : 0 < w := lt_of_lt_of_le (by positivity : 0 < r ^ 2 / 2) hw
  let I := J.filter (fun U => |U.2 - (j : ℝ) * w| < 3 * r ^ 2)
  let B (U : Point (d + d)) := closedBall (groupDiff d) U (2 * r)
  let S := {q : Point (d + d) | |q.2 - (j : ℝ) * w| ≤ 8 * w}
  have hS : MeasurableSet S :=
    measurableSet_le (measurable_snd.sub measurable_const).abs measurable_const
  have hB (U) (_ : U ∈ I) : MeasurableSet (B U) :=
    measurableSet_gauge_mem (group_homogeneous d).continuous.measurable measurableSet_Iic U
  have hsub (U) (hU : U ∈ I) (q) (hq : q ∈ (lifted μ).support) (hne : q ∈ B U) :
      q ∈ S := by
    obtain ⟨hUJ, ht⟩ := Finset.mem_filter.mp hU
    have htime := time_near_lifted (hJ U hUJ) hq hne
    change |q.2 - (j : ℝ) * w| ≤ 8 * w
    refine (abs_sub_le q.2 U.2 ((j : ℝ) * w)).trans ?_
    linarith
  have hcount (q) : (I.filter (fun U => q ∈ B U)).card ≤ N := by
    refine (Finset.card_le_card ?_).trans (hov q)
    intro U hU
    obtain ⟨hUI, hq⟩ := Finset.mem_filter.mp hU
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hUI).1, hq⟩
  rw [← Finset.sum_filter]
  exact (integral_overlap (integrable_weight_sq (lifted μ)) (fun _ => sq_nonneg _)
    I B hS hB hsub hcount).trans (mul_le_mul_of_nonneg_left
      (integral_weight_sq_le_W hμ.lifted hw₀ j) (Nat.cast_nonneg N))

end Parabolic.TimeTent
