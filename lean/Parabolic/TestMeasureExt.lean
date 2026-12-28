-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.PlaneTestLift

@[expose] public section
open MeasureTheory Set Filter
open scoped ContDiff
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ ν : Measure (Point d)}

/-- Smooth compactly supported tests compare the masses of bounded open
sets by separating each compact subset from the complement. -/
private theorem bounded_open_le_of_smooth_tests (hμ : μ.Regular) (hν : ν.Regular)
    (ht : ∀ f : Point d → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ p, f p ∂μ) ≤ ∫ p, f p ∂ν)
    {U : Set (Point d)} (ho : IsOpen U) (hb : Bornology.IsBounded U) :
    μ U ≤ ν U := by
  rw [ho.measure_eq_iSup_isCompact μ]
  refine iSup_le fun K => iSup_le fun hKU => iSup_le fun hK => ?_
  obtain ⟨f,hf,hrange,hs,h1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) ho hK.isClosed hKU
  have hc : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact hb.isCompact_closure
      (hs.subset.trans subset_closure)
  have h01 (p : Point d) : f p ∈ Icc (0:ℝ) 1 := hrange (mem_range_self p)
  have hi : Integrable f μ := hf.continuous.integrable_of_hasCompactSupport hc
  have hj : Integrable f ν := hf.continuous.integrable_of_hasCompactSupport hc
  have he := ENNReal.ofReal_le_ofReal (ht f hf hc)
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun p => (h01 p).1),
    ofReal_integral_eq_lintegral_ofReal hj (Eventually.of_forall fun p => (h01 p).1)] at he
  refine le_trans ?_ (he.trans ?_)
  · rw [← lintegral_indicator_one hK.measurableSet]
    apply lintegral_mono
    intro p
    by_cases hp : p ∈ K
    · simp [hp, (h1 p).mp hp]
    · simp [hp]
  · rw [← lintegral_indicator_one ho.measurableSet]
    apply lintegral_mono
    intro p
    by_cases hp : p ∈ U
    · rw [indicator_of_mem hp, Pi.one_apply, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (h01 p).2
    · have hz : f p = 0 := by
        apply Function.notMem_support.mp
        rwa [hs]
      simp [hp,hz]

/-- Regular measures are determined by compactly supported continuous
tests that are Lipschitz for the parabolic gauge. -/
theorem test_measure_ext (hμ : μ.Regular) (hν : ν.Regular)
    (ht : ∀ f : Point d → ℝ, Continuous f → HasCompactSupport f →
      ∀ B : ℝ, 0 ≤ B → (∀ p q, |f p - f q| ≤ B * gauge (par p q)) →
      (∫ p, f p ∂μ) = ∫ p, f p ∂ν) :
    μ = ν := by
  have he (f : Point d → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
      (∫ p, f p ∂μ) = ∫ p, f p ∂ν := by
    obtain ⟨B,hB,hLip⟩ := smooth_compact_par_lipschitz hf hc
    exact ht f hf.continuous hc B hB.le hLip
  apply Measure.OuterRegular.ext_isOpen_isBounded
  intro U ho hb
  exact le_antisymm
    (bounded_open_le_of_smooth_tests hμ hν (fun f hf hc => (he f hf hc).le) ho hb)
    (bounded_open_le_of_smooth_tests hν hμ (fun f hf hc => (he f hf hc).ge) ho hb)

end Parabolic
