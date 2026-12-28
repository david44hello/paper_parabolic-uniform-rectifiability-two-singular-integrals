-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.GroupTriangle
public import Parabolic.TestMeasureExt
public import Parabolic.PlaneTestLift
public import Parabolic.BumpCut

@[expose] public section
open MeasureTheory Set Filter
open scoped ContDiff
noncomputable section
namespace Parabolic

variable {d : ℕ}

/-- Dilate the support into the radius-two ball so the smooth profile
estimate applies, then undo the dilation in the group distance. -/
theorem smooth_compact_group_lipschitz {f : Point (d+d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) :
    ∃ B : ℝ, 0 < B ∧ ∀ p q, |f p - f q| ≤ B * gauge (groupDiff d p q) := by
  obtain ⟨R, hR⟩ := hc.isCompact.bddAbove_image continuous_gauge.continuousOn
  let r := |R| + 1
  have hr : 0 < r := by unfold r; positivity
  have hrR : R < 2 * r := by unfold r; linarith [le_abs_self R, abs_nonneg R]
  let F := fun z : Point (d+d) => f (scale r z)
  have hscale : ContDiff ℝ ∞ (scale r : Point (d+d) → Point (d+d)) := by
    unfold scale
    fun_prop
  have hs : ContDiff ℝ ∞ F := hf.comp hscale
  have hz (z : Point (d+d)) (h : 2 ≤ gauge z) : F z = 0 := by
    by_contra hn
    have hmem : scale r z ∈ tsupport f := subset_tsupport f hn
    have hle : gauge (scale r z) ≤ R := hR (mem_image_of_mem gauge hmem)
    rw [gauge_scale hr] at hle
    linarith only [hle, hrR, mul_le_mul_of_nonneg_left h hr.le]
  obtain ⟨C, hC, _, hLip⟩ := BumpCut.profile_bounds F hs hz
  refine ⟨C / r, div_pos hC hr, ?_⟩
  intro p q
  have h := hLip (scale r⁻¹ p) (scale r⁻¹ q)
  unfold F at h
  rw [scale_scale_inv hr, scale_scale_inv hr, (group_homogeneous d).dilate,
    gauge_scale (inv_pos.mpr hr), ← mul_assoc, ← div_eq_mul_inv] at h
  exact h

variable {μ ν : Measure (Point (d+d))}

/-- Smooth compactly supported tests compare the masses of bounded open
sets by separating each compact subset from the complement. -/
private theorem group_test_open_le (hμ : μ.Regular) (hν : ν.Regular)
    (ht : ∀ f : Point (d+d) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      (∫ p, f p ∂μ) ≤ ∫ p, f p ∂ν)
    {U : Set (Point (d+d))} (ho : IsOpen U) (hb : Bornology.IsBounded U) :
    μ U ≤ ν U := by
  rw [ho.measure_eq_iSup_isCompact μ]
  refine iSup_le fun K => iSup_le fun hKU => iSup_le fun hK => ?_
  obtain ⟨f,hf,hrange,hs,h1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) ho hK.isClosed hKU
  have hc : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact hb.isCompact_closure
      (hs.subset.trans subset_closure)
  have h01 (p : Point (d+d)) : f p ∈ Icc (0:ℝ) 1 := hrange (mem_range_self p)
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
tests that are Lipschitz for the Heisenberg gauge. -/
theorem group_lip_measure_ext (hμ : μ.Regular) (hν : ν.Regular)
    (ht : ∀ f : Point (d+d) → ℝ, Continuous f → HasCompactSupport f →
      ∀ B : ℝ, 0 ≤ B → (∀ p q, |f p - f q| ≤ B * gauge (groupDiff d p q)) →
      (∫ p, f p ∂μ) = ∫ p, f p ∂ν) :
    μ = ν := by
  have he (f : Point (d+d) → ℝ) (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
      (∫ p, f p ∂μ) = ∫ p, f p ∂ν := by
    obtain ⟨B,hB,hLip⟩ := smooth_compact_group_lipschitz hf hc
    exact ht f hf.continuous hc B hB.le hLip
  apply Measure.OuterRegular.ext_isOpen_isBounded
  intro U ho hb
  exact le_antisymm
    (group_test_open_le hμ hν (fun f hf hc => (he f hf hc).le) ho hb)
    (group_test_open_le hν hμ (fun f hf hc => (he f hf hc).ge) ho hb)

end Parabolic
