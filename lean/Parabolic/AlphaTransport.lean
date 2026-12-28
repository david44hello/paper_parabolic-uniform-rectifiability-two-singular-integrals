-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.AlphaShift
public import Parabolic.AlphaJacobian
public import Parabolic.OddDescent

@[expose] public section
open MeasureTheory Set
open scoped RealInnerProductSpace
noncomputable section
namespace Parabolic

variable {d k : ℕ} {F : Space (d+d) →L[ℝ] Space d}
  {L : ℝ} {a : Space (d+d)} {U : Space k →ₗᵢ[ℝ] Space (d+d)} {v : Space k}

private theorem alphaShift_continuous (F : Space (d+d) →L[ℝ] Space d) :
    Continuous (alphaShift F) := by
  have h₁ : Continuous (fun q : Point (d+d) => F q.1) := F.continuous.comp continuous_fst
  have h₂ : Continuous (fun q : Point (d+d) => rotate q.1) :=
    continuous_rotate.comp continuous_fst
  exact h₁.prodMk (continuous_snd.add ((h₂.inner ((firstBlock d).continuous.comp h₁)).div_const 2))

private theorem alpha_chart_compact (a : Space (d+d)) (U : Space k →ₗᵢ[ℝ] Space (d+d))
    (L : ℝ) : IsCompact {z : Point k | gauge (a + U z.1, z.2) ≤ 5 * L} := by
  have h := (affineChart_isometry a U).isClosedEmbedding.isCompact_preimage
    (isCompact_closedBall_par 0 (5 * L))
  simpa only [closedBall, preimage_ofPred_eq, par, zero_sub, gauge_neg, affineChart] using h

/-- The projected parametrization and its volume factor are fixed before
the test function is chosen. The time translation may depend on the spatial
variable, so we use the Jacobian identity after splitting off that fiber. -/
private theorem alpha_projected_integral
    (hU : ∀ x : Space k, ‖x‖ ≤ 2 * ‖F (U x)‖) :
    ∃ P : Space k →ₗᵢ[ℝ] Space d, ∃ J : ℝ, 0 < J ∧
      ∀ (a : Space (d+d)) (f : Point d → ℝ), Continuous f → HasCompactSupport f →
      Integrable (fun z : Point k => f (alphaShift F (a + U z.1, z.2))) volume →
      (∫ z : Point k, f (alphaShift F (a + U z.1, z.2))) =
        J * ∫ z : Point k, f (F a + P z.1, z.2) := by
  let T := F.toLinearMap.comp U.toLinearMap
  have hinj : Function.Injective T := by
    intro x y h
    change F (U x) = F (U y) at h
    have ht := hU (x - y)
    rw [map_sub, map_sub, h, sub_self, norm_zero, mul_zero] at ht
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm ht (norm_nonneg _)))
  obtain ⟨P, J, hJ, hproj⟩ := projected_volume T hinj
  refine ⟨P, J, hJ, ?_⟩
  intro a f hf hk hi
  let b := fun x => inner ℝ (rotate (a + U x)) (firstBlock d (F (a + U x))) / 2
  have he (z : Point k) :
      alphaShift F (a + U z.1, z.2) = (F a + T z.1, z.2 + b z.1) := by
    apply Prod.ext
    · exact map_add F _ _
    · rfl
  have hchart := (affineChart_isometry (F a) P).isClosedEmbedding
  have hj : Integrable (fun z : Point k => f (F a + P z.1, z.2)) volume :=
    (hf.comp hchart.continuous).integrable_of_hasCompactSupport (hk.comp_isClosedEmbedding hchart)
  simp_rw [he] at hi ⊢
  rw [Measure.volume_eq_prod] at hi hj ⊢
  rw [integral_prod _ hi, integral_prod _ hj]
  exact hproj (F a) b f

private theorem alpha_integral_error {u w R : Point k → ℝ} {M : ℝ} {S : Set (Point k)}
    (hS : IsCompact S) (hu : Integrable u volume) (hw : Integrable w volume)
    (ho : ∀ z ∉ S, u z = w z) (hc : Continuous R)
    (hb : ∀ z, |u z - w z| ≤ M * R z) :
    |(∫ z, u z) - ∫ z, w z| ≤ M * ∫ z in S, R z := by
  have hz (z) (h : z ∉ S) : |u z - w z| = 0 := by rw [ho z h, sub_self, abs_zero]
  rw [← integral_sub hu hw]
  refine abs_integral_le_integral_abs.trans ?_
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, ← integral_const_mul]
  exact integral_mono (hu.sub hw).abs.integrableOn
    ((hc.continuousOn.integrableOn_compact hS).const_mul M) hb

/-- Transfer intrinsic tests to the ambient group. The extension and the
time-corrected projection agree on the first block, and their discrepancy
on the plane is bounded by the first-block distance inside gauge 5L. -/
theorem alpha_transport (F : Space (d+d) →L[ℝ] Space d)
    (hleft : ∀ x : Space d, F (firstBlock d x) = x) (hF : ‖F‖ ≤ 1)
    (L : ℝ) (hL : 1 ≤ L) (a : Space (d+d)) (U : Space k →ₗᵢ[ℝ] Space (d+d))
    (v : Space k) (hv : ‖a + U v‖ < 1) (hU : ∀ x : Space k, ‖x‖ ≤ 2 * ‖F (U x)‖) :
    ∃ P : Space k →ₗᵢ[ℝ] Space d, ∃ J : ℝ, 0 < J ∧
      ∀ f : Point d → ℝ, Continuous f → tsupport f ⊆ ball par 0 L →
      ∀ B : ℝ, 0 ≤ B → (∀ x y, |f x - f y| ≤ B * gauge (par x y)) →
      ∃ g : Point (d+d) → ℝ, Continuous g ∧ HasCompactSupport g ∧
        tsupport g ⊆ ball par 0 (10 * L) ∧
        (∀ x y, |g x - g y| ≤ 10 * B * gauge (groupDiff d x y)) ∧
        (∀ x, g (subgroup d x) = f x) ∧
        |(∫ z : Point k, g (a + U z.1, z.2)) -
          J * ∫ z : Point k, f (F a + P z.1, z.2)| ≤
          10 * B * ∫ z : Point k in {z | gauge (a + U z.1, z.2) ≤ 5 * L},
            ‖(a + U z.1) - firstBlock d (F (a + U z.1))‖ := by
  obtain ⟨P, J, hJ, hproj⟩ := alpha_projected_integral hU
  refine ⟨P, J, hJ, ?_⟩
  intro f hf hfs B hB hlip
  have hL₀ := zero_lt_one.trans_le hL
  obtain ⟨g, hg, hgs, hglip, hext⟩ := Odd.extend_test hL₀ hB hf hfs hlip
  have hfk : HasCompactSupport f :=
    (isCompact_closedBall_par 0 L).of_isClosed_subset (isClosed_tsupport f)
      (fun _ hz => (show gauge (par 0 _) < L from hfs hz).le)
  have hrad (q : Point (d+d)) (hq : q ∈ tsupport g) : gauge q < 2 * L := by
    have h : gauge (groupDiff d (subgroup d 0) q) < 2 * L := hgs hq
    have hz : subgroup d 0 = 0 := by simp [subgroup, linearChart]
    have hneg : groupDiff d 0 q = -q := by apply Prod.ext <;> simp [groupDiff]
    rwa [hz, hneg, gauge_neg] at h
  have hgs' : tsupport g ⊆ ball par 0 (10 * L) := by
    intro q hq
    change gauge (par 0 q) < 10 * L
    rw [par, zero_sub, gauge_neg]
    exact (hrad q hq).trans (by linarith)
  have hgk : HasCompactSupport g :=
    (isCompact_closedBall_par 0 (10 * L)).of_isClosed_subset (isClosed_tsupport g)
      (fun _ hz => (show gauge (par 0 _) < 10 * L from hgs' hz).le)
  refine ⟨g, hg, hgk, hgs', hglip, hext, ?_⟩
  let S := {z : Point k | gauge (a + U z.1, z.2) ≤ 5 * L}
  let u := fun z : Point k => g (a + U z.1, z.2)
  let w := fun z : Point k => f (alphaShift F (a + U z.1, z.2))
  let R := fun z : Point k => ‖(a + U z.1) - firstBlock d (F (a + U z.1))‖
  have hS : IsCompact S := alpha_chart_compact a U L
  have hchart := (affineChart_isometry a U).isClosedEmbedding
  have hu : Integrable u volume :=
    (hg.comp hchart.continuous).integrable_of_hasCompactSupport (hgk.comp_isClosedEmbedding hchart)
  have hws : Function.support w ⊆ S := by
    intro z hz
    have h : gauge (par 0 (alphaShift F (a + U z.1, z.2))) < L :=
      hfs (subset_tsupport f hz)
    rw [par, zero_sub, gauge_neg] at h
    exact alphaShift_bound hleft hL hv hF hU z h
  have hw : Integrable w volume :=
    (hf.comp ((alphaShift_continuous F).comp hchart.continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hS hws)
  have hout (z : Point k) (hz : z ∉ S) : u z = w z := by
    have hwz : w z = 0 := Function.notMem_support.mp fun hn => hz (hws hn)
    rw [hwz]
    by_contra hne
    exact hz ((hrad _ (subset_tsupport g hne)).le.trans (by linarith : 2 * L ≤ 5 * L))
  have hR : Continuous R := by unfold R; fun_prop
  rw [← hproj a f hf hfk hw]
  refine alpha_integral_error hS hu hw hout hR ?_
  intro z
  have hb := hglip (subgroup d (alphaShift F (a + U z.1, z.2))) (a + U z.1, z.2)
  rw [hext, alphaShift_dist, abs_sub_comm] at hb
  exact hb

end Parabolic
