-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.FiberPair
public import Parabolic.ProfileTests
public import Parabolic.CaoComponents

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

open scoped ContDiff
variable {d k n : ℕ} {s M C : ℝ}

theorem dilated_step (s : ℝ) (J : Point d → ℝ) (i : ℤ) :
    dilated s (dyadicRadius i) (dilated s (1/2) J - J) =
      dilated s (dyadicRadius (i+1)) J - dilated s (dyadicRadius i) J := by
  have he : dyadicRadius (i+1) = dyadicRadius i * (1/2) := by
    rw [dyadicRadius, dyadicRadius, neg_add, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),
      zpow_neg_one, one_div]
  have hm (a b : ℝ) (z : Point d) : scale b (scale a z) = scale (b*a) z := by
    simp [scale, smul_smul, mul_pow, mul_assoc]
  funext z
  simp only [Pi.sub_apply, dilated, he, hm, mul_inv_rev,
    Real.mul_rpow (dyadic_pos i).le (by norm_num : (0:ℝ) ≤ 1/2), mul_sub, mul_assoc]

/-- Uniform estimate on any family of measures with the three indicated outside
estimates. The two cancellation identities include the derivative of the cutoff. -/
theorem fiber_annular {S : Set (Measure (Point (n+n)))}
    (hc : Inputs.Cao43_44On n k S) (ha : Inputs.AH123On n S) (hb : Inputs.AH123AntiOn n S)
    (hn : 0 < n) (hk : k < n+n) (hs : s = (k:ℝ)+2) (hC : 0 < C) (hM : 0 < M)
    {K J G : Point (n+n) → ℝ}
    (hK : ContDiffOn ℝ ∞ K ({0}ᶜ : Set (Point (n+n))))
    (hscale : ∀ a : ℝ, 0 < a → ∀ z, K (scale a z) = a ^ (-s) * K z)
    (hm : Measurable K) (hJ : ContDiff ℝ ∞ J)
    (hz : ∀ z, gauge z ≤ 1 → J z = 0) (hmatch : ∀ z, 2 ≤ gauge z → J z = K z)
    (hparity : (∀ z, J (-z) = J z) ∨ (∀ z, J (-z) = -J z))
    (hG : FiberProfile G)
    (hd : ∀ x t, HasDerivAt (fun u => G (x,u)) ((dilated s (1/2) J - J) (x,t)) t)
    (hH : FiberProfile (dilated s (1/2) J - J)) :
    ∃ P : ℝ, 0 < P ∧ ∀ μ ∈ S, ADR (groupDiff n) s C μ →
      Square (groupDiff n) μ s k M → Annular (groupDiff n) μ K P := by
  have hp : 0 < s := by rw [hs]; positivity
  let D : FiberPair (n+n) := ⟨G,_,hG,hH,hd⟩
  let cuts := fun i => dilated s (dyadicRadius i) J
  obtain ⟨L,A,hL,hA,ht⟩ := D.retained cuts (dilated_step s J) hc hn hk hs hC hM
  obtain ⟨B,_,hbound⟩ := profileCut_bound hp hK hscale hJ.continuous hmatch
  have hv (i : ℤ) (z : Point (n+n)) (h : 2 * dyadicRadius i ≤ gauge z) :
      (cuts (i+1) - cuts i) z = 0 := by
    unfold cuts
    rw [← dilated_step]
    exact hH.vanish s (dyadic_pos i) h
  obtain ⟨W,hW,hw⟩ := (group_homogeneous n).uniform_doubledBallTest_of_retained
    (group_triangle n) hp hC B hL hA
  obtain ⟨P,hP,h⟩ := annular_of_profile_tests ha hb hC hp hW hK hscale hm hJ hz hmatch hparity
  exact ⟨P,hP,fun μ hmem hμ hS => h μ hmem hμ (hw μ hμ cuts
    (fun i => (continuous_dilated s (dyadicRadius i) hJ.continuous).measurable)
    hbound hv (ht μ hmem hμ hS))⟩

end Parabolic
