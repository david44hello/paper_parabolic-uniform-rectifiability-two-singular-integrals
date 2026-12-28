-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.GroupNet
public import Parabolic.LocalEstimate
public import Parabolic.Retained
public import Parabolic.GroupMax

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Classical
noncomputable section
namespace Parabolic
variable {n k : ℕ} {s C : ℝ} {μ : Measure (Point (n+n))}

/-- Section 3 local testing for the time derivative of the scalar primitive.
This includes the endpoint k = 0. -/
theorem scalar_retained_test {S : Set (Measure (Point (n+n)))} {M : ℝ}
    (hc : Inputs.Cao43_44On n k S) (hn : 0 < n) (hk : k < n+n)
    (hs : s = (k:ℝ)+2) (hC : 0 < C) (hM : 0 < M) :
    ∃ L W : ℝ, 1000 ≤ L ∧ 0 < W ∧ ∀ μ ∈ S, ADR (groupDiff n) s C μ →
      Square (groupDiff n) μ s k M → RetainedTest (groupDiff n) μ (scalarCut s) s L W := by
  have hp : 0 < s := by rw [hs]; positivity
  obtain ⟨L,A,B,N,hL,hA,_,hfit⟩ := group_fitted_partition hc hn hk hs hC hM
  obtain ⟨D,hD,hdata⟩ := local_scalar_estimate n hp hC B N
  obtain ⟨G,_,hg⟩ := (group_homogeneous n).upper_growth hp.le hC
  let Q := max D (max A G)
  have hd : D ≤ Q := le_max_left _ _
  have hq : 0 < Q := hD.trans_le hd
  have ha : A ≤ Q := le_trans (le_max_left _ _) (le_max_right _ _)
  have hG : G ≤ Q := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨L, recenterConstant Q N,hL,by unfold recenterConstant; positivity,?_⟩
  intro μ hmem hμ hS p hcenter R hR hdiam I hI
  obtain ⟨J,θ,τ,a,haU,hov,ht,hcost⟩ := hfit μ hmem hμ hS p hcenter R hR hdiam I
    (fun i hi => ⟨(hI i hi).1.trans (by linarith),(hI i hi).2⟩)
  let δ := groupDiff n
  let T := fun i U => closedBall δ U (2 * dyadicRadius i)
  let F := fun i => localScalar μ s (dyadicRadius i) (θ i) (τ i)
  let E := fun i U => ∫ x, F i U x ∂μ
  let Z := fun i U => normalizedZeta δ μ U (dyadicRadius i)
  let b := fun i U => min (a i U) 1
  have h (i : ℤ) (hi : i ∈ I) (U) (hu : U ∈ J i) :
      RecenterData δ μ U (T i U) s Q (dyadicRadius i) (b i U) (E i U) (F i U) (Z i U) := by
    obtain ⟨hU,hpos,y,hy,hf⟩ := haU i hi U hu
    have hb := (hI i hi).2.mono (le_mul_of_one_le_left (dyadic_pos i).le (by linarith))
    exact hdata Q hd μ hμ k _ _ (dyadic_pos i) hb hpos U hU.1 y hy hf _ _ _ _ (ht i hi) hu
  have henergy : (∑ i ∈ I, ∑ U ∈ J i, (dyadicRadius i)^s * (b i U)^2) ≤ Q * R^s := by
    refine le_trans ?_ (hcost.trans (mul_le_mul_of_nonneg_right ha (by positivity)))
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun U hU => ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (le_min (haU i hi U hU).2.1 zero_le_one) (min_le_left _ _) 2)
      (Real.rpow_nonneg (dyadic_pos i).le _)
  have hmass := (hg μ hμ p hcenter R hR).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hG (Real.rpow_nonneg hR.le s)))
  have hj := recenter_local_test (T := T) (F := F) (N := N) hq.le
    (Real.rpow_pos_of_pos hR s) h hov henergy hmass
  refine le_trans (le_of_eq (integral_congr_ae ?_)) hj
  have hmeas : MeasurableSet (ball δ p R) :=
    measurableSet_gauge_mem (measurable_uncurry_groupDiff n) measurableSet_Iio p
  filter_upwards [ae_restrict_mem hmeas, ae_restrict_of_ae (Measure.support_mem_ae (μ := μ))]
    with x hx hx'
  apply congrArg abs
  refine Finset.sum_congr rfl fun i hi => ?_
  have hmem : x ∈ μ.support ∩ closedBall δ p R :=
    ⟨hx',(show gauge (δ p x) < R from hx).le⟩
  rw [← dilated_scalarUnit s i]
  exact ((ht i hi).sum_multiply
    (groupConv μ (dilated s (dyadicRadius i) (scalarPrimitive s)))
    (groupConv μ (dilated s (dyadicRadius i) (scalarUnit s))) hmem).symm

theorem scalarCut_bound (n : ℕ) (hs : 0 < s) :
    ∃ B : ℝ, 0 < B ∧ ∀ i : ℤ, ∀ z : Point (n+n),
      |scalarCut s i z| ≤ B * dyadicRadius i ^ (-s) := by
  obtain ⟨B,hB,hk,_,_⟩ := scalarLower_bounds n s
  refine ⟨B,hB,?_⟩
  intro i z
  rcases le_or_gt (gauge z) (dyadicRadius i) with h | h
  · rw [scalarCut, scalarLower_eq_zero s (dyadic_pos i) h, abs_zero]
    exact mul_nonneg hB.le (Real.rpow_nonneg (dyadic_pos i).le _)
  have hz : z ≠ 0 := mt (gauge_eq_zero_iff z).mpr ((dyadic_pos i).trans h).ne'
  exact (group_size (hk _ (dyadic_pos i)) z hz).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos (dyadic_pos i) h.le (neg_nonpos.mpr hs.le)) hB.le)

/-- For n > 0, k < 2n, s = k+2 and C,M > 0, assume the plane and testing estimates
uniformly on S. The scalar annular bound is uniform on its s-ADR members with constant C and square bound M. -/
theorem uniform_group_scalar {S : Set (Measure (Point (n+n)))} {M : ℝ}
    (hc : Inputs.Cao43_44On n k S) (ha : Inputs.AH123On n S)
    (hn : 0 < n) (hk : k < n+n) (hs : s = (k:ℝ)+2) (hC : 0 < C) (hM : 0 < M) :
    ∃ P : ℝ, 0 < P ∧ ∀ μ ∈ S, ADR (groupDiff n) s C μ →
      Square (groupDiff n) μ s k M → Annular (groupDiff n) μ (scalar s) P := by
  have hp : 0 < s := by rw [hs]; positivity
  obtain ⟨L,A,hL,hA,ht⟩ := scalar_retained_test hc hn hk hs hC hM
  obtain ⟨B,_,hb⟩ := scalarCut_bound n hp
  have hz (i : ℤ) (z : Point (n+n)) (h : 2 * dyadicRadius i ≤ gauge z) :
      (scalarCut s (i+1) - scalarCut s i : Point (n+n) → ℝ) z = 0 := by
    rw [← dilated_scalarUnit s i]
    exact (scalar_profile s).vanish s (dyadic_pos i) h
  obtain ⟨W,hW,hw⟩ := (group_homogeneous n).uniform_doubledBallTest_of_retained
    (group_triangle n) hp hC B hL hA
  obtain ⟨P,hP,h⟩ := scalar_bound_of_tests ha hC hp hW
  exact ⟨P,hP,fun μ hmem hμ hS => h μ hmem hμ (hw μ hμ _
    (fun i => (scalarCut_continuous s i).measurable) hb hz (ht μ hmem hμ hS))⟩

/-- The scalar annular transform on the group, from the square estimate. -/
theorem scalar_group_forward (hc : Inputs.Cao43_44 n k) (ha : Inputs.AH123 n)
    (hn : 0 < n) (hk : k < n+n) (hs : s = (k:ℝ)+2)
    (hμ : ADR (groupDiff n) s C μ) (hS : StrongLemma (groupDiff n) μ s k) :
    Bounded (groupDiff n) μ (scalar s) := by
  obtain ⟨M,hM,h⟩ := hS
  obtain ⟨P,hP,hp⟩ := uniform_group_scalar (hc μ) (ha μ) hn hk hs hμ.positive hM
  exact ⟨P,hP,hp μ (mem_singleton μ) hμ h⟩

/-- Corollary 7.1. All geometric and analytic inputs from other papers
appear as hypotheses, including the two directions of Cao's Theorem 1.1. -/
theorem group_corollary (hf : Inputs.CaoForward) (hc : Inputs.CaoReverse)
    (hfit : ∀ n k, Inputs.Cao43_44 n k) (ha : ∀ n, 0 < n → Inputs.AH123 n)
    (hj : ∀ n, 0 < n → Inputs.ProductLimit (groupDiff n))
    (hl : ∀ n, 0 < n → Inputs.HLYY11i (groupDiff n)) : GroupTarget := by
  apply (group_iff_scalar_estimate hf hc hj hl).mpr
  intro n k hn hk δ s μ C hμ hS
  exact scalar_group_forward (hfit n k) (ha n hn) hn hk rfl hμ hS

end Parabolic
