-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Profiles
public import Parabolic.AntisymmetricAH
public import Parabolic.BumpCut
public import Parabolic.ProjectionLimit

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Parabolic

variable {d n : ℕ} {r s B C L : ℝ}

/-- Parabolic dilation preserves the size and both difference constants. -/
theorem GroupKernelBounds.dilate {K : Point (n+n) → ℝ}
    (hK : GroupKernelBounds n s K B) (hr : 0 < r) :
    GroupKernelBounds n s (dilated s r K) B := by
  intro x y z hR hnear
  let T := scale r⁻¹ (d := n+n)
  have he (u v) : dilated s r K (groupDiff n u v) =
      r ^ (-s) * K (groupDiff n (T u) (T v)) := by
    unfold dilated T
    rw [(group_homogeneous n).dilate]
  have hd (u v) : gauge (groupDiff n (T u) (T v)) = r⁻¹ * gauge (groupDiff n u v) := by
    unfold T
    rw [(group_homogeneous n).dilate, gauge_scale (inv_pos.mpr hr)]
  have hri := inv_pos.mpr hr
  have hpow := Real.rpow_pos_of_pos hr (-s)
  obtain ⟨hsz, h₁, h₂⟩ := hK (T x) (T y) (T z)
    (by rw [hd]; exact mul_pos hri hR)
    (by rw [hd, hd, mul_div_assoc]; exact mul_le_mul_of_nonneg_left hnear hri.le)
  simp only [hd] at hsz h₁ h₂
  have hdiff (u v : ℝ) (h : ‖u - v‖ ≤ B * (r⁻¹ * gauge (groupDiff n x z)) *
      (r⁻¹ * gauge (groupDiff n x y)) ^ (-s - 1)) :
      ‖r ^ (-s) * u - r ^ (-s) * v‖ ≤
        B * gauge (groupDiff n x z) * gauge (groupDiff n x y) ^ (-s - 1) := by
    rw [← mul_sub, norm_mul, Real.norm_of_nonneg hpow.le]
    refine (mul_le_mul_of_nonneg_left h hpow.le).trans_eq ?_
    rw [Real.rpow_sub_one (mul_pos hri hR).ne', Real.rpow_sub_one hR.ne',
      Real.mul_rpow hri.le hR.le, Real.inv_rpow hr.le]
    field_simp
  simp only [he]
  refine ⟨?_, hdiff _ _ h₁, hdiff _ _ h₂⟩
  rw [norm_mul, Real.norm_of_nonneg hpow.le]
  refine (mul_le_mul_of_nonneg_left hsz hpow.le).trans_eq ?_
  rw [mul_left_comm, ← Real.mul_rpow hr.le (mul_pos hri hR).le, mul_inv_cancel_left₀ hr.ne']

namespace ProfileTests

variable {K J : Point (n+n) → ℝ}

/-- The existing homogeneous kernel theorem only needs C¹ regularity. -/
theorem kernel_bounds (hK : ContDiffOn ℝ ∞ K ({0}ᶜ : Set (Point (n+n))))
    (hscale : ∀ a : ℝ, 0 < a → ∀ z, K (scale a z) = a ^ (-s) * K z) :
    ∃ B : ℝ, 0 < B ∧ GroupKernelBounds n s K B := by
  apply group_kernel_bounds_of_homogeneous
  · intro z hz
    have hn : z ≠ 0 := mt (gauge_eq_zero_iff z).mpr hz.ne'
    exact (hK.contDiffAt (isOpen_compl_singleton.mem_nhds hn)).of_le (by simp)
  · exact hscale

/-- Restrict a smooth profile to the gauge ball of radius six. Scaling
this ball to radius one allows the fixed compact bump estimate to apply. -/
private theorem local_bounds (hJ : ContDiff ℝ ∞ J) :
    ∃ A : ℝ, 0 < A ∧ (∀ u, gauge u ≤ 6 → |J u| ≤ A) ∧
      ∀ u v, gauge u ≤ 6 → gauge v ≤ 6 → |J u - J v| ≤ A * gauge (groupDiff n u v) := by
  let F (z : Point (n+n)) := BumpCut.unitCut z * J (scale 6 z)
  have hs : ContDiff ℝ ∞ (scale 6 : Point (n+n) → Point (n+n)) := by unfold scale; fun_prop
  have hf : ContDiff ℝ ∞ F := BumpCut.smooth_unitCut.mul (hJ.comp hs)
  have hz (z : Point (n+n)) (h : 2 ≤ gauge z) : F z = 0 := by
    unfold F
    rw [(BumpCut.unit_zero h).1, zero_mul]
  obtain ⟨A, hA, hsize, hlip⟩ := BumpCut.profile_bounds F hf hz
  have h6 : (0 : ℝ) < 6 := by norm_num
  have he (z : Point (n+n)) (h : gauge z ≤ 6) : F (scale 6⁻¹ z) = J z := by
    have hc : gauge (scale 6⁻¹ z) ≤ 1 := by
      rw [gauge_scale (inv_pos.mpr h6), inv_mul_le_iff₀ h6, mul_one]
      exact h
    unfold F
    rw [BumpCut.unitCut_one hc, one_mul, scale_scale_inv h6]
  refine ⟨A, hA, fun u hu => by rw [← he u hu]; exact hsize _, ?_⟩
  intro u v hu hv
  have h := hlip (scale 6⁻¹ u) (scale 6⁻¹ v)
  rw [he u hu, he v hv, (group_homogeneous n).dilate, gauge_scale (inv_pos.mpr h6)] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (gauge_nonneg _) (by norm_num)) hA.le)

/-- On the scale of the transition, Lipschitz control of the profile
suffices. At larger separations both endpoints see the original kernel. -/
theorem unit_bounds (hs : 0 < s) (hB : 0 < B) (hK : GroupKernelBounds n s K B)
    (hJ : ContDiff ℝ ∞ J) (hmatch : ∀ z, 2 ≤ gauge z → J z = K z)
    (hparity : (∀ z, J (-z) = J z) ∨ (∀ z, J (-z) = -J z)) :
    ∃ D : ℝ, 0 < D ∧ GroupKernelBounds n s J D := by
  obtain ⟨A, hA, hsize, hlip⟩ := local_bounds hJ
  let D := max B (A * (4 : ℝ) ^ (s + 1))
  have hBD : B ≤ D := le_max_left _ _
  refine ⟨D, hB.trans_le hBD, ?_⟩
  intro x y z hR hnear
  have htri := group_triangle n x z y
  have hrev := group_triangle n z x y
  rw [gauge_groupDiff_comm z x] at hrev
  have hflip (u v : Point (n+n)) : ‖J (-u) - J (-v)‖ = ‖J u - J v‖ := by
    rcases hparity with h | h
    · rw [h u, h v]
    · rw [h u, h v, neg_sub_neg, norm_sub_rev]
  rw [groupDiff_comm_neg y x, groupDiff_comm_neg y z, hflip]
  by_cases hlarge : 4 ≤ gauge (groupDiff n x y)
  · have hx : 2 ≤ gauge (groupDiff n x y) := by linarith
    have hz : 2 ≤ gauge (groupDiff n z y) := by linarith only [hnear, htri, hlarge]
    rw [hmatch _ hx, hmatch _ hz]
    obtain ⟨h₀, h₁, _⟩ := hK.mono hBD x y z hR hnear
    exact ⟨h₀, h₁, h₁⟩
  have h4 := (not_le.mp hlarge).le
  have hx : gauge (groupDiff n x y) ≤ 6 := by linarith
  have hz : gauge (groupDiff n z y) ≤ 6 := by linarith only [hnear, hrev, h4]
  have hw (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ s + 1) :
      A ≤ D * gauge (groupDiff n x y) ^ (-t) := by
    rw [Real.rpow_neg hR.le, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hR _)]
    exact le_trans (mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow hR.le h4 ht).trans
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) ht')) hA.le) (le_max_right _ _)
  have hdiff := hlip _ _ hx hz
  rw [(group_homogeneous n).translate] at hdiff
  have h₁ := hdiff.trans (mul_le_mul_of_nonneg_right
    (hw (s + 1) (by positivity) le_rfl) (gauge_nonneg _))
  rw [show -(s + 1) = -s - 1 by ring, mul_right_comm] at h₁
  simp only [Real.norm_eq_abs]
  exact ⟨(hsize _ hx).trans (hw s hs.le (by linarith)), h₁, h₁⟩

/-- A bound on the profile itself, independent of parity and of its values
on the inner ball, follows from continuity and agreement at infinity. -/
private theorem bounded (hs : 0 < s) (hB : 0 < B) (hK : GroupKernelBounds n s K B)
    (hJ : Continuous J) (hmatch : ∀ z, 2 ≤ gauge z → J z = K z) :
    ∃ D : ℝ, 0 < D ∧ ∀ r : ℝ, 0 < r → ∀ z, |dilated s r J z| ≤ D * r ^ (-s) := by
  obtain ⟨A, hA⟩ := (isCompact_closedBall_par (0 : Point (n+n)) 2).exists_bound_of_continuousOn
    hJ.continuousOn
  have hu (z : Point (n+n)) : |J z| ≤ max B A := by
    by_cases hz : 2 ≤ gauge z
    · have h1 := one_le_two.trans hz
      have hn : z ≠ 0 := mt (gauge_eq_zero_iff z).mpr (zero_lt_one.trans_le h1).ne'
      rw [hmatch z hz]
      exact (group_size hK z hn).trans ((mul_le_of_le_one_right hB.le
        (Real.rpow_le_one_of_one_le_of_nonpos h1 (neg_nonpos.mpr hs.le))).trans
          (le_max_left _ _))
    · have hmem : z ∈ closedBall par 0 2 := by
        change gauge (par 0 z) ≤ 2
        rw [par, zero_sub, gauge_neg]
        exact (not_le.mp hz).le
      rw [← Real.norm_eq_abs]
      exact (hA z hmem).trans (le_max_right _ _)
  refine ⟨max B A, hB.trans_le (le_max_left _ _), ?_⟩
  intro r hr z
  rw [dilated, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _), mul_comm]
  exact mul_le_mul_of_nonneg_right (hu _) (Real.rpow_nonneg hr.le _)

end ProfileTests

variable {K J : Point (n+n) → ℝ}

/-- Uniform size at dyadic radii. Neither parity nor vanishing at the
origin is needed for this estimate. -/
theorem profileCut_bound (hs : 0 < s)
    (hK : ContDiffOn ℝ ∞ K ({0}ᶜ : Set (Point (n+n))))
    (hscale : ∀ a : ℝ, 0 < a → ∀ z, K (scale a z) = a ^ (-s) * K z)
    (hJ : Continuous J) (hmatch : ∀ z, 2 ≤ gauge z → J z = K z) :
    ∃ B : ℝ, 0 < B ∧ ∀ i : ℤ, ∀ z : Point (n+n),
      |dilated s (dyadicRadius i) J z| ≤ B * dyadicRadius i ^ (-s) := by
  obtain ⟨A, hA, hstd⟩ := ProfileTests.kernel_bounds hK hscale
  obtain ⟨B, hB, hbound⟩ := ProfileTests.bounded hs hA hstd hJ hmatch
  exact ⟨B, hB, fun i => hbound _ (dyadic_pos i)⟩

section Cuts

variable {F G H : Point d → ℝ}

theorem continuous_dilated (s r : ℝ) (hF : Continuous F) : Continuous (dilated s r F) := by
  have h : Continuous (scale r⁻¹ : Point d → Point d) := by unfold scale; fun_prop
  exact continuous_const.mul (hF.comp h)

/-- The unit matching conditions rescale to the two endpoints of a lower cut. -/
theorem dilated_lowerCut (hr : 0 < r)
    (hscale : ∀ a : ℝ, 0 < a → ∀ z, H (scale a z) = a ^ (-s) * H z)
    (hF : Continuous F) (hz : ∀ z, gauge z ≤ 1 → F z = 0)
    (hmatch : ∀ z, 2 ≤ gauge z → F z = H z)
    (hbound : ∀ z, |dilated s r F z| ≤ B * r ^ (-s)) :
    LowerCut s B r H (dilated s r F) := by
  refine ⟨(continuous_dilated s r hF).measurable, ?_, ?_, fun z _ _ => hbound z⟩
  · intro z h
    have h' : gauge (scale r⁻¹ z) ≤ 1 := by
      rw [gauge_scale (inv_pos.mpr hr), inv_mul_le_iff₀ hr, mul_one]
      exact h
    rw [dilated, hz _ h', mul_zero]
  · intro z h
    have h' : 2 ≤ gauge (scale r⁻¹ z) := by
      rw [gauge_scale (inv_pos.mpr hr), le_inv_mul_iff₀ hr, mul_comm r]
      exact h
    rw [dilated, hmatch _ h', hscale _ (inv_pos.mpr hr), Real.inv_rpow hr.le,
      ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hr _).ne', one_mul]

theorem LowerCut.eventually_zero (hF : LowerCut s B r H F) (hr : 0 < r) :
    ∀ᶠ z in 𝓝 0, F z = 0 := by
  have h0 : gauge (0 : Point d) < r := by rwa [gauge_zero]
  filter_upwards [(continuous_gauge.tendsto 0).eventually_lt_const h0] with z hz
  exact hF.vanish z hz.le

theorem LowerCut.sub_compact {t : ℝ} (hF : LowerCut s B r H F) (hG : LowerCut s B t H G) :
    HasCompactSupport (F - G) := by
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall_par (0 : Point d) (2 * max r t))
  intro z hz
  change gauge (par 0 z) ≤ 2 * max r t
  rw [par, zero_sub, gauge_neg]
  by_contra! hfar
  apply hz
  have hr := (mul_le_mul_of_nonneg_left (le_max_left r t) zero_le_two).trans hfar.le
  have ht := (mul_le_mul_of_nonneg_left (le_max_right r t) zero_le_two).trans hfar.le
  rw [Pi.sub_apply, hF.agree z hr, hG.agree z ht, sub_self]

private theorem dilated_sub_parity (s r t : ℝ)
    (hF : (∀ z, F (-z) = F z) ∨ (∀ z, F (-z) = -F z)) :
    let P := dilated s r F - dilated s t F
    (∀ z, P (-z) = P z) ∨ (∀ z, P (-z) = -P z) := by
  have he (a : ℝ) (z : Point d) : scale a (-z) = -scale a z := by simp [scale]
  intro P
  rcases hF with h | h
  · left
    intro z
    simp only [P, Pi.sub_apply, dilated, he, h]
  · right
    intro z
    simp only [P, Pi.sub_apply, dilated, he, h, mul_neg, neg_sub_neg, neg_sub]

end Cuts

/-- Uniform doubled-ball tests for all differences of dyadic profile cuts
give the sharp annular bound for K. The two T(1) inputs handle even and
odd profiles respectively, with the same profile at every scale. -/
theorem annular_of_profile_tests {S : Set (Measure (Point (n+n)))}
    (ha : Inputs.AH123On n S) (hb : Inputs.AH123AntiOn n S)
    (hC : 0 < C) (hs : 0 < s) (hL : 0 < L)
    (hK : ContDiffOn ℝ ∞ K ({0}ᶜ : Set (Point (n+n))))
    (hscale : ∀ a : ℝ, 0 < a → ∀ z, K (scale a z) = a ^ (-s) * K z)
    (hm : Measurable K) (hJ : ContDiff ℝ ∞ J)
    (hz : ∀ z, gauge z ≤ 1 → J z = 0) (hmatch : ∀ z, 2 ≤ gauge z → J z = K z)
    (hparity : (∀ z, J (-z) = J z) ∨ (∀ z, J (-z) = -J z)) :
    ∃ P : ℝ, 0 < P ∧ ∀ μ ∈ S, ADR (groupDiff n) s C μ →
      (∀ i j : ℤ, i < j → DoubledBallTest (groupDiff n) μ
        (dilated s (dyadicRadius j) J - dilated s (dyadicRadius i) J) L) →
      Annular (groupDiff n) μ K P := by
  obtain ⟨B, hB, hstd⟩ := ProfileTests.kernel_bounds hK hscale
  obtain ⟨A, hA, hunit⟩ := ProfileTests.unit_bounds hs hB hstd hJ hmatch hparity
  obtain ⟨D, _, hbound⟩ := ProfileTests.bounded hs hB hstd hJ.continuous hmatch
  let F := fun i : ℤ => dilated s (dyadicRadius i) J
  have hcut (i : ℤ) : LowerCut s (max B D) (dyadicRadius i) K (F i) := by
    refine dilated_lowerCut (dyadic_pos i) hscale hJ.continuous hz hmatch fun z => ?_
    exact (hbound _ (dyadic_pos i) z).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (dyadic_pos i).le _))
  obtain ⟨M, _, heven⟩ := group_testing ha hC hs (add_pos hA hA) hL
  obtain ⟨N, _, hodd⟩ := group_testing_odd hb hC hs (add_pos hA hA) hL
  obtain ⟨P, hP, hsharp⟩ := (group_homogeneous n).annular_of_dyadic
    gauge_groupDiff_comm hs hC (max B D) (max M N)
  refine ⟨P, hP, ?_⟩
  intro μ hmem hμ htest
  refine hsharp μ hμ K hm (group_size (hstd.mono (le_max_left B D))) F hcut ?_
  intro i j hij
  have hc : Continuous (F j - F i) :=
    (continuous_dilated s _ hJ.continuous).sub (continuous_dilated s _ hJ.continuous)
  have hcs := (hcut j).sub_compact (hcut i)
  have hvan : ∀ᶠ z in 𝓝 0, (F j - F i) z = 0 := by
    filter_upwards [(hcut j).eventually_zero (dyadic_pos j),
      (hcut i).eventually_zero (dyadic_pos i)] with z hj hi
    rw [Pi.sub_apply, hj, hi, sub_zero]
  have hblock : GroupKernelBounds n s (F j - F i) (A + A) :=
    (hunit.dilate (dyadic_pos j)).sub (hunit.dilate (dyadic_pos i))
  rcases dilated_sub_parity s (dyadicRadius j) (dyadicRadius i) hparity with h | h
  · exact (heven μ hmem hμ _ hc hcs hvan h hblock (htest i j hij)).mono (le_max_left _ _)
  · exact (hodd μ hmem hμ _ hc hcs hvan h hblock (htest i j hij)).mono (le_max_right _ _)

end Parabolic
