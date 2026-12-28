-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HOddBase
public import Parabolic.HOddKernel
public import Parabolic.HOddOuter
public import Parabolic.Retained
public import Parabolic.Net

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic.Odd.Heis

/-- Full-measure Heisenberg convolutions on the retained interval, tested on a small ball. -/
def SmallTest (n k : ℕ) (s C M L A T : ℝ) : Prop :=
  ∀ μ : Measure (Point (n+n)), ADR (groupDiff n) s C μ →
    Square (groupDiff n) μ s k M →
    ∀ p ∈ μ.support, ∀ R : ℝ, 0 < R → Below (groupDiff n) μ (R / 2) →
    ∀ a b : ℤ, a < b →
      (∀ i ∈ Finset.Ico a b, dyadicRadius i ≤ R / 100 ∧ Below (groupDiff n) μ (L * dyadicRadius i)) →
    ∀ H : ℤ → Point (n+n) → ℝ,
      (∀ i ∈ Finset.Ico a b, SmoothBlock A (H i) ∧ spatialOdd (H i) ∧
        ∀ z, gauge z ≤ 1 / 2 ∨ 2 ≤ gauge z → H i z = 0) →
      ((∀ i ∈ Finset.Ico a b, ∀ z, H i (-z) = -H i z) ∨
       (∀ i ∈ Finset.Ico a b, ∀ z, H i (-z) = H i z)) →
      (∫ x in ball (groupDiff n) p (R / 16),
        |∑ i ∈ Finset.Ico a b, Heis.conv μ (dilated s (dyadicRadius i) (H i)) x| ∂μ) ≤ T * R ^ s

variable {n k : ℕ} {s C M L A T G R : ℝ} {μ : Measure (Point (n+n))}
  {a b m : ℤ} {p : Point (n+n)} {J : Finset ℤ} {H : ℤ → Point (n+n) → ℝ}

private abbrev ShellFamily (A : ℝ) (J : Finset ℤ) (H : ℤ → Point (n+n) → ℝ) : Prop :=
  ∀ i ∈ J, SmoothBlock A (H i) ∧ spatialOdd (H i) ∧
    ∀ z, gauge z ≤ 1 / 2 ∨ 2 ≤ gauge z → H i z = 0

private abbrev SameParity (J : Finset ℤ) (H : ℤ → Point (n+n) → ℝ) : Prop :=
  (∀ i ∈ J, ∀ z, H i (-z) = -H i z) ∨ (∀ i ∈ J, ∀ z, H i (-z) = H i z)

private theorem widen_shell (h : ShellFamily A J H) :
    ∀ i ∈ J, SmoothBlock A (H i) ∧ ∀ z, gauge z ≤ 1 / 4 ∨ 4 ≤ gauge z → H i z = 0 := by
  intro i hi
  refine ⟨(h i hi).1, fun z hz => (h i hi).2.2 z ?_⟩
  exact hz.imp (fun hl => by linarith) (fun hu => by linarith)

private theorem restrict_parity {I : Finset ℤ} (h : SameParity J H) (hi : I ⊆ J) :
    SameParity I H :=
  h.imp (fun ho i hmem => ho i (hi hmem)) (fun he i hmem => he i (hi hmem))

private theorem sum_parity (s : ℝ) (h : SameParity J H) :
    (∀ z, blockSum s J H (-z) = blockSum s J H z) ∨
    (∀ z, blockSum s J H (-z) = -blockSum s J H z) := by
  have hn (r : ℝ) (z : Point (n+n)) : scale r (-z) = -scale r z := by
    apply Prod.ext <;> simp [scale]
  rcases h with ho | he
  · right
    intro z
    rw [blockSum, blockSum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => by rw [dilated, dilated, hn, ho i hi, mul_neg]
  · left
    intro z
    exact Finset.sum_congr rfl fun i hi => by rw [dilated, dilated, hn, he i hi]

/-- Clamp the rounded radius to the interval. Every retained radius is at most
R/(2L), and the omitted radii have the common lower bound R/(4L). -/
private theorem split_interval (hL : 1000 ≤ L) (hR : 0 < R)
    (hD : Below (groupDiff n) μ (R / 2)) (hab : a ≤ b) :
    ∃ m : ℤ, a ≤ m ∧ m ≤ b ∧
      (∀ i ∈ Finset.Ico a m, R / (4 * L) ≤ dyadicRadius i) ∧
      ∀ i ∈ Finset.Ico m b, dyadicRadius i ≤ R / 100 ∧ Below (groupDiff n) μ (L * dyadicRadius i) := by
  have hl : 0 < L := by linarith
  have hr : 0 < R / (4 * L) := by positivity
  obtain ⟨_, j, _, hj, hj', _, _⟩ := exists_dyadic_endpoints hr (lt_add_one _)
  let m := min b (max a j)
  refine ⟨m, le_min hab (le_max_left _ _), min_le_left _ _, ?_, ?_⟩
  · intro i hi
    obtain ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp hi
    exact hj.trans (Retained.radius_anti (by unfold m at hi₂; omega))
  · intro i hi
    obtain ⟨hi₁, hi₂⟩ := Finset.mem_Ico.mp hi
    have hi' := (Retained.radius_anti (show j ≤ i by unfold m at hi₁; omega)).trans hj'.le
    have hb : L * dyadicRadius i ≤ R / 2 := by
      refine (mul_le_mul_of_nonneg_left hi' hl.le).trans (le_of_eq ?_)
      field_simp
      ring
    refine ⟨?_, hD.mono hb⟩
    linarith [mul_le_mul_of_nonneg_right hL (dyadic_pos i).le, dyadic_pos i]

/-- Testing on support-centered sixteenth balls suffices for the whole ball.
All the small balls lie in the double, where integrability is available. -/
private theorem small_cover_bound (n : ℕ) :
    ∃ N : ℝ, 0 < N ∧ ∀ (μ : Measure (Point (n+n))) (p : Point (n+n)), p ∈ μ.support →
      ∀ R : ℝ, 0 < R → ∀ (F : Point (n+n) → ℝ) (B : ℝ), 0 ≤ B → (∀ x, 0 ≤ F x) →
      IntegrableOn F (ball (groupDiff n) p (2 * R)) μ →
      (∀ y ∈ μ.support ∩ closedBall (groupDiff n) p R, (∫ x in ball (groupDiff n) y (R / 16), F x ∂μ) ≤ B) →
      (∫ x in ball (groupDiff n) p R, F x ∂μ) ≤ N * B := by
  obtain ⟨N, hpack⟩ := (group_homogeneous n).packing_bound gauge_groupDiff_comm
    (by norm_num : (0 : ℝ) < 16)
  refine ⟨(N : ℝ) + 1, by positivity, ?_⟩
  intro μ p hp R hR F B hB hF hint htest
  obtain ⟨I, _, hI, hsep, hcov⟩ := (group_homogeneous n).exists_separated_net gauge_groupDiff_comm
    hp hR (by positivity : 0 < R / 16)
  have hcard : I.card ≤ N := by
    apply hpack p (R / 16) (by positivity) I _ hsep
    rw [show 16 * (R / 16) = R by ring]
    exact fun y hy => (hI hy).2
  let U (y : Point (n+n)) := ball (groupDiff n) y (R / 16)
  have hm (y : Point (n+n)) : MeasurableSet (U y) := Retained.ball_meas (group_homogeneous n) _ _
  have hi (y : Point (n+n)) (hy : y ∈ I) : Integrable ((U y).indicator F) μ := by
    apply (integrable_indicator_iff (hm y)).mpr
    refine hint.mono_set fun x hx => (group_triangle n p y x).trans_lt ?_
    linarith [show gauge (groupDiff n p y) ≤ R from (hI hy).2,
      show gauge (groupDiff n y x) < R / 16 from hx]
  have hip : Integrable ((ball (groupDiff n) p R).indicator F) μ := by
    apply (integrable_indicator_iff (Retained.ball_meas (group_homogeneous n) p R)).mpr
    exact hint.mono_set fun _ hx => lt_trans hx (by linarith : R < 2 * R)
  calc
    _ = ∫ x, (ball (groupDiff n) p R).indicator F x ∂μ :=
      (integral_indicator (Retained.ball_meas (group_homogeneous n) p R)).symm
    _ ≤ ∫ x, ∑ y ∈ I, (U y).indicator F x ∂μ := by
      refine integral_mono_ae hip (integrable_finsetSum I hi) ?_
      filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
      have hn (y : Point (n+n)) (_ : y ∈ I) : 0 ≤ (U y).indicator F x :=
        indicator_nonneg (fun w _ => hF w) x
      by_cases hxp : x ∈ ball (groupDiff n) p R
      · obtain ⟨y, hy, hxy⟩ := hcov x ⟨hx, (show gauge (groupDiff n p x) < R from hxp).le⟩
        rw [indicator_of_mem hxp]
        exact (le_of_eq (indicator_of_mem (show x ∈ U y from hxy) F).symm).trans
          (Finset.single_le_sum hn hy)
      · rw [indicator_of_notMem hxp]
        exact Finset.sum_nonneg hn
    _ = ∑ y ∈ I, ∫ x in U y, F x ∂μ := by
      rw [integral_finsetSum I hi]
      exact Finset.sum_congr rfl fun y _ => integral_indicator (hm y)
    _ ≤ ∑ _y ∈ I, B := Finset.sum_le_sum fun y hy => htest y (hI hy)
    _ = (I.card : ℝ) * B := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr hcard).trans (le_add_of_nonneg_right zero_le_one)) hB

private theorem local_sum_integrable (hs : 0 < s) (hA : 0 < A)
    (hH : ShellFamily A (Finset.Ico a b) H) {U : Set (Point (n+n))} (hU : μ U < ⊤) :
    (∀ x, IntegrableOn (fun y => blockSum s (Finset.Ico a b) H (groupDiff n x y)) U μ) ∧
      IntegrableOn (fun x => |∫ y in U, blockSum s (Finset.Ico a b) H (groupDiff n x y) ∂μ|) U μ := by
  have hc := blockSum_continuous s (fun i hi => (hH i hi).1)
  have hb := blockSum_coarse hs hA (widen_shell hH) (dyadic_pos b)
    (fun i hi => Retained.radius_anti (Finset.mem_Ico.mp hi).2.le)
  exact (group_homogeneous n).local_test_integrable hc.measurable hb hU hU

/-- For retained scales the convolution on each covering ball sees no points
outside the double of the original ball. -/
private theorem retained_conv_eq (s : ℝ) (hH : ShellFamily A J H)
    (hr : ∀ i ∈ J, dyadicRadius i ≤ R / 100)
    (hU : μ (ball (groupDiff n) p (2 * R)) < ⊤) {y x : Point (n+n)}
    (hy : y ∈ closedBall (groupDiff n) p R) (hx : x ∈ ball (groupDiff n) y (R / 16)) :
    (∫ q in ball (groupDiff n) p (2 * R), blockSum s J H (groupDiff n x q) ∂μ) =
      ∑ i ∈ J, Heis.conv μ (dilated s (dyadicRadius i) (H i)) x := by
  have hi (i : ℤ) (hi : i ∈ J) :
      IntegrableOn (fun q => dilated s (dyadicRadius i) (H i) (groupDiff n x q))
        (ball (groupDiff n) p (2 * R)) μ := by
    have hc := continuous_dilated s (dyadicRadius i) (hH i hi).1.smooth.continuous
    have hb (z : Point (n+n)) : |dilated s (dyadicRadius i) (H i) z| ≤
        dyadicRadius i ^ (-s) * A := by
      have hp := Real.rpow_nonneg (dyadic_pos i).le (-s)
      rw [dilated, abs_mul, abs_of_nonneg hp]
      exact mul_le_mul_of_nonneg_left ((hH i hi).1.bound _) hp
    exact ((group_homogeneous n).local_test_integrable hc.measurable hb hU hU).1 x
  unfold blockSum
  rw [integral_finsetSum J hi]
  refine Finset.sum_congr rfl fun i hi => ?_
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro q hq
  have hq' : 2 * R ≤ gauge (groupDiff n p q) := le_of_not_gt hq
  have hg : 2 ≤ gauge (scale (dyadicRadius i)⁻¹ (groupDiff n x q)) := by
    rw [gauge_scale (inv_pos.mpr (dyadic_pos i)), le_inv_mul_iff₀ (dyadic_pos i)]
    linarith [show gauge (groupDiff n p y) ≤ R from hy, show gauge (groupDiff n y x) < R / 16 from hx,
      group_triangle n p y x, group_triangle n p x q, hr i hi, dyadic_pos i]
  rw [dilated, (hH i hi).2.2 _ (Or.inr hg), mul_zero]

/-- Pass from the small test to the restricted integral on the full ball.
The interval is allowed to be empty after the split. -/
private theorem retained_estimate (hs : 0 < s) (hA : 0 < A) (hT : 0 < T)
    (ht : Heis.SmallTest n k s C M L A T) :
    ∃ V : ℝ, 0 < V ∧ ∀ μ : Measure (Point (n+n)), ADR (groupDiff n) s C μ →
      Square (groupDiff n) μ s k M →
      ∀ p ∈ μ.support, ∀ R : ℝ, 0 < R → Below (groupDiff n) μ (R / 2) → μ (ball (groupDiff n) p (2 * R)) < ⊤ →
      ∀ a b : ℤ, (∀ i ∈ Finset.Ico a b,
        dyadicRadius i ≤ R / 100 ∧ Below (groupDiff n) μ (L * dyadicRadius i)) →
      ∀ H : ℤ → Point (n+n) → ℝ, ShellFamily A (Finset.Ico a b) H →
        SameParity (Finset.Ico a b) H →
        (∫ x in ball (groupDiff n) p R, |∫ q in ball (groupDiff n) p (2 * R),
          blockSum s (Finset.Ico a b) H (groupDiff n x q) ∂μ| ∂μ) ≤ V * R ^ s := by
  obtain ⟨N, hN, hcov⟩ := small_cover_bound n
  refine ⟨N * T, mul_pos hN hT, ?_⟩
  intro μ hμ hsq p hp R hR hD hU a b hr H hH hpar
  by_cases hab : a < b
  · rw [mul_assoc]
    refine hcov μ p hp R hR _ _ (by positivity) (fun _ => abs_nonneg _)
      (local_sum_integrable hs hA hH hU).2 ?_
    intro y hy
    refine le_trans (le_of_eq ?_) (ht μ hμ hsq y hy.1 R hR hD a b hab hr H hH hpar)
    refine setIntegral_congr_fun (Retained.ball_meas (group_homogeneous n) _ _) ?_
    intro x hx
    exact congrArg abs (retained_conv_eq s hH (fun i hi => (hr i hi).1) hU hy.2 hx)
  · simp only [Finset.Ico_eq_empty_of_le (le_of_not_gt hab), blockSum, Finset.sum_empty,
      integral_zero, abs_zero]
    positivity

/-- Coarse shells are estimated together by the common lower radius. -/
private theorem coarse_row (hs : 0 < s) (hA : 0 < A) (hL : 0 < L)
    (hR : 0 < R) (hU : μ (ball (groupDiff n) p (2 * R)) < ⊤)
    (hmass : μ.real (ball (groupDiff n) p (2 * R)) ≤ G * (2 * R) ^ s)
    (hH : ShellFamily A J H) (hr : ∀ i ∈ J, R / (4 * L) ≤ dyadicRadius i) (x : Point (n+n)) :
    |∫ q in ball (groupDiff n) p (2 * R), blockSum s J H (groupDiff n x q) ∂μ| ≤
      7 * A * G * (8 * L) ^ s := by
  let r := R / (4 * L)
  have hpos : 0 < r := by unfold r; positivity
  have hb := blockSum_coarse hs hA (widen_shell hH) hpos hr
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const hU (fun q _ => hb (groupDiff n x q))).trans ?_
  calc
    _ ≤ 7 * A * r ^ (-s) * (G * (2 * R) ^ s) := mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = 7 * A * G * (2 * R / r) ^ s := by
      rw [Real.div_rpow (by positivity) hpos.le, Real.rpow_neg hpos.le, div_eq_mul_inv]
      ring
    _ = _ := by
      have he : 2 * R / r = 8 * L := by unfold r; field_simp; ring
      rw [he]

private theorem split_row (hs : 0 < s) (hA : 0 < A)
    {U : Set (Point (n+n))} (hU : μ U < ⊤) (ham : a ≤ m) (hmb : m ≤ b)
    (hc : ShellFamily A (Finset.Ico a m) H) (hf : ShellFamily A (Finset.Ico m b) H)
    (x : Point (n+n)) :
    (∫ q in U, blockSum s (Finset.Ico a b) H (groupDiff n x q) ∂μ) =
      (∫ q in U, blockSum s (Finset.Ico a m) H (groupDiff n x q) ∂μ) +
      (∫ q in U, blockSum s (Finset.Ico m b) H (groupDiff n x q) ∂μ) := by
  rw [← integral_add ((local_sum_integrable hs hA hc hU).1 x)
    ((local_sum_integrable hs hA hf hU).1 x)]
  refine integral_congr_ae (Eventually.of_forall fun q => ?_)
  simp only [blockSum, ← Finset.Ico_union_Ico_eq_Ico ham hmb,
    Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive a m b)]

/-- The retained tests give a uniform doubled-ball test on the original interval.
Large testing radii are handled by replacing the ball and its double by full
measure balls at an interior radius. -/
theorem SmallTest.doubledBallTest (ht : Heis.SmallTest n k s C M L A T)
    (hs : 0 < s) (hC : 0 < C) (hL : 1000 ≤ L) (hA : 0 < A) (hT : 0 < T) :
    ∃ W : ℝ, 0 < W ∧ ∀ μ : Measure (Point (n+n)), ADR (groupDiff n) s C μ →
      Square (groupDiff n) μ s k M →
      ∀ (a b : ℤ) (H : ℤ → Point (n+n) → ℝ),
        (∀ i ∈ Finset.Ico a b, SmoothBlock A (H i) ∧ spatialOdd (H i) ∧
          ∀ z, gauge z ≤ 1 / 2 ∨ 2 ≤ gauge z → H i z = 0) →
        ((∀ i ∈ Finset.Ico a b, ∀ z, H i (-z) = -H i z) ∨
         (∀ i ∈ Finset.Ico a b, ∀ z, H i (-z) = H i z)) →
        DoubledBallTest (groupDiff n) μ (blockSum s (Finset.Ico a b) H) W := by
  obtain ⟨G, hG, hg⟩ := (group_homogeneous n).upper_growth hs.le hC
  obtain ⟨V, hV, hret⟩ := retained_estimate hs hA hT ht
  have hl : 0 < L := by linarith
  let W := 7 * A * G * (8 * L) ^ s
  have hW : 0 < W := by unfold W; positivity
  refine ⟨W + V * ((2 : ℝ) ^ s * C), by positivity, ?_⟩
  intro μ hμ hsq a b H hH hpar
  refine Retained.of_interior hμ.diameter ?_
  intro p hp R hR hD
  by_cases hab : a ≤ b
  case neg =>
    simp only [Finset.Ico_eq_empty_of_le (le_of_not_ge hab), blockSum, Finset.sum_empty,
      integral_zero, abs_zero]
    exact mul_nonneg (by positivity) measureReal_nonneg
  let S := ball (groupDiff n) p R
  let U := ball (groupDiff n) p (2 * R)
  have hsub : S ⊆ U := fun _ hx => lt_trans hx (by linarith : R < 2 * R)
  have hu := hg μ hμ p hp (2 * R) (by positivity)
  have hU : μ U < ⊤ := hu.trans_lt ENNReal.ofReal_lt_top
  have hS : μ S < ⊤ := (measure_mono hsub).trans_lt hU
  have hmass : μ.real U ≤ G * (2 * R) ^ s := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hu
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  obtain ⟨m, ham, hmb, hlarge, hsmall⟩ := split_interval hL hR hD hab
  have hc : ShellFamily A (Finset.Ico a m) H :=
    fun i hi => hH i (Finset.Ico_subset_Ico le_rfl hmb hi)
  have hf : ShellFamily A (Finset.Ico m b) H :=
    fun i hi => hH i (Finset.Ico_subset_Ico ham le_rfl hi)
  let F (i j : ℤ) (x : Point (n+n)) :=
    |∫ q in U, blockSum s (Finset.Ico i j) H (groupDiff n x q) ∂μ|
  have hi (i j : ℤ) (h : ShellFamily A (Finset.Ico i j) H) : IntegrableOn (F i j) S μ :=
    (local_sum_integrable hs hA h hU).2.mono_set hsub
  have hpoint (x : Point (n+n)) : F a b x ≤ W + F m b x := by
    unfold F
    rw [split_row hs hA hU ham hmb hc hf]
    exact (abs_add_le _ _).trans (add_le_add
      (coarse_row hs hA hl hR hU hmass hc hlarge x) le_rfl)
  have hfin : (∫ x in S, F m b x ∂μ) ≤ V * R ^ s :=
    hret μ hμ hsq p hp R hR hD hU m b hsmall H hf
      (restrict_parity hpar (Finset.Ico_subset_Ico ham le_rfl))
  have hw : IntegrableOn (fun _ => W) S μ := integrableOn_const hS.ne
  calc
    _ ≤ ∫ x in S, W + F m b x ∂μ :=
      integral_mono (hi a b hH) (hw.add (hi m b hf)) hpoint
    _ = μ.real S * W + ∫ x in S, F m b x ∂μ := by
      rw [integral_add hw (hi m b hf), setIntegral_const, smul_eq_mul]
    _ ≤ μ.real S * W + V * ((2 : ℝ) ^ s * C * μ.real S) :=
      add_le_add le_rfl (hfin.trans (mul_le_mul_of_nonneg_left
        (Retained.radius_le_mass hμ hp hR hD hS) hV.le))
    _ = _ := by unfold S; ring

/-- The small-ball estimates for all smoothness bounds suffice for the
uniform interval bounds. Apply both group testing theorems to the original sum. -/
theorem intervalBounds_of_smallTest (ha : Inputs.AH123On n univ)
    (hb : Inputs.AH123AntiOn n univ) (hs : 0 < s) (hC : 0 < C) (hL : 1000 ≤ L)
    (ht : ∀ A : ℝ, 0 < A → ∃ T : ℝ, 0 < T ∧ Heis.SmallTest n k s C M L A T) :
    Heis.IntervalBounds n k s C M := by
  intro A hA
  obtain ⟨T, hT, htest⟩ := ht A hA
  obtain ⟨W, hW, hdoubled⟩ := htest.doubledBallTest hs hC hL hA hT
  obtain ⟨B, hB, hblock⟩ := Heis.blockSum_estimates n hs hA
  obtain ⟨N, hN, hop⟩ := group_testing_both ha hb hC hs hB hW
  refine ⟨N, hN, ?_⟩
  intro μ hμ hsq a b H hH hpar
  obtain ⟨hc, hcomp, hz, hstd, _⟩ := hblock (Finset.Ico a b) H (widen_shell hH)
  exact hop μ hμ (blockSum s (Finset.Ico a b) H) hc hcomp hz (sum_parity s hpar)
    hstd (hdoubled μ hμ hsq a b H hH hpar)

end Parabolic.Odd.Heis
