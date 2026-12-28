-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddAlgebra
public import Parabolic.Sharp

@[expose] public section
open Set Filter
open scoped ContDiff Topology
noncomputable section
namespace Parabolic.Odd

variable {d : ℕ} {s B r D : ℝ} {J : Finset ℤ} {H : ℤ → Point d → ℝ}

def blockSum (s : ℝ) (J : Finset ℤ) (H : ℤ → Point d → ℝ) (z : Point d) : ℝ :=
  ∑ i ∈ J, dilated s (dyadicRadius i) (H i) z

/-- The interval [D/8, 8D] contains at most seven dyadic radii. -/
theorem dyadic_shell_card (h : ∀ i ∈ J, D ≤ 8 * dyadicRadius i ∧ dyadicRadius i ≤ 8 * D) :
    J.card ≤ 7 := by
  obtain hJ | hJ := J.eq_empty_or_nonempty
  · simp [hJ]
  let j := J.min' hJ
  have hj : j ∈ J := J.min'_mem hJ
  have hsub : J ⊆ Finset.Icc j (j + 6) := by
    intro i hi
    have hpow : dyadicRadius j ≤ (2 : ℝ) ^ ((6 : ℤ) + -i) := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      change dyadicRadius j ≤ (2 : ℝ) ^ (6 : ℤ) * dyadicRadius i
      rw [show (2 : ℝ) ^ (6 : ℤ) = 64 by norm_num]
      linarith [(h j hj).2, (h i hi).1]
    have hji : -j ≤ 6 + -i :=
      (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hpow
    exact Finset.mem_Icc.mpr ⟨J.min'_le i hi, by omega⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Int.card_Icc]
  omega

private theorem sum_overlap {f : ℤ → ℝ} {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ i ∈ J, f i ≠ 0 →
      (D ≤ 8 * dyadicRadius i ∧ dyadicRadius i ≤ 8 * D) ∧ ‖f i‖ ≤ A) :
    ‖∑ i ∈ J, f i‖ ≤ 7 * A := by
  classical
  let I := J.filter (fun i => f i ≠ 0)
  have he : ∑ i ∈ I, f i = ∑ i ∈ J, f i := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    exact fun i hi hn => by_contra fun hne => hn (Finset.mem_filter.mpr ⟨hi, hne⟩)
  have hi (i : ℤ) (hi : i ∈ I) :=
    h i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
  have hc : I.card ≤ 7 := dyadic_shell_card (D := D) fun i hmem => (hi i hmem).1
  rw [← he]
  calc
    _ ≤ ∑ i ∈ I, ‖f i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ I, A := Finset.sum_le_sum fun i hmem => (hi i hmem).2
    _ = (I.card : ℝ) * A := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 7 * A := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hA

private theorem dilated_shell {F : Point d → ℝ}
    (hF : ∀ z, gauge z ≤ 1 / 4 ∨ 4 ≤ gauge z → F z = 0)
    (hr : 0 < r) {z : Point d} (hn : dilated s r F z ≠ 0) :
    r < 4 * gauge z ∧ gauge z < 4 * r := by
  have h : ¬ (gauge (scale r⁻¹ z) ≤ 1 / 4 ∨ 4 ≤ gauge (scale r⁻¹ z)) := by
    intro hz
    exact hn (by rw [dilated, hF _ hz, mul_zero])
  rw [gauge_scale (inv_pos.mpr hr), inv_mul_le_iff₀ hr, le_inv_mul_iff₀ hr] at h
  push Not at h
  constructor <;> linarith

theorem blockSum_continuous (s : ℝ) (hH : ∀ i ∈ J, SmoothBlock B (H i)) :
    Continuous (blockSum s J H) := by
  unfold blockSum
  refine continuous_finsetSum _ fun i hi => ?_
  have ht : Continuous (scale (dyadicRadius i)⁻¹ : Point d → Point d) := by
    unfold scale
    fun_prop
  exact continuous_const.mul ((hH i hi).smooth.continuous.comp ht)

theorem blockSum_compact (s : ℝ)
    (hH : ∀ i ∈ J, ∀ z, gauge z ≤ 1 / 4 ∨ 4 ≤ gauge z → H i z = 0) :
    HasCompactSupport (blockSum s J H) := by
  have he : blockSum s J H = ∑ i ∈ J, dilated s (dyadicRadius i) (H i) := by
    ext z
    rw [blockSum, Finset.sum_apply]
  rw [he]
  apply HasCompactSupport.finset_sum
  intro i hi
  let R := 4 * dyadicRadius i
  apply HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : Point d) (max R (R ^ 2)))
  intro z hz
  have hu : gauge z ≤ R := (dilated_shell (hH i hi) (dyadic_pos i) hz).2.le
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
  apply max_le ((spatial_le_gauge _).trans (hu.trans (le_max_left _ _)))
  have ht := (four_mul_abs_snd_le_gauge_sq z).trans (pow_le_pow_left₀ (gauge_nonneg z) hu 2)
  exact (by linarith [abs_nonneg z.2] : |z.2| ≤ R ^ 2).trans (le_max_right _ _)

theorem blockSum_vanish (s : ℝ)
    (hH : ∀ i ∈ J, ∀ z, gauge z ≤ 1 / 4 ∨ 4 ≤ gauge z → H i z = 0) :
    ∀ᶠ z in 𝓝 0, blockSum s J H z = 0 := by
  have hall : ∀ᶠ z : Point d in 𝓝 0, ∀ i ∈ J, gauge z < dyadicRadius i / 4 := by
    refine (eventually_all_finset J).mpr fun i _ => ?_
    exact (isOpen_Iio.preimage continuous_gauge).mem_nhds
      (by simpa using div_pos (dyadic_pos i) (by norm_num : (0 : ℝ) < 4))
  filter_upwards [hall] with z hz
  apply Finset.sum_eq_zero
  intro i hi
  by_contra hn
  linarith [(dilated_shell (hH i hi) (dyadic_pos i) hn).1, hz i hi]

private theorem blockSum_size_at (hs : 0 < s) (hB : 0 < B)
    (hH : ∀ i ∈ J, SmoothBlock B (H i) ∧
      ∀ z, gauge z ≤ 1 / 4 ∨ 4 ≤ gauge z → H i z = 0)
    (hr : 0 < r) (z : Point d)
    (hrJ : ∀ i ∈ J, dilated s (dyadicRadius i) (H i) z ≠ 0 → r ≤ dyadicRadius i) :
    ‖blockSum s J H z‖ ≤ 7 * B * r ^ (-s) := by
  rw [mul_assoc]
  unfold blockSum
  apply sum_overlap (D := gauge z) (by positivity)
  intro i hi hn
  obtain ⟨hl, hu⟩ := dilated_shell (hH i hi).2 (dyadic_pos i) hn
  refine ⟨⟨by linarith [dyadic_pos i], by linarith [gauge_nonneg z]⟩, ?_⟩
  rw [dilated, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (dyadic_pos i).le _),
    Real.norm_eq_abs, mul_comm]
  exact mul_le_mul ((hH i hi).1.bound _) (Real.rpow_le_rpow_of_nonpos hr
    (hrJ i hi hn) (neg_nonpos.mpr hs.le)) (Real.rpow_nonneg (dyadic_pos i).le _) hB.le

/-- A common lower cutoff gives a global size bound, including at the origin. -/
theorem blockSum_coarse (hs : 0 < s) (hB : 0 < B)
    (hH : ∀ i ∈ J, SmoothBlock B (H i) ∧
      ∀ z, gauge z ≤ 1 / 4 ∨ 4 ≤ gauge z → H i z = 0)
    (hr : 0 < r) (hrJ : ∀ i ∈ J, r ≤ dyadicRadius i) (z : Point d) :
    |blockSum s J H z| ≤ 7 * B * r ^ (-s) := by
  rw [← Real.norm_eq_abs]
  exact blockSum_size_at hs hB hH hr z (fun i hi _ => hrJ i hi)

private lemma eighth_pow (hD : 0 < D) (s : ℝ) :
    (D / 8) ^ (-s) = (8 : ℝ) ^ s * D ^ (-s) := by
  rw [Real.div_rpow hD.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8),
    div_inv_eq_mul, mul_comm]

theorem blockSum_size (hs : 0 < s) (hB : 0 < B)
    (hH : ∀ i ∈ J, SmoothBlock B (H i) ∧
      ∀ z, gauge z ≤ 1 / 4 ∨ 4 ≤ gauge z → H i z = 0)
    (z : Point d) (hz : 0 < gauge z) :
    ‖blockSum s J H z‖ ≤ 7 * B * (8 : ℝ) ^ s * gauge z ^ (-s) := by
  rw [mul_assoc (7 * B), ← eighth_pow hz]
  apply blockSum_size_at hs hB hH (by positivity)
  intro i hi hn
  linarith [(dilated_shell (hH i hi).2 (dyadic_pos i) hn).2, dyadic_pos i]

private lemma norm_le_gauge_four (z : Point d) (hz : gauge z ≤ 4) : ‖z‖ ≤ gauge z := by
  rw [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  refine ⟨spatial_le_gauge z, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_right hz (gauge_nonneg z), four_mul_abs_snd_le_gauge_sq z]

/-- Only a first derivative is needed. The scaled time increment is controlled
by the scaled gauge whenever the latter is at most four. -/
theorem SmoothBlock.dilated_diff {F : Point d → ℝ} (h : SmoothBlock B F)
    (s : ℝ) (hr : 0 < r) (u v : Point d) (huv : gauge (par u v) ≤ 4 * r) :
    ‖dilated s r F u - dilated s r F v‖ ≤ B * gauge (par u v) * r ^ (-s - 1) := by
  have hm := (convex_univ : Convex ℝ (univ : Set (Point d))).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => h.smooth.differentiable (by simp) z) (fun z _ => h.first z)
    (mem_univ (scale r⁻¹ v)) (mem_univ (scale r⁻¹ u))
  have he : gauge (par (scale r⁻¹ u) (scale r⁻¹ v)) = r⁻¹ * gauge (par u v) := by
    rw [par_homogeneous.dilate, gauge_scale (inv_pos.mpr hr)]
  have hg : gauge (par (scale r⁻¹ u) (scale r⁻¹ v)) ≤ 4 := by
    rw [he, inv_mul_le_iff₀ hr, mul_comm r]
    exact huv
  have hn := norm_le_gauge_four _ hg
  rw [he] at hn
  rw [dilated, dilated, ← mul_sub, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
  calc
    _ ≤ r ^ (-s) * (B * (r⁻¹ * gauge (par u v))) :=
      mul_le_mul_of_nonneg_left (hm.trans (mul_le_mul_of_nonneg_left hn h.nonneg))
        (Real.rpow_nonneg hr.le _)
    _ = _ := by rw [Real.rpow_sub_one hr.ne']; ring

private theorem difference_shell {F : Point d → ℝ}
    (hF : ∀ z, gauge z ≤ 1 / 4 ∨ 4 ≤ gauge z → F z = 0)
    (hr : 0 < r) {u v : Point d} (hv : gauge (par u v) ≤ gauge u / 2)
    (hn : dilated s r F u - dilated s r F v ≠ 0) :
    gauge u ≤ 8 * r ∧ r ≤ 8 * gauge u := by
  by_cases h : dilated s r F u = 0
  · have hn' : dilated s r F v ≠ 0 := fun h' => hn (by rw [h, h', sub_zero])
    obtain ⟨hl, hu⟩ := dilated_shell hF hr hn'
    have h₁ := gauge_add_le (par u v) v
    have h₂ := gauge_add_le (par v u) u
    rw [show par u v + v = u from sub_add_cancel _ _] at h₁
    rw [show par v u + u = v from sub_add_cancel _ _, gauge_par_comm v u] at h₂
    constructor <;> linarith
  · obtain ⟨hl, hu⟩ := dilated_shell hF hr h
    constructor <;> linarith

theorem blockSum_diff (hs : 0 < s) (hB : 0 < B)
    (hH : ∀ i ∈ J, SmoothBlock B (H i) ∧
      ∀ z, gauge z ≤ 1 / 4 ∨ 4 ≤ gauge z → H i z = 0)
    (u v : Point d) (hu : 0 < gauge u) (hv : gauge (par u v) ≤ gauge u / 2) :
    ‖blockSum s J H u - blockSum s J H v‖ ≤
      7 * B * (8 : ℝ) ^ (s + 1) * gauge (par u v) * gauge u ^ (-s - 1) := by
  have hδ := gauge_nonneg (par u v)
  rw [blockSum, blockSum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ 7 * (B * gauge (par u v) * (gauge u / 8) ^ (-s - 1)) := by
      apply sum_overlap (D := gauge u) (by positivity)
      intro i hi hn
      have hw := difference_shell (hH i hi).2 (dyadic_pos i) hv hn
      refine ⟨hw, ((hH i hi).1.dilated_diff s (dyadic_pos i) u v
        (by linarith [hw.1])).trans ?_⟩
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith [hw.1]) (by linarith))
        (mul_nonneg hB.le hδ)
    _ = _ := by
      rw [show -s - 1 = -(s + 1) by ring, eighth_pow hu]
      ring

/-- Both orders of the kernel difference use the same shell estimate. -/
theorem blockSum_standardKernel (hs : 0 < s) (hB : 0 < B)
    (hH : ∀ i ∈ J, SmoothBlock B (H i) ∧
      ∀ z, gauge z ≤ 1 / 4 ∨ 4 ≤ gauge z → H i z = 0) :
    Inputs.StandardKernel par s (7 * B * (8 : ℝ) ^ (s + 1)) (blockSum s J H) := by
  refine ⟨(blockSum_continuous s (fun i hi => (hH i hi).1)).measurable, ?_⟩
  intro x y z hxy hxz
  have hl := par_homogeneous.translate x z y
  have hr : gauge (par (par y x) (par y z)) = gauge (par x z) := by
    rw [show par (par y x) (par y z) = par z x by unfold par; abel, gauge_par_comm]
  have h₁ := blockSum_diff hs hB hH (par x y) (par z y) hxy (by rwa [hl])
  have h₂ := blockSum_diff hs hB hH (par y x) (par y z)
    (by rwa [gauge_par_comm y x]) (by rwa [hr, gauge_par_comm y x])
  rw [hl] at h₁
  rw [hr, gauge_par_comm y x] at h₂
  refine ⟨(blockSum_size hs hB hH _ hxy).trans ?_, h₁, h₂⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by linarith)) (by positivity)) (Real.rpow_nonneg hxy.le _)

/-- Simultaneous estimates, uniform in the number and location of the scales. -/
theorem blockSum_estimates (d : ℕ) (hs : 0 < s) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (J : Finset ℤ) (H : ℤ → Point d → ℝ),
      (∀ i ∈ J, SmoothBlock B (H i) ∧
        ∀ z, gauge z ≤ 1 / 4 ∨ 4 ≤ gauge z → H i z = 0) →
      let K := fun z => ∑ i ∈ J, dilated s (dyadicRadius i) (H i) z
      Continuous K ∧ HasCompactSupport K ∧ (∀ᶠ z in 𝓝 0, K z = 0) ∧
      Inputs.StandardKernel par s C K ∧
      ∀ r : ℝ, 0 < r → (∀ i ∈ J, r ≤ dyadicRadius i) → ∀ z, |K z| ≤ C * r ^ (-s) := by
  refine ⟨7 * B * (8 : ℝ) ^ (s + 1), by positivity, ?_⟩
  intro J H hH
  have hzero := fun i hi => (hH i hi).2
  refine ⟨blockSum_continuous s (fun i hi => (hH i hi).1), blockSum_compact s hzero,
    blockSum_vanish s hzero, blockSum_standardKernel hs hB hH, ?_⟩
  intro r hr hrJ z
  refine (blockSum_coarse hs hB hH hr hrJ z).trans ?_
  exact mul_le_mul_of_nonneg_right
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by norm_num) (by linarith)))
    (Real.rpow_nonneg hr.le _)

end Parabolic.Odd
