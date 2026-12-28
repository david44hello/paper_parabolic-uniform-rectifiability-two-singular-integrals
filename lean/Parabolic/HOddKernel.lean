-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HOddBase

@[expose] public section
open Set Filter
open scoped ContDiff Topology
noncomputable section
namespace Parabolic.Odd.Heis

variable {n : ℕ} {s r A : ℝ} {K : Point (n+n) → ℝ}

private theorem gauge_smul_le (z : Point (n+n)) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    gauge (t • z) ≤ gauge z := by
  unfold gauge
  apply Real.sqrt_le_sqrt
  apply Real.sqrt_le_sqrt
  change ‖t • z.1‖ ^ 4 + 16 * (t * z.2) ^ 2 ≤ _
  rw [norm_smul, Real.norm_of_nonneg ht]
  refine add_le_add (pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (norm_nonneg _) ht') 4) ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ ht ht')) (by norm_num)

/-- With the second point fixed, the shear is linear in the moving point.
The displacement from the first endpoint scales by the segment parameter. -/
private theorem segment_displacement (x y : Point (n+n)) {a b : ℝ} (hab : a + b = 1) :
    groupDiff n (a • x + b • y) x = b • groupDiff n y x := by
  apply Prod.ext
  · change a • x.1 + b • y.1 - x.1 = b • (y.1 - x.1)
    have he : a • x.1 + b • x.1 = x.1 := by rw [← add_smul, hab, one_smul]
    rw [smul_sub, sub_eq_sub_iff_add_eq_add, add_right_comm, he]
    exact add_comm _ _
  · change a * x.2 + b * y.2 - x.2 - inner ℝ (rotate x.1) (a • x.1 + b • y.1) / 2 =
      b * (y.2 - x.2 - inner ℝ (rotate x.1) y.1 / 2)
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, rotate_orthogonal]
    rw [show a = 1 - b by linarith]
    ring

private theorem segment_annulus {x y : Point (n+n)} (hx : gauge x = 1)
    (hy : gauge (groupDiff n x y) ≤ 1 / 2) {z : Point (n+n)} (hz : z ∈ segment ℝ x y) :
    gauge z ∈ Icc (1 / 2) 2 := by
  have hdist : gauge (groupDiff n z x) ≤ 1 / 2 := by
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    rw [segment_displacement x y hab]
    exact (gauge_smul_le _ hb (by linarith only [ha, hab])).trans
      ((gauge_groupDiff_comm y x).trans_le hy)
  have hl := group_triangle n x z 0
  have hu := group_triangle n z x 0
  rw [groupDiff_zero_right, groupDiff_zero_right, gauge_groupDiff_comm x z] at hl
  rw [groupDiff_zero_right, groupDiff_zero_right] at hu
  constructor <;> linarith only [hx, hdist, hl, hu]

private theorem neg_segment_annulus {x y : Point (n+n)}
    (h : ∀ z ∈ segment ℝ x y, gauge z ∈ Icc (1 / 2) 2) :
    ∀ z ∈ segment ℝ (-x) (-y), gauge z ∈ Icc (1 / 2) 2 := by
  rintro _ ⟨a, b, ha, hb, hab, rfl⟩
  rw [smul_neg, smul_neg, ← neg_add, gauge_neg]
  exact h _ ⟨a, b, ha, hb, hab, rfl⟩

/-- Translate the pair to a common base point and normalize its first gauge.
For the reversed kernel use the reflected segment in the same coordinates. -/
private theorem standard_of_scaled (hm : Measurable K)
    (hsize : ∀ u, 0 < gauge u → ‖K u‖ ≤ A * gauge u ^ (-s))
    (hdiff : ∀ r : ℝ, 0 < r → ∀ u v : Point (n+n),
      (∀ w ∈ segment ℝ u v, gauge w ∈ Icc (1 / 2) 2) →
      ‖K (scale r u) - K (scale r v)‖ ≤ A * r ^ (-s) * dist u v) :
    Inputs.StandardKernel (groupDiff n) s A K := by
  refine ⟨hm, ?_⟩
  intro x y z hxy hxz
  let R := gauge (groupDiff n x y)
  let D := gauge (groupDiff n x z)
  let u := scale R⁻¹ (groupDiff n x y)
  let v := scale R⁻¹ (groupDiff n z y)
  have hR : 0 < R := hxy
  have hu : gauge u = 1 := by
    rw [show u = scale R⁻¹ (groupDiff n x y) from rfl, gauge_scale (inv_pos.mpr hR)]
    exact inv_mul_cancel₀ hR.ne'
  have hd : gauge (groupDiff n u v) = R⁻¹ * D := by
    unfold u v D
    rw [(group_homogeneous n).dilate, (group_homogeneous n).translate,
      gauge_scale (inv_pos.mpr hR)]
  have hv : gauge (groupDiff n u v) ≤ 1 / 2 := by
    rw [hd, inv_mul_le_iff₀ hR, mul_one_div]
    exact hxz
  have hseg : ∀ w ∈ segment ℝ u v, gauge w ∈ Icc (1 / 2) 2 :=
    fun _ hw => segment_annulus hu hv hw
  have hd' : dist u v ≤ R⁻¹ * D := (dist_le_groupDiff_of_unit hu hv).trans_eq hd
  have hsz := hsize _ hxy
  have hbound : A * R ^ (-s) * dist u v ≤ A * D * R ^ (-s - 1) := by
    calc
      _ ≤ A * R ^ (-s) * (R⁻¹ * D) :=
        mul_le_mul_of_nonneg_left hd' ((norm_nonneg _).trans hsz)
      _ = _ := by rw [Real.rpow_sub_one hR.ne']; ring
  have hu' : scale R u = groupDiff n x y := scale_scale_inv hR _
  have hv' : scale R v = groupDiff n z y := scale_scale_inv hR _
  have h₁ := hdiff R hR u v hseg
  have h₂ := hdiff R hR (-u) (-v) (neg_segment_annulus hseg)
  have hn (w : Point (n+n)) : scale R (-w) = -scale R w := by simp [scale]
  rw [hu', hv'] at h₁
  rw [hn, hn, hu', hv', ← groupDiff_comm_neg y x, ← groupDiff_comm_neg y z,
    dist_neg_neg] at h₂
  exact ⟨hsz, h₁.trans hbound, h₂.trans hbound⟩

section Kernel

variable {B : ℕ → ℝ}

private theorem scaled_pair_bound (hK : OddClass s B K) (hr : 0 < r)
    {u v : Point (n+n)} (hseg : ∀ z ∈ segment ℝ u v, gauge z ∈ Icc (1 / 2) 2) :
    ‖K (scale r u) - K (scale r v)‖ ≤ B 1 * r ^ (-s) * dist u v := by
  let F := fun w => r ^ s * K (scale r w)
  have hsc : Differentiable ℝ (scale r : Point (n+n) → Point (n+n)) := by
    unfold scale
    fun_prop
  have hd (z) (hz : z ∈ segment ℝ u v) : DifferentiableAt ℝ F z := by
    have hn : scale r z ≠ 0 := by
      intro he
      have hpos : 0 < gauge (scale r z) := by
        rw [gauge_scale hr]
        exact mul_pos hr (by linarith [(hseg z hz).1])
      rw [he, gauge_zero] at hpos
      exact lt_irrefl _ hpos
    have h := (hK.2.1.contDiffAt (isOpen_compl_singleton.mem_nhds hn)).differentiableAt (by simp)
    exact (h.comp z (hsc z)).const_mul _
  have hb (z) (hz : z ∈ segment ℝ u v) : ‖fderiv ℝ F z‖ ≤ B 1 := by
    rw [← norm_iteratedFDeriv_one]
    exact hK.2.2 1 r hr z (hseg z hz)
  have hmv := (convex_segment u v).norm_image_sub_le_of_norm_fderiv_le hd hb
    (right_mem_segment ℝ u v) (left_mem_segment ℝ u v)
  have he (w : Point (n+n)) : K (scale r w) = r ^ (-s) * F w := by
    unfold F
    rw [← mul_assoc, ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_mul]
  have hp := Real.rpow_nonneg hr.le (-s)
  rw [he u, he v, ← mul_sub, norm_mul, Real.norm_of_nonneg hp, dist_eq_norm]
  exact (mul_le_mul_of_nonneg_left hmv hp).trans_eq (by ring)

/-- Only the order-zero and order-one bounds of the odd class enter the
standard kernel constant on the Heisenberg group. -/
theorem standardKernel_of_le (hK : OddClass s B K) {A : ℝ}
    (h₀ : B 0 ≤ A) (h₁ : B 1 ≤ A) : Inputs.StandardKernel (groupDiff n) s A K := by
  have hpar := Odd.standardKernel_of_le hK h₀ h₁
  refine standard_of_scaled hpar.1 ?_ ?_
  · intro u hu
    have h := hpar.2 u 0 u (by simpa [par] using hu)
      (by simp only [par, sub_self, gauge_zero, sub_zero]; positivity)
    simpa only [par, sub_zero] using h.1
  · intro r hr u v hseg
    exact (scaled_pair_bound hK hr hseg).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₁
        (Real.rpow_nonneg hr.le _)) dist_nonneg)

theorem standardKernel (n : ℕ) (s : ℝ) (B : ℕ → ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ K : Point (n+n) → ℝ, OddClass s B K →
      Inputs.StandardKernel (groupDiff n) s A K := by
  refine ⟨max 1 (max (B 0) (B 1)), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro K hK
  exact standardKernel_of_le hK ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))

end Kernel

section Blocks

variable {B R : ℝ} {J : Finset ℤ} {H : ℤ → Point (n+n) → ℝ}

/-- The ordinary product distance accounts for two powers of the scale
in the time coordinate. -/
private theorem scale_dist_le {t : ℝ} (ht : 0 < t) (ht' : t ≤ 8)
    (x y : Point (n+n)) : ‖scale t x - scale t y‖ ≤ 64 * dist x y := by
  rw [dist_eq_norm]
  simp only [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, scale, ← smul_sub, ← mul_sub,
    norm_smul, norm_mul, Real.norm_of_nonneg ht.le, Real.norm_of_nonneg (sq_nonneg t)]
  refine max_le ?_ ?_
  · exact mul_le_mul (by linarith : t ≤ 64) (le_max_left _ _) (norm_nonneg _) (by norm_num)
  · exact mul_le_mul (by nlinarith : t ^ 2 ≤ 64) (le_max_right _ _) (norm_nonneg _) (by norm_num)

private theorem dilated_scaled_diff {F : Point (n+n) → ℝ} (h : SmoothBlock B F)
    (hs : 0 < s) (hr : 0 < r) (hR : 0 < R) (hRr : R ≤ 8 * r) (u v : Point (n+n)) :
    ‖dilated s r F (scale R u) - dilated s r F (scale R v)‖ ≤
      64 * B * (8 : ℝ) ^ s * R ^ (-s) * dist u v := by
  have he (w : Point (n+n)) : scale r⁻¹ (scale R w) = scale (r⁻¹ * R) w := by
    simp [scale, smul_smul, mul_pow, mul_assoc]
  have ht : r⁻¹ * R ≤ 8 := by rwa [inv_mul_le_iff₀ hr, mul_comm r]
  have hd := scale_dist_le (mul_pos (inv_pos.mpr hr) hR) ht u v
  have hm := (convex_univ : Convex ℝ (univ : Set (Point (n+n)))).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => h.smooth.differentiable (by simp) z) (fun z _ => h.first z)
    (mem_univ (scale (r⁻¹ * R) v)) (mem_univ (scale (r⁻¹ * R) u))
  have hp : r ^ (-s) ≤ (8 : ℝ) ^ s * R ^ (-s) := by
    calc
      _ ≤ (R / 8) ^ (-s) := Real.rpow_le_rpow_of_nonpos (by positivity)
        (by linarith) (neg_nonpos.mpr hs.le)
      _ = _ := by
        rw [Real.div_rpow hR.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 8),
          div_inv_eq_mul, mul_comm]
  rw [dilated, dilated, he, he, ← mul_sub, norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg hr.le _)]
  calc
    _ ≤ (8 : ℝ) ^ s * R ^ (-s) * (B * (64 * dist u v)) :=
      mul_le_mul hp (hm.trans (mul_le_mul_of_nonneg_left hd h.nonneg))
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- On the fixed annulus, both points can use the same seven-scale window. -/
private theorem blockSum_scaled_diff (hs : 0 < s) (hB : 0 < B)
    (hH : ∀ i ∈ J, SmoothBlock B (H i) ∧
      ∀ z, gauge z ≤ 1 / 4 ∨ 4 ≤ gauge z → H i z = 0)
    (hR : 0 < R) (u v : Point (n+n)) (hu : gauge u ∈ Icc (1 / 2) 2)
    (hv : gauge v ∈ Icc (1 / 2) 2) :
    ‖blockSum s J H (scale R u) - blockSum s J H (scale R v)‖ ≤
      64 * (7 * B * (8 : ℝ) ^ s) * R ^ (-s) * dist u v := by
  classical
  let I := J.filter (fun i => R ≤ 8 * dyadicRadius i ∧ dyadicRadius i ≤ 8 * R)
  have hc : I.card ≤ 7 := dyadic_shell_card (D := R) fun _ hi => (Finset.mem_filter.mp hi).2
  have he (w : Point (n+n)) (hw : gauge w ∈ Icc (1 / 2) 2) :
      blockSum s J H (scale R w) = blockSum s I H (scale R w) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro i hi hnot
    by_contra hn
    have h : ¬ (gauge (scale (dyadicRadius i)⁻¹ (scale R w)) ≤ 1 / 4 ∨
        4 ≤ gauge (scale (dyadicRadius i)⁻¹ (scale R w))) :=
      fun hz => hn (by rw [dilated, (hH i hi).2 _ hz, mul_zero])
    rw [gauge_scale (inv_pos.mpr (dyadic_pos i)), gauge_scale hR,
      inv_mul_le_iff₀ (dyadic_pos i), le_inv_mul_iff₀ (dyadic_pos i)] at h
    push Not at h
    apply hnot
    refine Finset.mem_filter.mpr ⟨hi, ?_, ?_⟩
    · linarith [mul_le_mul_of_nonneg_left hw.1 hR.le]
    · linarith [mul_le_mul_of_nonneg_left hw.2 hR.le]
  rw [he u hu, he v hv, blockSum, blockSum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  let D := 64 * B * (8 : ℝ) ^ s * R ^ (-s) * dist u v
  calc
    _ ≤ ∑ _i ∈ I, D := by
      refine Finset.sum_le_sum ?_
      intro i hi
      obtain ⟨hi', hRr, _⟩ := Finset.mem_filter.mp hi
      exact dilated_scaled_diff (hH i hi').1 hs (dyadic_pos i) hR hRr u v
    _ = (I.card : ℝ) * D := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 7 * D := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by unfold D; positivity)
    _ = _ := by unfold D; ring

theorem blockSum_standardKernel (hs : 0 < s) (hB : 0 < B)
    (hH : ∀ i ∈ J, SmoothBlock B (H i) ∧
      ∀ z, gauge z ≤ 1 / 4 ∨ 4 ≤ gauge z → H i z = 0) :
    Inputs.StandardKernel (groupDiff n) s (64 * (7 * B * (8 : ℝ) ^ s)) (blockSum s J H) := by
  have hm := (blockSum_continuous s (fun i hi => (hH i hi).1)).measurable
  refine standard_of_scaled hm ?_ ?_
  · intro w hw
    exact (blockSum_size hs hB hH w hw).trans (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (by positivity) (by norm_num)) (Real.rpow_nonneg hw.le _))
  · intro R hR u v hseg
    exact blockSum_scaled_diff hs hB hH hR u v (hseg u (left_mem_segment ℝ u v))
      (hseg v (right_mem_segment ℝ u v))

/-- Uniform group standard kernel and coarse size bounds for every finite
family of annular profiles, with no common parity required. -/
theorem blockSum_estimates (n : ℕ) (hs : 0 < s) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (J : Finset ℤ) (H : ℤ → Point (n+n) → ℝ),
      (∀ i ∈ J, SmoothBlock B (H i) ∧
        ∀ z, gauge z ≤ 1 / 4 ∨ 4 ≤ gauge z → H i z = 0) →
      let K := fun z => ∑ i ∈ J, dilated s (dyadicRadius i) (H i) z
      Continuous K ∧ HasCompactSupport K ∧ (∀ᶠ z in 𝓝 0, K z = 0) ∧
      Inputs.StandardKernel (groupDiff n) s C K ∧
      ∀ r : ℝ, 0 < r → (∀ i ∈ J, r ≤ dyadicRadius i) → ∀ z, |K z| ≤ C * r ^ (-s) := by
  refine ⟨64 * (7 * B * (8 : ℝ) ^ s), by positivity, ?_⟩
  intro J H hH
  have hzero := fun i hi => (hH i hi).2
  refine ⟨blockSum_continuous s (fun i hi => (hH i hi).1), blockSum_compact s hzero,
    blockSum_vanish s hzero, blockSum_standardKernel hs hB hH, ?_⟩
  intro r hr hrJ z
  refine (blockSum_coarse hs hB hH hr hrJ z).trans (mul_le_mul_of_nonneg_right ?_
    (Real.rpow_nonneg hr.le _))
  exact (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow (by norm_num) hs.le)).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))

end Blocks

end Parabolic.Odd.Heis
