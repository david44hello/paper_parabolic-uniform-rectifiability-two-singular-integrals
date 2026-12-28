-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.AnnularScale
public import Parabolic.GroupTriangle
public import Parabolic.Normalize
public import Parabolic.Symmetrize

@[expose] public section
open Set
open scoped RealInnerProductSpace
noncomputable section
namespace Parabolic

variable {d n : ℕ} {s : ℝ}

theorem horizontal_scale (s : ℝ) {a : ℝ} (ha : 0 < a) (z : Point (n+n)) :
    horizontal s (scale a z) = (a ^ (-s)) • horizontal s z := by
  have hnum : ‖(scale a z).1‖ ^ 2 • (scale a z).1 +
      (4 * (scale a z).2) • rotate (scale a z).1 =
      a ^ 3 • (‖z.1‖ ^ 2 • z.1 + (4 * z.2) • rotate z.1) := by
    simp only [scale, norm_smul, Real.norm_of_nonneg ha.le, rotate_smul, smul_add, smul_smul]
    congr 2 <;> ring
  have hp : a ^ (s + 3) = a ^ s * a ^ 3 := by
    simpa using Real.rpow_add_natCast ha.ne' s 3
  unfold horizontal
  rw [hnum, gauge_scale ha, Real.mul_rpow ha.le (gauge_nonneg z), hp, smul_smul,
    smul_smul, Real.rpow_neg ha.le]
  congr 1
  rw [mul_inv, mul_inv]
  have hc : (a ^ 3)⁻¹ * a ^ 3 = 1 := inv_mul_cancel₀ (by positivity)
  linear_combination (a ^ s)⁻¹ * (gauge z ^ (s + 3))⁻¹ * hc

theorem contDiffAt_gauge {z : Point d} (hz : 0 < gauge z) : ContDiffAt ℝ 1 gauge z := by
  have h : ContDiff ℝ 1 (fun x : Point d => ‖x.1‖ ^ 4 + 16 * x.2 ^ 2) := by
    simp_rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul]
    exact ((contDiff_fst.norm_sq ℝ).pow 2).add (contDiff_const.mul (contDiff_snd.pow 2))
  have hp : 0 < ‖z.1‖ ^ 4 + 16 * z.2 ^ 2 := by rw [← gauge_fourth]; positivity
  exact (h.contDiffAt.sqrt hp.ne').sqrt (Real.sqrt_pos.mpr hp).ne'

theorem contDiffAt_scalar (s : ℝ) {z : Point d} (hz : 0 < gauge z) :
    ContDiffAt ℝ 1 (scalar s) z := by
  have hg := contDiffAt_gauge hz
  exact (hg.rpow_const_of_ne hz.ne').mul (contDiffAt_const.sub
    ((contDiffAt_const.mul (contDiffAt_snd.pow 2)).div (hg.pow 4) (pow_ne_zero _ hz.ne')))

private theorem contDiff_rotate : ContDiff ℝ 1 (rotate (n := n)) := by
  let J : Space (n+n) →ₗ[ℝ] Space (n+n) :=
    { toFun := rotate
      map_add' := by
        intro x y
        apply sub_eq_iff_eq_add.mp
        rw [← rotate_sub, add_sub_cancel_right]
      map_smul' := rotate_smul }
  exact J.toContinuousLinearMap.contDiff

theorem contDiffAt_horizontal (s : ℝ) {z : Point (n+n)} (hz : 0 < gauge z) :
    ContDiffAt ℝ 1 (horizontal s) z := by
  have hg := contDiffAt_gauge hz
  have hnum : ContDiff ℝ 1 (fun x : Point (n+n) =>
      ‖x.1‖ ^ 2 • x.1 + (4 * x.2) • rotate x.1) :=
    ((contDiff_fst.norm_sq ℝ).smul contDiff_fst).add
      ((contDiff_const.mul contDiff_snd).smul (contDiff_rotate.comp contDiff_fst))
  exact ((hg.rpow_const_of_ne hz.ne').inv (Real.rpow_pos_of_pos hz (s + 3)).ne').smul
    hnum.contDiffAt

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On the closed gauge annulus the local C¹ bounds give one global
Lipschitz constant for the ambient product norm. -/
theorem gauge_annulus_bounds {K : Point d → F}
    (hK : ∀ x, 0 < gauge x → ContDiffAt ℝ 1 K x) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, gauge x ∈ Icc (1 / 2) 2 →
      ‖K x‖ ≤ C ∧ ∀ y, gauge y ∈ Icc (1 / 2) 2 → ‖K x - K y‖ ≤ C * dist x y := by
  let A : Set (Point d) := gauge ⁻¹' Icc (1 / 2) 2
  have hA : IsCompact A := by
    refine (isCompact_closedBall (0 : Point d) 2).of_isClosed_subset
      (isClosed_Icc.preimage continuous_gauge) ?_
    intro x hx
    have hu : gauge x ≤ 2 := hx.2
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
    refine max_le ((spatial_le_gauge x).trans hu) ?_
    have ht := (four_mul_abs_snd_le_gauge_sq x).trans (pow_le_pow_left₀ (gauge_nonneg x) hu 2)
    linarith only [ht]
  have hloc : LocallyLipschitzOn A K := by
    intro x hx
    have hp : 0 < gauge x := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hx.1
    obtain ⟨L, U, hU, hL⟩ := (hK x hp).exists_lipschitzOnWith
    exact ⟨L, U, mem_nhdsWithin_of_mem_nhds hU, hL⟩
  obtain ⟨B, hB⟩ := hA.exists_bound_of_continuousOn hloc.continuousOn
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact hA
  refine ⟨max 1 (max B (L : ℝ)), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro x hx
  refine ⟨(hB x hx).trans (le_max_of_le_right (le_max_left _ _)), ?_⟩
  intro y hy
  rw [← dist_eq_norm]
  exact (hL.dist_le_mul x hx y hy).trans
    (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) dist_nonneg)

private theorem group_swap (x y : Point (n+n)) : groupDiff n y x = -groupDiff n x y := by
  apply Prod.ext
  · simp [groupDiff]
  · simp only [groupDiff, Prod.snd_neg, rotate_skew x.1 y.1]
    ring

private theorem rotate_isometric (v : Space (n+n)) : ‖rotate v‖ = ‖v‖ := by
  have h : rotate (rotate v) = -v := by
    ext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;>
      simp only [rotate_left, rotate_right, PiLp.neg_apply]
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, rotate_skew v (rotate v),
    h, inner_neg_left, neg_neg]

/-- At unit gauge the shear is controlled by half the spatial displacement.
The remaining time increment is quadratic in the group distance. -/
theorem dist_le_groupDiff_of_unit {a b : Point (n+n)} (ha : gauge a = 1)
    (hd : gauge (groupDiff n a b) ≤ 1 / 2) : dist a b ≤ gauge (groupDiff n a b) := by
  have hsp : ‖a.1 - b.1‖ ≤ gauge (groupDiff n a b) := spatial_le_gauge (groupDiff n a b)
  have hcross : |inner ℝ (rotate b.1) a.1| ≤ gauge (groupDiff n a b) := by
    have he : inner ℝ (rotate b.1) a.1 = inner ℝ (rotate a.1) (a.1 - b.1) := by
      rw [inner_sub_right, rotate_orthogonal, zero_sub, rotate_skew b.1 a.1]
    rw [he]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [rotate_isometric]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((spatial_le_gauge a).trans_eq ha)).trans hsp
  have ht : 4 * |a.2 - b.2 - inner ℝ (rotate b.1) a.1 / 2| ≤ gauge (groupDiff n a b) ^ 2 :=
    four_mul_abs_snd_le_gauge_sq (groupDiff n a b)
  have ht' : |a.2 - b.2 - inner ℝ (rotate b.1) a.1 / 2| ≤ gauge (groupDiff n a b) / 4 := by
    have hsq := mul_le_of_le_one_right (gauge_nonneg (groupDiff n a b))
      (hd.trans (by norm_num : (1 : ℝ) / 2 ≤ 1))
    rw [sq] at ht
    linarith only [ht, hsq]
  rw [dist_eq_norm, Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
  obtain ⟨hc₁, hc₂⟩ := abs_le.mp hcross
  obtain ⟨ht₁, ht₂⟩ := abs_le.mp ht'
  exact max_le hsp (abs_le.mpr (by constructor <;> linarith only [hc₁, hc₂, ht₁, ht₂]))

private theorem normalized_group_pair (x y z : Point (n+n)) {R : ℝ}
    (hR : 0 < R) (he : gauge (groupDiff n x y) = R)
    (hnear : gauge (groupDiff n x z) ≤ R / 2) :
    gauge (normalizeMap (groupDiff n) y R x) = 1 ∧
    gauge (normalizeMap (groupDiff n) y R z) ∈ Icc (1 / 2) 2 ∧
    dist (normalizeMap (groupDiff n) y R x) (normalizeMap (groupDiff n) y R z) ≤
      R⁻¹ * gauge (groupDiff n x z) := by
  have hu : gauge (normalizeMap (groupDiff n) y R x) = 1 := by
    rw [normalizeMap, gauge_scale (inv_pos.mpr hR), he, inv_mul_cancel₀ hR.ne']
  refine ⟨hu, ?_, ?_⟩
  · have hl := group_triangle n x z y
    have hh := group_triangle n z x y
    rw [group_swap x z, gauge_neg] at hh
    rw [normalizeMap, gauge_scale (inv_pos.mpr hR), mem_Icc, le_inv_mul_iff₀ hR,
      inv_mul_le_iff₀ hR]
    constructor <;> linarith only [hl, hh, hR, he, hnear]
  · rw [← (group_homogeneous n).gauge_normalizeMap hR y x z]
    apply dist_le_groupDiff_of_unit hu
    rw [(group_homogeneous n).gauge_normalizeMap hR y x z, inv_mul_le_iff₀ hR]
    linarith only [hnear]

/-- Size and the two first-order difference bounds, using the same constant
in both slots of the two-point kernel. -/
def GroupKernelBounds (n : ℕ) (s : ℝ) (K : Point (n+n) → F) (C : ℝ) : Prop :=
  ∀ x y z : Point (n+n), 0 < gauge (groupDiff n x y) →
    gauge (groupDiff n x z) ≤ gauge (groupDiff n x y) / 2 →
    ‖K (groupDiff n x y)‖ ≤ C * gauge (groupDiff n x y) ^ (-s) ∧
    ‖K (groupDiff n x y) - K (groupDiff n z y)‖ ≤
      C * gauge (groupDiff n x z) * gauge (groupDiff n x y) ^ (-s - 1) ∧
    ‖K (groupDiff n y x) - K (groupDiff n y z)‖ ≤
      C * gauge (groupDiff n x z) * gauge (groupDiff n x y) ^ (-s - 1)

/-- A C¹ kernel off the origin, homogeneous of degree -s, satisfies both
group difference estimates without any parity assumption on K. -/
theorem group_kernel_bounds_of_homogeneous {K : Point (n+n) → F}
    (hK : ∀ w, 0 < gauge w → ContDiffAt ℝ 1 K w)
    (hscale : ∀ a : ℝ, 0 < a → ∀ w, K (scale a w) = (a ^ (-s)) • K w) :
    ∃ C : ℝ, 0 < C ∧ GroupKernelBounds n s K C := by
  obtain ⟨C, hC, hbound⟩ := gauge_annulus_bounds hK
  refine ⟨C, hC, ?_⟩
  intro x y z hR hnear
  let R := gauge (groupDiff n x y)
  let D := gauge (groupDiff n x z)
  obtain ⟨hu, hv, hd⟩ := normalized_group_pair x y z hR rfl hnear
  have hu' : gauge (scale R⁻¹ (groupDiff n x y)) ∈ Icc (1 / 2) 2 := by
    change gauge (normalizeMap (groupDiff n) y R x) ∈ _
    rw [hu]
    norm_num
  have recover (w : Point (n+n)) : K w = R ^ (-s) • K (scale R⁻¹ w) := by
    rw [← hscale R hR, scale_scale_inv hR]
  have hp : 0 < R ^ (-s) := Real.rpow_pos_of_pos hR _
  have difference (a b : Point (n+n))
      (ha : gauge (scale R⁻¹ a) ∈ Icc (1 / 2) 2)
      (hb : gauge (scale R⁻¹ b) ∈ Icc (1 / 2) 2)
      (hab : dist (scale R⁻¹ a) (scale R⁻¹ b) ≤ R⁻¹ * D) :
      ‖K a - K b‖ ≤ C * D * R ^ (-s - 1) := by
    rw [recover a, recover b, ← smul_sub, norm_smul, Real.norm_of_nonneg hp.le]
    calc
      _ ≤ R ^ (-s) * (C * (R⁻¹ * D)) :=
        mul_le_mul_of_nonneg_left (((hbound _ ha).2 _ hb).trans
          (mul_le_mul_of_nonneg_left hab hC.le)) hp.le
      _ = _ := by rw [Real.rpow_sub_one hR.ne']; ring
  refine ⟨?_, difference _ _ hu' hv hd, ?_⟩
  · rw [recover, norm_smul, Real.norm_of_nonneg hp.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hbound _ hu').1 hp.le
  · have hneg (w : Point (n+n)) : scale R⁻¹ (-w) = -scale R⁻¹ w := by
      simp [scale]
    rw [group_swap x y, group_swap z y]
    refine difference (-(groupDiff n x y)) (-(groupDiff n z y)) ?_ ?_ ?_
    · rw [hneg, gauge_neg]
      exact hu'
    · rw [hneg, gauge_neg]
      exact hv
    · rw [hneg, hneg, dist_neg_neg]
      exact hd

theorem scalar_group_kernel_bounds (n : ℕ) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ GroupKernelBounds n s (scalar s) C :=
  group_kernel_bounds_of_homogeneous (fun _ hw => contDiffAt_scalar s hw)
    (fun _ ha w => scalar_scale s ha w)

theorem horizontal_group_kernel_bounds (n : ℕ) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ GroupKernelBounds n s (horizontal s) C :=
  group_kernel_bounds_of_homogeneous (fun _ hw => contDiffAt_horizontal s hw)
    (fun _ ha w => horizontal_scale s ha w)

omit [NormedSpace ℝ F] in
theorem GroupKernelBounds.mono {K : Point (n+n) → F} {C B : ℝ}
    (h : GroupKernelBounds n s K C) (hle : C ≤ B) : GroupKernelBounds n s K B := by
  intro x y z hxy hxz
  obtain ⟨h₁, h₂, h₃⟩ := h x y z hxy hxz
  have hd := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hle (gauge_nonneg (groupDiff n x z)))
    (Real.rpow_nonneg hxy.le (-s - 1))
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hxy.le _)),
    h₂.trans hd, h₃.trans hd⟩

/-- One positive constant for all six estimates in the group case. -/
theorem scalar_horizontal_group_kernel_bounds (n : ℕ) (s : ℝ) :
    ∃ C : ℝ, 0 < C ∧ GroupKernelBounds n s (scalar s) C ∧
      GroupKernelBounds n s (horizontal s) C := by
  obtain ⟨A, hA, ha⟩ := scalar_group_kernel_bounds n s
  obtain ⟨B, _, hb⟩ := horizontal_group_kernel_bounds n s
  exact ⟨max A B, hA.trans_le (le_max_left _ _), ha.mono (le_max_left _ _),
    hb.mono (le_max_right _ _)⟩

end Parabolic
