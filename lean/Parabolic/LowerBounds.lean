-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.CZKernel
public import Parabolic.ScalarPiece

@[expose] public section
open Set Filter
open scoped ContDiff Topology
noncomputable section
namespace Parabolic

variable {d n : ℕ} {s r B : ℝ}

/-- Dilation of the smooth unit cutoff gives joint smoothness in the
positive cutoff radius and the point, even on the spatial and time axes. -/
theorem contDiffAt_scalarLower_joint (s : ℝ) {p : ℝ × Point d} (hp : 0 < p.1) :
    ContDiffAt ℝ ∞ (fun w : ℝ × Point d => scalarLower s w.1 w.2) p := by
  have hi : ContDiffAt ℝ ∞ (fun w : ℝ × Point d => w.1⁻¹) p :=
    contDiffAt_fst.inv hp.ne'
  have hsc : ContDiffAt ℝ ∞ (fun w : ℝ × Point d => scale w.1⁻¹ w.2) p :=
    (hi.smul (contDiffAt_fst.comp p contDiffAt_snd)).prodMk
      ((hi.pow 2).mul (contDiffAt_snd.comp p contDiffAt_snd))
  have hu := (contDiff_scalarLower (d := d) s zero_lt_one).contDiffAt.comp p hsc
  have hpow : ContDiffAt ℝ ∞ (fun w : ℝ × Point d => w.1 ^ (-s)) p :=
    contDiffAt_fst.rpow_const_of_ne hp.ne'
  refine (hpow.mul hu).congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds hp)] with w hw
  exact scalarLower_rescale s hw w.2

private theorem mem_two_ball {x : Point d} (hx : gauge x ≤ 2) :
    x ∈ Metric.closedBall (0 : Point d) 2 := by
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs]
  refine max_le ((spatial_le_gauge x).trans hx) ?_
  have ht := (four_mul_abs_snd_le_gauge_sq x).trans (pow_le_pow_left₀ (gauge_nonneg x) hx 2)
  linarith only [ht]

/-- A common size and Lipschitz bound on the normalized gauge annulus for
the entire family of lower cuts. Only intermediate radii need compactness. -/
theorem scalarLower_annulus_bounds (d : ℕ) (s : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ r : ℝ, 0 < r → ∀ x : Point d, gauge x ∈ Icc (1 / 2) 2 →
      ‖scalarLower s r x‖ ≤ B ∧ ∀ y : Point d, gauge y ∈ Icc (1 / 2) 2 →
        ‖scalarLower s r x - scalarLower s r y‖ ≤ B * dist x y := by
  let A := Icc (1 / 4 : ℝ) 2 ×ˢ Metric.closedBall (0 : Point d) 2
  let f (w : ℝ × Point d) := scalarLower s w.1 w.2
  have hc : IsCompact A := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hl : LocallyLipschitzOn A f := by
    intro w hw
    have hp : 0 < w.1 := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 4) hw.1.1
    have hd : ContDiffAt ℝ 1 f w := (contDiffAt_scalarLower_joint s hp).of_le (by simp)
    obtain ⟨L, U, hU, hL⟩ := hd.exists_lipschitzOnWith
    exact ⟨L, U, mem_nhdsWithin_of_mem_nhds hU, hL⟩
  obtain ⟨M, hM⟩ := hc.exists_bound_of_continuousOn hl.continuousOn
  obtain ⟨L, hL⟩ := hl.exists_lipschitzOnWith_of_compact hc
  obtain ⟨C, hC, hK⟩ := gauge_annulus_bounds (K := (scalar s : Point d → ℝ))
    (fun _ hx => contDiffAt_scalar s hx)
  let B := max C (max M (L : ℝ))
  have hCB : C ≤ B := le_max_left _ _
  have hB := hC.trans_le hCB
  refine ⟨B, hB, ?_⟩
  intro r hr x hx
  by_cases hsmall : r ≤ 1 / 4
  · have he (z : Point d) (hz : gauge z ∈ Icc (1 / 2) 2) :
        scalarLower s r z = scalar s z :=
      scalarLower_eq_scalar s hr (by linarith only [hsmall, hz.1])
    rw [he x hx]
    refine ⟨((hK x hx).1.trans hCB), ?_⟩
    intro y hy
    rw [he y hy]
    exact ((hK x hx).2 y hy).trans (mul_le_mul_of_nonneg_right hCB dist_nonneg)
  by_cases hlarge : 2 ≤ r
  · rw [scalarLower_eq_zero s hr (hx.2.trans hlarge), norm_zero]
    refine ⟨hB.le, ?_⟩
    intro y hy
    rw [scalarLower_eq_zero s hr (hy.2.trans hlarge), sub_zero, norm_zero]
    exact mul_nonneg hB.le dist_nonneg
  have hm (z : Point d) (hz : gauge z ∈ Icc (1 / 2) 2) : (r, z) ∈ A :=
    ⟨⟨(not_le.mp hsmall).le, (not_le.mp hlarge).le⟩, mem_two_ball hz.2⟩
  refine ⟨(hM (r, x) (hm x hx)).trans (le_max_of_le_right (le_max_left _ _)), ?_⟩
  intro y hy
  have h := hL.dist_le_mul (r, x) (hm x hx) (r, y) (hm y hy)
  rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) dist_nonneg)

private theorem lower_group_swap (x y : Point (n+n)) :
    groupDiff n y x = -groupDiff n x y := by
  apply Prod.ext
  · simp [groupDiff]
  · simp only [groupDiff, Prod.snd_neg, rotate_skew x.1 y.1]
    ring

/-- Normalize the separation to one. The cutoff radius becomes r/R, so the
same annular constant applies at every relative scale. -/
theorem scalarLower_group_kernel_bounds (n : ℕ) (s : ℝ) :
    ∃ B : ℝ, 0 < B ∧
      (∀ r : ℝ, 0 < r → GroupKernelBounds n s (scalarLower s r) B) ∧
      ∀ r : ℝ, 0 < r → ∀ z : Point (n+n), r ≤ gauge z → gauge z ≤ 2 * r →
        |scalarLower s r z| ≤ B * r ^ (-s) := by
  obtain ⟨B, hB, hbound⟩ := scalarLower_annulus_bounds (n+n) s
  refine ⟨B, hB, ?_, ?_⟩
  · intro r hr x y z hR hnear
    let R := gauge (groupDiff n x y)
    let D := gauge (groupDiff n x z)
    let u := normalizeMap (groupDiff n) y R x
    let v := normalizeMap (groupDiff n) y R z
    have hu : gauge u = 1 := by
      rw [show u = scale R⁻¹ (groupDiff n x y) from rfl, gauge_scale (inv_pos.mpr hR)]
      exact inv_mul_cancel₀ hR.ne'
    have hv : gauge v ∈ Icc (1 / 2) 2 := by
      have hl := group_triangle n x z y
      have hh := group_triangle n z x y
      rw [lower_group_swap x z, gauge_neg] at hh
      unfold v normalizeMap R
      rw [gauge_scale (inv_pos.mpr hR), mem_Icc, le_inv_mul_iff₀ hR, inv_mul_le_iff₀ hR]
      constructor <;> linarith only [hl, hh, hR, hnear]
    have he : gauge (groupDiff n u v) = R⁻¹ * D :=
      (group_homogeneous n).gauge_normalizeMap hR y x z
    have hd : dist u v ≤ R⁻¹ * D := by
      refine (dist_le_groupDiff_of_unit hu ?_).trans_eq he
      rw [he, inv_mul_le_iff₀ hR]
      unfold D
      linarith only [hnear]
    have recover (w : Point (n+n)) :
        scalarLower s r w = R ^ (-s) * scalarLower s (r / R) (scale R⁻¹ w) := by
      rw [← scalarLower_scale s (div_pos hr hR) hR, scale_scale_inv hR, mul_div_cancel₀ _ hR.ne']
    have hp := (Real.rpow_pos_of_pos hR (-s)).le
    obtain ⟨hsize, hlip⟩ := hbound (r / R) (div_pos hr hR) u (by rw [hu]; norm_num)
    have hdiff : ‖scalarLower s r (groupDiff n x y) - scalarLower s r (groupDiff n z y)‖ ≤
        B * D * R ^ (-s - 1) := by
      rw [recover (groupDiff n x y), recover (groupDiff n z y), ← mul_sub,
        norm_mul, Real.norm_of_nonneg hp]
      calc
        _ ≤ R ^ (-s) * (B * (R⁻¹ * D)) :=
          mul_le_mul_of_nonneg_left ((hlip v hv).trans (mul_le_mul_of_nonneg_left hd hB.le)) hp
        _ = _ := by rw [Real.rpow_sub_one hR.ne']; ring
    refine ⟨?_, hdiff, ?_⟩
    · rw [recover, norm_mul, Real.norm_of_nonneg hp, mul_comm]
      exact mul_le_mul_of_nonneg_right hsize hp
    · rw [lower_group_swap x y, lower_group_swap z y, scalarLower_neg s hr, scalarLower_neg s hr]
      exact hdiff
  · intro r hr z hl hu
    have hz : gauge (scale r⁻¹ z) ∈ Icc (1 / 2) 2 := by
      rw [gauge_scale (inv_pos.mpr hr), mem_Icc, le_inv_mul_iff₀ hr, inv_mul_le_iff₀ hr]
      constructor <;> linarith
    have h := (hbound 1 zero_lt_one _ hz).1
    rw [Real.norm_eq_abs] at h
    have hp := (Real.rpow_pos_of_pos hr (-s)).le
    rw [scalarLower_rescale s hr, abs_mul, abs_of_nonneg hp, mul_comm]
    exact mul_le_mul_of_nonneg_right h hp

/-- Both difference estimates are stable under subtraction of kernels. -/
theorem GroupKernelBounds.sub {F : Type} [NormedAddCommGroup F]
    {K L : Point (n+n) → F} {A B : ℝ}
    (hK : GroupKernelBounds n s K A) (hL : GroupKernelBounds n s L B) :
    GroupKernelBounds n s (K - L) (A + B) := by
  intro x y z hxy hxz
  obtain ⟨k₀, k₁, k₂⟩ := hK x y z hxy hxz
  obtain ⟨l₀, l₁, l₂⟩ := hL x y z hxy hxz
  simp only [Pi.sub_apply, add_mul]
  refine ⟨(norm_sub_le _ _).trans (add_le_add k₀ l₀), ?_, ?_⟩
  · rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (add_le_add k₁ l₁)
  · rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (add_le_add k₂ l₂)

/-- The same B works for the transition and all lower cuts. The difference
bound costs 2B and requires no ordering or separation of the two radii. -/
theorem scalarLower_bounds (n : ℕ) (s : ℝ) :
    ∃ B : ℝ, 0 < B ∧
      (∀ r : ℝ, 0 < r → GroupKernelBounds n s (scalarLower s r) B) ∧
      (∀ r : ℝ, 0 < r → ∀ z : Point (n+n), r < gauge z → gauge z < 2 * r →
        |scalarLower s r z| ≤ B * r ^ (-s)) ∧
      ∀ r R : ℝ, 0 < r → 0 < R →
        GroupKernelBounds n s (fun z => scalarLower s r z - scalarLower s R z) (2 * B) := by
  obtain ⟨B, hB, hK, ht⟩ := scalarLower_group_kernel_bounds n s
  refine ⟨B, hB, hK, fun r hr z hl hu => ht r hr z hl.le hu.le, ?_⟩
  intro r R hr hR
  rw [two_mul]
  exact (hK r hr).sub (hK R hR)

end Parabolic
