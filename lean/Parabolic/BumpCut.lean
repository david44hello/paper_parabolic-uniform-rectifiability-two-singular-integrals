-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Normalize

@[expose] public section
open Set Filter
open scoped ContDiff Topology RealInnerProductSpace
noncomputable section
namespace Parabolic

namespace BumpCut
variable {d n : ℕ}

/-- A fixed smooth profile with a collar of zeros before radius two. -/
def unitCut (z : Point d) : ℝ := Real.smoothTransition (2 - gauge z ^ 4)

/-- The normalized time derivative of the profile. -/
def unitTime (z : Point d) : ℝ := fderiv ℝ unitCut z (0, 1)

theorem smooth_unitCut : ContDiff ℝ ∞ (unitCut : Point d → ℝ) := by
  have h : ContDiff ℝ ∞ (fun z : Point d => gauge z ^ 4) := by
    simp_rw [gauge_fourth, show (4 : ℕ) = 2 * 2 by decide, pow_mul]
    exact ((contDiff_fst.norm_sq ℝ).pow 2).add (contDiff_const.mul (contDiff_snd.pow 2))
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub h)

theorem smooth_unitTime : ContDiff ℝ ∞ (unitTime : Point d → ℝ) :=
  (smooth_unitCut.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem unitCut_mem (z : Point d) : unitCut z ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

theorem unitCut_one {z : Point d} (hz : gauge z ≤ 1) : unitCut z = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have h := pow_le_pow_left₀ (show 0 ≤ gauge z from Real.sqrt_nonneg _) hz 4
  linarith

theorem unit_zero {z : Point d} (hz : 2 ≤ gauge z) : unitCut z = 0 ∧ unitTime z = 0 := by
  have h : unitCut =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
    have hz' : 2 < gauge z ^ 4 :=
      lt_of_lt_of_le (by norm_num : (2 : ℝ) < 2 ^ 4) (pow_le_pow_left₀ zero_le_two hz 4)
    filter_upwards [((continuous_gauge.pow 4).continuousAt (x := z)).eventually
      (lt_mem_nhds hz')] with y hy
    exact Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr (le_of_lt hy))
  refine ⟨h.eq_of_nhds, ?_⟩
  rw [unitTime, h.fderiv_eq, fderiv_const_apply]
  rfl

private theorem time_bound (z : Point d) : 4 * |z.2| ≤ gauge z ^ 2 := by
  apply le_of_sq_le_sq _ (sq_nonneg _)
  rw [← pow_mul, show (2 : ℕ) * 2 = 4 by decide, gauge_fourth, mul_pow, sq_abs]
  linarith [show 0 ≤ ‖z.1‖ ^ 4 by positivity]

private theorem compact_of_outer_zero {F : Point d → ℝ} (hz : ∀ z, 2 ≤ gauge z → F z = 0) :
    HasCompactSupport F := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Point d) 2)
  intro z hne
  have hg : gauge z < 2 := lt_of_not_ge fun h => hne (hz z h)
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  refine ⟨(spatial_le_gauge _).trans hg.le, ?_⟩
  have h := pow_le_pow_left₀ (show 0 ≤ gauge z from Real.sqrt_nonneg _) hg.le 2
  linarith [time_bound z]

private theorem gauge_swap (x y : Point (n+n)) :
    gauge (groupDiff n x y) = gauge (groupDiff n y x) := by
  have he : groupDiff n x y = -groupDiff n y x := by
    apply Prod.ext
    · simp [groupDiff]
    · simp only [groupDiff, Prod.snd_neg, rotate_skew y.1 x.1]
      ring
  rw [he, gauge_neg]

private theorem norm_rotate (x : Space (n+n)) : ‖rotate x‖ = ‖x‖ := by
  have h : rotate (rotate x) = -x := by
    ext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;>
      simp only [rotate_left, rotate_right, PiLp.neg_apply]
  apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : 2 ≠ 0)).mp
  rw [← real_inner_self_eq_norm_sq, rotate_skew, h, inner_neg_left, neg_neg,
    real_inner_self_eq_norm_sq]

private theorem shear_bound {a b D : ℝ} (h₀ : 0 ≤ D) (hd : D ≤ 1)
    (hi : |b| ≤ 2 * D) (ht : 4 * |a - b / 2| ≤ D ^ 2) : |a| ≤ 2 * D := by
  have hab : |a - b / 2| ≤ D := by nlinarith
  obtain ⟨hi₁, hi₂⟩ := abs_le.mp hi
  obtain ⟨ht₁, ht₂⟩ := abs_le.mp hab
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Close to the support, the shear in the time difference is controlled by
the horizontal displacement. -/
private theorem near_dist {x y : Point (n+n)} (hy : gauge y ≤ 2)
    (hd : gauge (groupDiff n x y) ≤ 1) : dist x y ≤ 2 * gauge (groupDiff n x y) := by
  have h0 : 0 ≤ gauge (groupDiff n x y) := Real.sqrt_nonneg _
  have hx : ‖x.1 - y.1‖ ≤ gauge (groupDiff n x y) := spatial_le_gauge (groupDiff n x y)
  have hi : |inner ℝ (rotate y.1) x.1| ≤ 2 * gauge (groupDiff n x y) := by
    have h := abs_real_inner_le_norm (rotate y.1) (x.1 - y.1)
    rw [inner_sub_right, rotate_orthogonal, sub_zero, norm_rotate] at h
    exact h.trans (mul_le_mul ((spatial_le_gauge y).trans hy) hx (norm_nonneg _) zero_le_two)
  rw [Prod.dist_eq, max_le_iff]
  constructor
  · rw [dist_eq_norm]
    exact hx.trans (le_mul_of_one_le_left h0 one_le_two)
  · rw [Real.dist_eq]
    exact shear_bound (a := x.2 - y.2) h0 hd hi (time_bound (groupDiff n x y))

/-- A compactly supported smooth profile in the radius-two ball has a global
Lipschitz bound in group distance. -/
theorem profile_bounds (F : Point (n+n) → ℝ) (hs : ContDiff ℝ ∞ F)
    (hz : ∀ z, 2 ≤ gauge z → F z = 0) :
    ∃ C : ℝ, 0 < C ∧ (∀ z, |F z| ≤ C) ∧
      ∀ x y, |F x - F y| ≤ C * gauge (groupDiff n x y) := by
  have hc := compact_of_outer_zero hz
  obtain ⟨L, hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hs (by simp)
  obtain ⟨A, hA⟩ := hc.exists_bound_of_continuous hs.continuous
  have hb (z) : |F z| ≤ |A| := (hA z).trans (le_abs_self _)
  let C := 2 * (L : ℝ) + 2 * |A| + 1
  have hC : 0 < C := by unfold C; positivity
  have hL' : 2 * (L : ℝ) ≤ C := by unfold C; linarith [abs_nonneg A]
  have hA' : 2 * |A| ≤ C := by unfold C; linarith [L.coe_nonneg]
  refine ⟨C, hC, fun z => by linarith [hb z, abs_nonneg A], ?_⟩
  intro x y
  have h0 : 0 ≤ gauge (groupDiff n x y) := Real.sqrt_nonneg _
  by_cases hd : gauge (groupDiff n x y) ≤ 1
  · by_cases ho : 2 ≤ gauge x ∧ 2 ≤ gauge y
    · rw [hz x ho.1, hz y ho.2, sub_self, abs_zero]
      exact mul_nonneg hC.le h0
    have hxy : dist x y ≤ 2 * gauge (groupDiff n x y) := by
      by_cases hy : 2 ≤ gauge y
      · have hx : gauge x ≤ 2 := le_of_not_ge fun h => ho ⟨h, hy⟩
        rw [dist_comm, gauge_swap]
        exact near_dist hx (by rwa [gauge_swap])
      exact near_dist (le_of_not_ge hy) hd
    rw [← Real.dist_eq]
    exact (hL.dist_le_mul_of_le hxy).trans (by
      rw [← mul_assoc, mul_comm (L : ℝ)]
      exact mul_le_mul_of_nonneg_right hL' h0)
  · exact (abs_sub _ _).trans ((show |F x| + |F y| ≤ C by linarith [hb x, hb y]).trans
      (le_mul_of_one_le_right hC.le (le_of_not_ge hd)))

def phi (r : ℝ) (U x : Point (n+n)) : ℝ :=
  unitCut (normalizeMap (groupDiff n) U r x)

def psi (r : ℝ) (U x : Point (n+n)) : ℝ :=
  unitTime (normalizeMap (groupDiff n) U r x)

private theorem smooth_map (r : ℝ) (U : Point (n+n)) :
    ContDiff ℝ ∞ (normalizeMap (groupDiff n) U r) := by
  unfold normalizeMap groupDiff scale
  dsimp only
  have hi : ContDiff ℝ ∞ (fun q : Point (n+n) => inner ℝ (rotate U.1) q.1) :=
    contDiff_const.inner ℝ contDiff_fst
  fun_prop

theorem smooth_phi (r : ℝ) (U : Point (n+n)) : ContDiff ℝ ∞ (phi r U) :=
  smooth_unitCut.comp (smooth_map r U)

theorem smooth_psi (r : ℝ) (U : Point (n+n)) : ContDiff ℝ ∞ (psi r U) :=
  smooth_unitTime.comp (smooth_map r U)

theorem hasDerivAt_phi (r : ℝ) (U x : Point (n+n)) :
    HasDerivAt (fun t => phi r U (x.1, t)) (psi r U x / r ^ 2) x.2 := by
  let P := fun t => normalizeMap (groupDiff n) U r (x.1, t)
  have hP : HasDerivAt P ((r⁻¹) ^ 2 • ((0, 1) : Point (n+n))) x.2 := by
    have ht := (((hasDerivAt_id' x.2).sub_const U.2).sub_const
      (inner ℝ (rotate U.1) x.1 / 2)).const_mul ((r⁻¹) ^ 2)
    simpa only [Prod.smul_mk, smul_zero, smul_eq_mul, mul_one] using!
      (hasDerivAt_const x.2 (r⁻¹ • (x.1 - U.1))).prodMk ht
  have h := ((smooth_unitCut.differentiable (by simp) (P x.2)).hasFDerivAt).comp_hasDerivAt
    x.2 hP
  rw [map_smul, smul_eq_mul, inv_pow, mul_comm, ← div_eq_mul_inv] at h
  exact h

variable {r : ℝ}

private theorem gauge_center (hr : 0 < r) (U x : Point (n+n)) :
    gauge (normalizeMap (groupDiff n) U r x) = r⁻¹ * gauge (groupDiff n U x) := by
  rw [normalizeMap, gauge_scale (inv_pos.mpr hr), gauge_swap]

theorem phi_one (hr : 0 < r) {U x : Point (n+n)} (hx : gauge (groupDiff n U x) ≤ r) :
    phi r U x = 1 := by
  apply unitCut_one
  rw [gauge_center hr, inv_mul_le_iff₀ hr, mul_one]
  exact hx

theorem outer_zero (hr : 0 < r) {U x : Point (n+n)} (hx : 2 * r ≤ gauge (groupDiff n U x)) :
    phi r U x = 0 ∧ psi r U x = 0 := by
  apply unit_zero
  rw [gauge_center hr, le_inv_mul_iff₀ hr, mul_comm r]
  exact hx

private theorem scale_lip {F : Point (n+n) → ℝ} {C B : ℝ} (hr : 0 < r)
    (hl : ∀ x y, |F x - F y| ≤ C * gauge (groupDiff n x y)) (hC : C ≤ B)
    (U x y : Point (n+n)) :
    |F (normalizeMap (groupDiff n) U r x) - F (normalizeMap (groupDiff n) U r y)| ≤
      B / r * gauge (groupDiff n x y) := by
  refine (hl _ _).trans ?_
  rw [(group_homogeneous n).gauge_normalizeMap hr, ← mul_assoc, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (inv_pos.mpr hr).le) (Real.sqrt_nonneg _)

/-- Both normalized profiles have the same global bound at every scale and center. -/
theorem uniform_bounds (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ r : ℝ, 0 < r →
      (∀ U x : Point (n+n), |psi r U x| ≤ B) ∧
      (∀ U x y, |phi r U x - phi r U y| ≤ B / r * gauge (groupDiff n x y)) ∧
      (∀ U x y, |psi r U x - psi r U y| ≤ B / r * gauge (groupDiff n x y)) := by
  obtain ⟨A, hA, _, hφ⟩ := profile_bounds (n := n) unitCut smooth_unitCut
    (fun _ hz => (unit_zero hz).1)
  obtain ⟨C, _, hb, hψ⟩ := profile_bounds (n := n) unitTime smooth_unitTime
    (fun _ hz => (unit_zero hz).2)
  refine ⟨max A C, lt_max_of_lt_left hA, ?_⟩
  intro r hr
  exact ⟨fun U x => (hb _).trans (le_max_right _ _),
    scale_lip hr hφ (le_max_left _ _), scale_lip hr hψ (le_max_right _ _)⟩

end BumpCut

/-- Smooth Heisenberg cutoffs and their scaled time derivatives, with a
single constant for all positive radii and all translates. -/
theorem exists_group_bump_cut (n : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ r : ℝ, 0 < r → ∃ φ ψ : Point (n+n) → Point (n+n) → ℝ,
      (∀ U x, φ U x ∈ Icc (0 : ℝ) 1) ∧
      (∀ U x, gauge (groupDiff n U x) ≤ r → φ U x = 1) ∧
      (∀ U x, 2 * r ≤ gauge (groupDiff n U x) → φ U x = 0 ∧ ψ U x = 0) ∧
      (∀ U x, HasDerivAt (fun t => φ U (x.1, t)) (ψ U x / r ^ 2) x.2) ∧
      (∀ U x, |ψ U x| ≤ B) ∧
      (∀ U x y, |φ U x - φ U y| ≤ B / r * gauge (groupDiff n x y)) ∧
      (∀ U x y, |ψ U x - ψ U y| ≤ B / r * gauge (groupDiff n x y)) ∧
      (∀ U, ContDiff ℝ ∞ (φ U) ∧ ContDiff ℝ ∞ (ψ U)) := by
  obtain ⟨B, hB, hb⟩ := BumpCut.uniform_bounds n
  refine ⟨B, hB, ?_⟩
  intro r hr
  obtain ⟨hψ, hφlip, hψlip⟩ := hb r hr
  exact ⟨BumpCut.phi r, BumpCut.psi r, fun _ _ => BumpCut.unitCut_mem _,
    fun _ _ => BumpCut.phi_one hr, fun _ _ => BumpCut.outer_zero hr, BumpCut.hasDerivAt_phi r,
    hψ, hφlip, hψlip, fun U => ⟨BumpCut.smooth_phi r U, BumpCut.smooth_psi r U⟩⟩
end Parabolic
