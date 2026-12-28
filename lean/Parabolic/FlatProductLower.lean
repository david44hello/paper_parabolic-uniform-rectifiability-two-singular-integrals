-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Cylinders
public import Parabolic.ProjectionLimit
public import Parabolic.ScalarTest
public import Parabolic.Symmetrize

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic
namespace FlatProduct

private theorem compare_powers {a b A B : ℝ} (hA : 0 < A)
    (h : ∀ r : ℝ, 0 < r → r < 1 → A * r ^ a ≤ B * r ^ b) : b ≤ a := by
  by_contra! hlt
  have hp : 0 < b - a := sub_pos.mpr hlt
  have ht : Tendsto (fun r : ℝ => B * r ^ (b - a)) (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun r : ℝ => B * r ^ (b - a)) (𝓝 0)
        (𝓝 (B * (0 : ℝ) ^ (b - a))) := (tendsto_id.rpow_const (Or.inr hp.le)).const_mul B
    simpa [Real.zero_rpow hp.ne'] using tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi (0 : ℝ)) hlim
  refine hA.not_ge (ge_of_tendsto ht ?_)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with r hr hr'
  change 0 < r at hr
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos hr a)
  rw [mul_assoc B, ← Real.rpow_add hr, sub_add_cancel]
  exact h r hr hr'

/-- Count the same pairs by the two fibers. A positive mass of left centers
and a finite mass of right centers suffice for the exponent comparison. -/
theorem compare_sections {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (m : Measure X) (ν : Measure Y) [SFinite m] [SFinite ν]
    {a b A B : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hm : 0 < m univ)
    (hmf : m univ ≠ ∞) (hνf : ν univ ≠ ∞)
    (h : ∀ r : ℝ, 0 < r → r < 1 → ∃ S : Set (X × Y), MeasurableSet S ∧
      (∀ᵐ x ∂m, ENNReal.ofReal (A * r ^ a) ≤ ν ((fun y => (x, y)) ⁻¹' S)) ∧
      ∀ y, m ((fun x => (x, y)) ⁻¹' S) ≤ ENNReal.ofReal (B * r ^ b)) :
    b ≤ a := by
  refine compare_powers (A := A * (m univ).toReal) (B := B * (ν univ).toReal)
    (mul_pos hA (ENNReal.toReal_pos hm.ne' hmf)) ?_
  intro r hr hr'
  obtain ⟨S, hS, hlo, hup⟩ := h r hr hr'
  have hmass : ENNReal.ofReal (A * r ^ a) * m univ ≤ ENNReal.ofReal (B * r ^ b) * ν univ := by
    rw [← lintegral_const, ← lintegral_const]
    refine le_trans (b := m.prod ν S) ?_ ?_
    · rw [Measure.prod_apply hS]
      exact lintegral_mono_ae hlo
    · rw [Measure.prod_apply_symm hS]
      exact lintegral_mono hup
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hνf) hmass
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), mul_right_comm A, mul_right_comm B] at he
  exact he

variable {j d : ℕ} {μ : Measure (Point d)} {s C : ℝ}

private def ω (j : ℕ) : ℝ := ((volume : Measure (Space j)) (Metric.ball 0 1)).toReal

private theorem ω_pos (j : ℕ) : 0 < ω j :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne' measure_ball_ne_top

private theorem disk_volume (v : Space j) {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball v r) = ENNReal.ofReal (ω j * r ^ (j : ℝ)) := by
  rw [(volume : Measure (Space j)).addHaar_ball_of_pos v hr, finrank_euclideanSpace_fin,
    Real.rpow_natCast, mul_comm (ω j), ENNReal.ofReal_mul (by positivity), ω,
    ENNReal.ofReal_toReal measure_ball_ne_top]

private theorem ball_finite (hμ : ADR par s C μ) (p : Point d) (r : ℝ) :
    μ (ball par p r) ≠ ∞ := by
  have := hμ.regular
  have hsub : ball par p r ⊆ closedBall par p r :=
    fun q hx => (show gauge (par p q) < r from hx).le
  exact ((measure_mono hsub).trans_lt (isCompact_closedBall_par p r).measure_lt_top).ne

/-- A single affine horizontal slice in the support forces the lower
dimension bound, regardless of the rest of the support. -/
theorem slice_le (hμ : ADR par s C μ) (hb : ∀ R, Below par μ R)
    (L : Space j →ₗᵢ[ℝ] Space d) (a : Space d) (t : ℝ)
    (hslice : ∀ v, (a + L v, t) ∈ μ.support) : (j : ℝ) ≤ s := by
  have := hμ.regular
  have hC := hμ.positive
  let P := fun v : Space j => (a + L v, t)
  have hc : Continuous P := (continuous_const.add L.continuous).prodMk continuous_const
  have he (v w) : gauge (par (P v) (P w)) = dist v w := by
    simp only [P, par, Prod.mk_sub_mk, add_sub_add_left_eq_sub, sub_self, gauge_time_zero,
      ← map_sub, L.norm_map, dist_eq_norm]
  let D := Metric.ball (0 : Space j) 1
  let K := ball par (P 0) 2
  have hw := ω_pos j
  refine compare_sections (volume.restrict D) (μ.restrict K) (A := C⁻¹)
    (B := ω j * 2 ^ (j : ℝ)) (by positivity) (by positivity) ?_ ?_ ?_ ?_
  · rw [Measure.restrict_apply_univ]
    exact Metric.measure_ball_pos volume _ zero_lt_one
  · rw [Measure.restrict_apply_univ]
    exact measure_ball_ne_top
  · rw [Measure.restrict_apply_univ]
    exact ball_finite hμ _ _
  intro r hr hr'
  let S : Set (Space j × Point d) := {z | gauge (par (P z.1) z.2) < r}
  have hm : MeasurableSet S :=
    (isOpen_Iio.preimage (continuous_gauge.comp ((hc.comp continuous_fst).sub continuous_snd))).measurableSet
  refine ⟨S, hm, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem (show MeasurableSet D from measurableSet_ball)] with v hv
    change ENNReal.ofReal (C⁻¹ * r ^ s) ≤ (μ.restrict K) (ball par (P v) r)
    have hsub : ball par (P v) r ⊆ K := by
      intro q hq
      have hv' : gauge (par (P 0) (P v)) < 1 := by rw [he, dist_comm]; exact hv
      exact (par_triangle (P 0) (P v) q).trans_lt
        (by linarith only [hv', hr', show gauge (par (P v) q) < r from hq])
    rw [Measure.restrict_apply (measurable_ball _ _), inter_eq_left.mpr hsub,
      mul_comm, ← div_eq_mul_inv]
    exact (hμ.bounds _ (hslice v) r hr (hb r)).1
  · intro q
    let T := (fun v => (v, q)) ⁻¹' S
    change (volume.restrict D) T ≤ _
    rcases T.eq_empty_or_nonempty with h | ⟨v, hv⟩
    · rw [h, measure_empty]
      exact zero_le
    have hsub : T ⊆ Metric.ball v (2 * r) := by
      intro w hw'
      rw [Metric.mem_ball, ← he]
      have hq : gauge (par q (P v)) < r := by rw [gauge_par_comm]; exact hv
      exact (par_triangle (P w) q (P v)).trans_lt
        (by linarith only [hq, show gauge (par (P w) q) < r from hw'])
    refine (Measure.restrict_le_self T).trans ((measure_mono hsub).trans ?_)
    rw [disk_volume v (by positivity), Real.mul_rpow zero_le_two hr.le, mul_assoc]

private theorem ball_upper (hμ : ADR par s C μ) (hb : ∀ R, Below par μ R)
    (p : Point d) {r : ℝ} (hr : 0 < r) :
    μ (ball par p (3*r)) ≤ ENNReal.ofReal (C * 6^s * r^s) := by
  rcases eq_zero_or_pos (μ (ball par p (3*r))) with hz | hp
  · rw [hz]; exact zero_le
  obtain ⟨q, hq, hqs⟩ := Measure.nonempty_inter_support_of_pos hp
  have hsub : ball par p (3*r) ⊆ ball par q (6*r) := by
    intro x hx
    have hqp : gauge (par q p) < 3*r := by rw [gauge_par_comm]; exact hq
    exact (par_triangle q p x).trans_lt
      (by linarith only [hqp, show gauge (par p x) < 3*r from hx])
  refine (measure_mono hsub).trans ((hμ.bounds q hqs (6*r) (by positivity) (hb _)).2.trans_eq ?_)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 6) hr.le, mul_assoc]

/-- A spatial disk crossed with a time interval of length 2r² inside a ball of radius 3r. -/
private theorem volume_lower (x : Point j) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (2 * ω j * r ^ ((j : ℝ) + 2)) ≤
      (volume.prod volume) (ball par x (3*r)) := by
  let T := Ioo (x.2 - r^2) (x.2 + r^2)
  have hsub : Metric.ball x.1 r ×ˢ T ⊆ ball par x (3*r) := by
    intro y hy
    have hxy : y - x ∈ cylinder j r := by
      constructor
      · rw [Metric.mem_ball, dist_zero_right, Prod.fst_sub, ← dist_eq_norm]
        exact hy.1
      · change y.2 - x.2 ∈ Ioo (-(r^2)) (r^2)
        have h : x.2 - r^2 < y.2 ∧ y.2 < x.2 + r^2 := hy.2
        exact ⟨by linarith, by linarith⟩
    have h : gauge (par 0 (y - x)) < 3*r := cylinder_ball hr hxy
    change gauge (par x y) < 3*r
    rwa [par, show x - y = 0 - (y - x) by abel]
  refine le_trans ?_ (measure_mono hsub)
  have hw := ω_pos j
  rw [Measure.prod_prod, disk_volume _ hr, show volume T = ENNReal.ofReal (2 * r^2) by
    unfold T; rw [Real.volume_Ioo]; congr 1; ring]
  rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_add hr, Real.rpow_two]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

/-- The ambient product of a j-plane with the whole time axis carries
parabolic volume of order j + 2, even if the support occupies only part of it. -/
theorem le_plane_add_two (hμ : ADR par s C μ) (hb : ∀ R, Below par μ R)
    (hz : 0 ∈ μ.support) (L : Space j →ₗᵢ[ℝ] Space d)
    (hsupp : ∀ p ∈ μ.support, ∃ v, L v = p.1) : s ≤ (j : ℝ) + 2 := by
  have := hμ.regular
  have hC := hμ.positive
  let P := fun z : Point j => (L z.1, z.2)
  have hc : Continuous P := (L.continuous.comp continuous_fst).prodMk continuous_snd
  have he (v w) : gauge (par (P v) (P w)) = gauge (par v w) := by
    simp only [P, par, gauge, Prod.fst_sub, Prod.snd_sub, ← map_sub, L.norm_map]
  let D := ball par (0 : Point d) 1
  let K := ball par (0 : Point j) 4
  let ν : Measure (Point j) := volume.prod volume
  have hw := ω_pos j
  refine compare_sections (μ.restrict D) (ν.restrict K) (A := 2 * ω j)
    (B := C * 6^s) (by positivity) (by positivity) ?_ ?_ ?_ ?_
  · rw [Measure.restrict_apply_univ]
    exact (ENNReal.ofReal_pos.mpr (by positivity)).trans_le
      (hμ.bounds _ hz 1 zero_lt_one (hb 1)).1
  · rw [Measure.restrict_apply_univ]
    exact ball_finite hμ _ _
  · rw [Measure.restrict_apply_univ]
    have hsub : K ⊆ closedBall par 0 4 := fun q hq => (show gauge (par 0 q) < 4 from hq).le
    exact ((measure_mono hsub).trans_lt (isCompact_closedBall_par 0 4).measure_lt_top).ne
  intro r hr hr'
  let S : Set (Point d × Point j) := {z | gauge (par z.1 (P z.2)) < 3*r}
  have hm : MeasurableSet S :=
    (isOpen_Iio.preimage (continuous_gauge.comp (continuous_fst.sub (hc.comp continuous_snd)))).measurableSet
  refine ⟨S, hm, ?_, ?_⟩
  · filter_upwards [ae_restrict_mem (show MeasurableSet D from measurable_ball _ _),
      ae_restrict_of_ae (Measure.support_mem_ae (μ := μ))] with x hx hxs
    obtain ⟨v, hv⟩ := hsupp x hxs
    let z : Point j := (v, x.2)
    have hz' : P z = x := by simp [P, z, hv]
    have hz0 : gauge (par 0 z) < 1 := by
      rw [← he, hz', show P 0 = 0 by simp [P]]
      exact hx
    rw [Measure.restrict_apply' (show MeasurableSet K from measurable_ball _ _)]
    refine (volume_lower z hr).trans (measure_mono ?_)
    intro w hw'
    have hd : gauge (par z w) < 3*r := hw'
    constructor
    · change gauge (par x (P w)) < 3*r
      rwa [← hz', he]
    · exact (par_triangle 0 z w).trans_lt (by linarith only [hz0, hd, hr'])
  · intro w
    refine le_trans (Measure.restrict_le_self _) (le_trans (measure_mono ?_)
      (ball_upper hμ hb (P w) hr))
    intro x hx
    change gauge (par (P w) x) < 3*r
    rw [gauge_par_comm]
    exact hx

/-- Orthonormal coordinates on any spatial subspace, including the zero plane. -/
theorem spatial_isometry (V : Submodule ℝ (Space d)) :
    ∃ L : Space (Module.finrank ℝ V) →ₗᵢ[ℝ] Space d, LinearMap.range L.toLinearMap = V := by
  let e := (stdOrthonormalBasis ℝ V).repr.symm
  refine ⟨V.subtypeₗᵢ.comp e.toLinearIsometry, ?_⟩
  ext x
  constructor
  · rintro ⟨v, rfl⟩
    exact (e v).property
  · intro hx
    refine ⟨e.symm ⟨x, hx⟩, ?_⟩
    change (e (e.symm ⟨x, hx⟩)).val = x
    rw [e.apply_symm_apply]

end FlatProduct

variable {d : ℕ} {μ : Measure (Point d)} {s C : ℝ} {V : Submodule ℝ (Space d)}

theorem ADR.finrank_le_of_slice (hμ : ADR par s C μ) (hb : ∀ R, Below par μ R)
    (a : Space d) (t : ℝ) (hslice : ∀ v ∈ V, (a + v, t) ∈ μ.support) :
    (Module.finrank ℝ V : ℝ) ≤ s := by
  obtain ⟨L, hL⟩ := FlatProduct.spatial_isometry V
  refine FlatProduct.slice_le hμ hb L a t fun v => hslice (L v) ?_
  exact hL.le ⟨v, rfl⟩

theorem ADR.le_finrank_add_two_of_subspace (hμ : ADR par s C μ) (hb : ∀ R, Below par μ R)
    (hz : 0 ∈ μ.support) (hsupp : ∀ p ∈ μ.support, p.1 ∈ V) :
    s ≤ (Module.finrank ℝ V : ℝ) + 2 := by
  obtain ⟨L, hL⟩ := FlatProduct.spatial_isometry V
  apply FlatProduct.le_plane_add_two hμ hb hz L
  intro p hp
  have hm := hsupp p hp
  rw [← hL] at hm
  exact hm

/-- Exact product support supplies the full slice at time zero and the
ambient spatial containment. No regularity of the time set is required. -/
theorem ADR.product_support_dimension (hμ : ADR par s C μ) (hb : ∀ R, Below par μ R)
    (hz : 0 ∈ μ.support) {T : Set ℝ} (he : μ.support = {p | p.1 ∈ V ∧ p.2 ∈ T}) :
    (Module.finrank ℝ V : ℝ) ≤ s ∧ s ≤ (Module.finrank ℝ V : ℝ) + 2 := by
  have ht : (0 : ℝ) ∈ T := by rw [he] at hz; exact hz.2
  constructor
  · apply hμ.finrank_le_of_slice hb 0 0
    intro v hv
    rw [he, zero_add]
    exact ⟨hv, ht⟩
  · apply hμ.le_finrank_add_two_of_subspace hb hz
    intro p hp
    rw [he] at hp
    exact hp.1
end Parabolic
