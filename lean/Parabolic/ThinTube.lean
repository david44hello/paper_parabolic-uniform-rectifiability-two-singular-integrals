-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.FlatProductLower
public import Parabolic.MetricData

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d k j : ℕ} {μ : Measure (Point d)} {C R ε r : ℝ}
  {V : Submodule ℝ (Space d)} {a : Space d} {x q : Point d}

namespace ThinTube

/-- The fixed-radius mass comparison underlying FlatProduct.compare_sections. -/
theorem section_bound {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (m : Measure X) (ν : Measure Y) [SFinite m] [SFinite ν]
    {S : Set (X × Y)} (hm : MeasurableSet S) {b c : ℝ≥0∞}
    (hl : ∀ᵐ x ∂m, b ≤ ν ((fun y => (x,y)) ⁻¹' S))
    (hu : ∀ y, m ((fun x => (x,y)) ⁻¹' S) ≤ c) :
    b * m univ ≤ c * ν univ := by
  rw [← lintegral_const, ← lintegral_const]
  refine le_trans (b := m.prod ν S) ?_ ?_
  · rw [Measure.prod_apply hm]
    exact lintegral_mono_ae hl
  · rw [Measure.prod_apply_symm hm]
    exact lintegral_mono hu

def ω (j : ℕ) : ℝ := ((volume : Measure (Space j)) (Metric.ball 0 1)).toReal

theorem omega_pos (j : ℕ) : 0 < ω j :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne' measure_ball_ne_top

/-- Product box with spatial and temporal half-widths u and t. -/
def box (z : Space j) (b u t : ℝ) : Set (Point j) :=
  Metric.ball z u ×ˢ Ioo (b-t) (b+t)

theorem box_meas (z : Space j) (b u t : ℝ) : MeasurableSet (box z b u t) :=
  measurableSet_ball.prod measurableSet_Ioo

theorem box_volume (z : Space j) (b : ℝ) {u : ℝ} (hu : 0 < u) (t : ℝ) :
    (volume.prod volume) (box z b u t) = ENNReal.ofReal (ω j * u^j * (2*t)) := by
  have hw := omega_pos j
  have he : volume (Metric.ball z u) = ENNReal.ofReal (ω j * u^j) := by
    rw [(volume : Measure (Space j)).addHaar_ball_of_pos z hu, finrank_euclideanSpace_fin,
      mul_comm (ω j), ENNReal.ofReal_mul (by positivity), ω,
      ENNReal.ofReal_toReal measure_ball_ne_top]
  rw [box, Measure.prod_prod, he, Real.volume_Ioo, ← ENNReal.ofReal_mul (by positivity),
    show b+t-(b-t) = 2*t by ring]

/-- Coordinates for the nearest point on the affine plane through a. -/
theorem plane_coordinates (a : Space d) (V : Submodule ℝ (Space d))
    (hj : Module.finrank ℝ V = j) :
    ∃ (L : Space j →ₗᵢ[ℝ] Space d) (P : Point d → Space j),
      (∀ q, dist q.1 (a + L (P q)) = spatialDistance a V q) ∧
      ∀ x q, dist (P q) (P x) ≤ gauge (par x q) := by
  obtain ⟨L,hL⟩ : ∃ L : Space j →ₗᵢ[ℝ] Space d, LinearMap.range L.toLinearMap = V := by
    rw [← hj]
    exact FlatProduct.spatial_isometry V
  have hex (q : Point d) : ∃ v, L v = V.starProjection (q.1-a) := by
    change V.starProjection (q.1-a) ∈ LinearMap.range L.toLinearMap
    rw [hL]
    exact V.starProjection_apply_mem _
  choose P hP using hex
  refine ⟨L,P,?_,?_⟩
  · intro q
    rw [hP, spatialDistance, ← V.dist_starProjection_eq_infDist, dist_eq_norm, dist_eq_norm]
    congr 1
    abel
  · intro x q
    rw [dist_comm, ← L.isometry.dist_eq, hP, hP, dist_eq_norm, ← map_sub, sub_sub_sub_cancel_right]
    exact (V.norm_starProjection_apply_le _).trans (spatial_le_gauge (par x q))

variable {L : Space j →ₗᵢ[ℝ] Space d} {P : Point d → Space j}

/-- A small box around the projected point stays within the common
parameter box. The time margin follows from 4|t| ≤ gauge². -/
theorem small_box_subset (hr : 0 < r) (hrR : r ≤ R)
    (hq : q ∈ ball par x R) (hP : dist (P q) (P x) ≤ gauge (par x q)) :
    box (P q) q.2 r (r^2/2) ⊆ box (P x) x.2 (3*R) (R^2) := by
  intro z hz
  have hq' : gauge (par x q) < R := hq
  constructor
  · have hz' : dist z.1 (P q) < r := hz.1
    change dist z.1 (P x) < 3*R
    exact (dist_triangle _ (P q) _).trans_lt (by linarith)
  · have ht := (four_mul_abs_snd_le_gauge_sq (par x q)).trans
      (pow_le_pow_left₀ (gauge_nonneg _) hq'.le 2)
    change 4 * |x.2-q.2| ≤ R^2 at ht
    have htime : q.2 - r^2/2 < z.2 ∧ z.2 < q.2 + r^2/2 := hz.2
    have hsq := pow_le_pow_left₀ hr.le hrR 2
    change x.2 - R^2 < z.2 ∧ z.2 < x.2 + R^2
    constructor <;> linarith [le_abs_self (x.2-q.2),neg_le_abs (x.2-q.2)]

def chart (a : Space d) (L : Space j →ₗᵢ[ℝ] Space d) (z : Point j) : Point d :=
  (a + L z.1, z.2)

/-- The small parameter box gives a whole fiber of nearby points. -/
theorem small_box_near (hr : 0 < r) {v : Space j} (hd : dist q.1 (a + L v) < r)
    {z : Point j} (hz : z ∈ box v q.2 r (r^2/2)) :
    q ∈ ball par (chart a L z) (4*r) := by
  let y : Point d := (a + L v,q.2)
  have hcy : par (chart a L z) y ∈ cylinder d r := by
    constructor
    · rw [Metric.mem_ball,dist_zero_right]
      change ‖a + L z.1 - (a + L v)‖ < r
      rw [add_sub_add_left_eq_sub, ← map_sub, L.norm_map, ← dist_eq_norm]
      exact hz.1
    · have ht : q.2 - r^2/2 < z.2 ∧ z.2 < q.2 + r^2/2 := hz.2
      change -(r^2) < z.2 - q.2 ∧ z.2 - q.2 < r^2
      constructor <;> linarith [sq_nonneg r]
  have hnear : gauge (par (chart a L z) y) < 3*r := by
    have ht : gauge (par 0 (par (chart a L z) y)) < 3*r := cylinder_ball hr hcy
    simpa only [par, zero_sub, gauge_neg] using ht
  have hy : gauge (par y q) < r := by
    rw [gauge_par_comm]
    change gauge (q.1 - (a + L v), q.2 - q.2) < r
    rw [sub_self,gauge_time_zero,← dist_eq_norm]
    exact hd
  exact (par_triangle (chart a L z) y q).trans_lt (by linarith)

/-- Compare the mass of the tube times the small parameter volume with
the mass bound for one ambient ball times the large parameter volume. -/
theorem mass_comparison [SFinite μ] {G : ℝ}
    (hupper : ∀ y t, 0 < t → μ (ball par y t) ≤ ENNReal.ofReal (G * t^((k:ℝ)+2)))
    (hj : Module.finrank ℝ V = j) (a : Space d) (x : Point d)
    (hr : 0 < r) (hrR : r ≤ R) :
    ENNReal.ofReal (ω j * r^(j+2)) *
      μ (ball par x R ∩ {q | spatialDistance a V q < r}) ≤
      ENNReal.ofReal (G * (4*r)^((k:ℝ)+2)) *
        ENNReal.ofReal (2 * ω j * 3^j * R^(j+2)) := by
  obtain ⟨L,P,hnear,hproj⟩ := plane_coordinates a V hj
  let D := ball par x R ∩ {q | spatialDistance a V q < r}
  let U := box (P x) x.2 (3*R) (R^2)
  let ν : Measure (Point j) := volume.prod volume
  let S := {z : Point d × Point j | gauge (par (chart a L z.2) z.1) < 4*r}
  have hR := hr.trans_le hrR
  have hc : Continuous (chart a L) :=
    (continuous_const.add (L.continuous.comp continuous_fst)).prodMk continuous_snd
  have hS : MeasurableSet S := (isOpen_Iio.preimage
    (continuous_gauge.comp ((hc.comp continuous_snd).sub continuous_fst))).measurableSet
  have hd : Continuous (spatialDistance a V) :=
    (Metric.continuous_infDist_pt _).comp (continuous_fst.sub continuous_const)
  have hD : MeasurableSet D :=
    (measurable_ball _ _).inter (measurableSet_lt hd.measurable measurable_const)
  have hU : ν U = ENNReal.ofReal (2 * ω j * 3^j * R^(j+2)) := by
    unfold ν U
    rw [box_volume _ _ (by positivity), mul_pow, pow_add]
    exact congrArg ENNReal.ofReal (by ring)
  rw [← hU, ← Measure.restrict_apply_univ (μ := μ) (s := D),
    ← Measure.restrict_apply_univ (μ := ν) (s := U)]
  refine section_bound (μ.restrict D) (ν.restrict U) hS ?_ ?_
  · filter_upwards [ae_restrict_mem hD] with q hq
    have hbox : ν (box (P q) q.2 r (r^2/2)) = ENNReal.ofReal (ω j * r^(j+2)) := by
      unfold ν
      rw [box_volume _ _ hr, pow_add]
      exact congrArg ENNReal.ofReal (by ring)
    rw [← hbox, Measure.restrict_apply' (show MeasurableSet U from box_meas _ _ _ _)]
    apply measure_mono
    intro z hz
    have hdist := (hnear q).trans_lt hq.2
    exact ⟨small_box_near hr hdist hz,small_box_subset hr hrR hq.1 (hproj x q) hz⟩
  · intro z
    exact (Measure.restrict_le_self (ball par (chart a L z) (4*r))).trans
      (hupper _ _ (by positivity))

/-- Fixed-scale tube bound under upper growth alone. Cancellation of the
spatial unit volume leaves exactly the codimension power of the width. -/
theorem of_growth [SFinite μ] {G : ℝ} (hG : 0 < G)
    (hupper : ∀ y t, 0 < t → μ (ball par y t) ≤ ENNReal.ofReal (G * t^((k:ℝ)+2)))
    (hjk : j ≤ k) (hj : Module.finrank ℝ V = j) (a : Space d) (x : Point d)
    (hR : 0 < R) (hε : 0 < ε) (hε' : ε ≤ 1) :
    μ (ball par x R ∩ {q | spatialDistance a V q < ε*R}) ≤
      ENNReal.ofReal ((2 * (3:ℝ)^j * G * 4^(k+2)) * ε^(k-j) * R^((k:ℝ)+2)) := by
  have hw := omega_pos j
  have hsmall : 0 < ω j * (ε*R)^(j+2) := by positivity
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hsmall).ne'
    ENNReal.ofReal_ne_top).mp
  refine (mass_comparison hupper hj a x (mul_pos hε hR)
    (mul_le_of_le_one_left hR.le hε')).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hsmall.le]
  apply congrArg ENNReal.ofReal
  have he : ε^(k+2) = ε^(j+2) * ε^(k-j) := by
    rw [← pow_add, show j+2+(k-j) = k+2 by omega]
  rw [show (k:ℝ)+2 = ((k+2:ℕ):ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast,
    mul_pow (4:ℝ), mul_pow ε R (k+2), he, mul_pow ε R (j+2)]
  ring

end ThinTube

/-- Section 5 tube estimate. A single constant works for every measure,
ball and affine j-plane, including the case of a vertical time axis. -/
theorem thin_tube (hjk : j < k) (_hkd : k ≤ d) (hC : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ μ : Measure (Point d), ADR par ((k:ℝ)+2) C μ →
      ∀ x ∈ μ.support, ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∀ (a : Space d) (V : Submodule ℝ (Space d)), Module.finrank ℝ V = j →
        μ (ball par x R ∩ {q | spatialDistance a V q < ε*R}) ≤
          ENNReal.ofReal (A * ε * R^((k:ℝ)+2)) := by
  obtain ⟨G,hG,hupper⟩ := par_homogeneous.growth_all (d := d) gauge_par_comm par_triangle
    (by positivity : 0 ≤ (k:ℝ)+2) hC
  refine ⟨2 * (3:ℝ)^j * G * 4^(k+2), by positivity, ?_⟩
  intro μ hμ x _ R hR ε hε hε' a V hj
  have := hμ.regular
  refine (ThinTube.of_growth hG (hupper μ hμ) hjk.le hj a x hR hε hε').trans ?_
  have he : ε^(k-j) ≤ ε := by
    simpa only [pow_one] using pow_le_pow_of_le_one hε.le hε' (show 1 ≤ k-j by omega)
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left he (by positivity)) (by positivity))
end Parabolic
