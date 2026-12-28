-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.ScalarTest
public import Parabolic.Maximal

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d : ℕ} {s C R r : ℝ} {μ : Measure (Point d)} {p : Point d}

private theorem slab_pair_mem_ball {u v : Point d} {z : Space d}
    (hr : 0 < r) (hu : dist z u.1 < r) (hv : dist z v.1 < r)
    (ht : |u.2 - v.2| < r ^ 2) : v ∈ ball par u (4*r) := by
  have hx : ‖u.1 - v.1‖ < 2*r := by
    rw [← dist_eq_norm]
    exact (dist_triangle u.1 z v.1).trans_lt (by rw [dist_comm u.1 z]; linarith)
  have hx4 := pow_lt_pow_left₀ hx (norm_nonneg _) (by decide : 4 ≠ 0)
  have ht2 := pow_lt_pow_left₀ ht (abs_nonneg _) (by decide : 2 ≠ 0)
  rw [sq_abs] at ht2
  change gauge (par u v) < 4*r
  apply (pow_lt_pow_iff_left₀ (show 0 ≤ gauge (par u v) from Real.sqrt_nonneg _)
    (show 0 ≤ 4*r by positivity) (by decide : 4 ≠ 0)).mp
  rw [gauge_fourth]
  change ‖u.1 - v.1‖^4 + 16 * (u.2 - v.2)^2 < (4*r)^4
  linarith [pow_pos hr 4]

/-- A spatial disk cuts out at most one small support ball if the vertical
oscillation is small. Centering at a point of the slice keeps the ADR constant. -/
private theorem slab_slice_bound (hμ : ADR par s C μ)
    (hd : Below par μ R) (hr : 0 < r) (hrR : 4*r ≤ R)
    (hthin : ∀ u ∈ μ.support ∩ ball par p R, ∀ v ∈ μ.support ∩ ball par p R,
      |u.2 - v.2| < r^2) (z : Space d) :
    μ ({q | dist z q.1 < r} ∩ ball par p R) ≤ ENNReal.ofReal (C * (4*r)^s) := by
  let S : Set (Point d) := {q | dist z q.1 < r} ∩ ball par p R
  rcases (μ.support ∩ S).eq_empty_or_nonempty with he | ⟨u,hu,huS⟩
  · have hnull : μ S ≤ μ (∅ : Set (Point d)) := by
      apply measure_mono_ae
      filter_upwards [Measure.support_mem_ae (μ := μ)] with q hq
      intro hqS
      exact he ▸ (show q ∈ μ.support ∩ S from ⟨hq,hqS⟩)
    exact hnull.trans (by simp)
  refine le_trans ?_ (hμ.bounds u hu (4*r) (by positivity) (hd.mono hrR)).2
  apply measure_mono_ae
  filter_upwards [Measure.support_mem_ae (μ := μ)] with v hv
  intro hvS
  exact slab_pair_mem_ball hr huS.1 hvS.1 (hthin u ⟨hu,huS.2⟩ v ⟨hv,hvS.2⟩)

/-- Count pairs of a point of the support ball and a spatial center at distance
less than r from its projection, first by points and then by centers. -/
theorem spatial_slab_volume_bound (hμ : ADR par s C μ)
    (hd : Below par μ R) (hr : 0 < r) (hrR : 4*r ≤ R)
    (hthin : ∀ u ∈ μ.support ∩ ball par p R, ∀ v ∈ μ.support ∩ ball par p R,
      |u.2 - v.2| < r^2) :
    volume (Metric.ball (0 : Space d) r) * μ (ball par p R) ≤
      ENNReal.ofReal (C * (4*r)^s) * volume (Metric.ball p.1 (2*R)) := by
  have : SigmaFinite μ := hμ.sigmaFinite
  let ρ := μ.restrict (ball par p R)
  let V := Metric.ball p.1 (2*R)
  let ν := (volume : Measure (Space d)).restrict V
  let F := fun (q : Point d) (z : Space d) => if dist z q.1 < r then (1 : ℝ≥0∞) else 0
  have hm : Measurable (Function.uncurry F) :=
    Measurable.ite (measurableSet_lt (measurable_snd.dist measurable_fst.fst)
      measurable_const) measurable_const measurable_const
  have hl (q : Point d) (hq : q ∈ ball par p R) :
      volume (Metric.ball (0 : Space d) r) = ∫⁻ z, F q z ∂ν := by
    have hsub : Metric.ball q.1 r ⊆ V := by
      intro z hz
      rw [Metric.mem_ball] at hz
      have hqp : dist q.1 p.1 < R := by
        rw [dist_comm, dist_eq_norm]
        exact (spatial_le_gauge (par p q)).trans_lt hq
      exact (dist_triangle z q.1 p.1).trans_lt (by linarith : dist z q.1 + dist q.1 p.1 < 2*R)
    change _ = ∫⁻ z, (Metric.ball q.1 r).indicator (fun _ => (1 : ℝ≥0∞)) z ∂ν
    rw [lintegral_indicator measurableSet_ball, setLIntegral_const, one_mul]
    unfold ν
    rw [Measure.restrict_apply measurableSet_ball, inter_eq_left.mpr hsub,
      (volume : Measure (Space d)).addHaar_ball_of_pos (0 : Space d) hr,
      (volume : Measure (Space d)).addHaar_ball_of_pos q.1 hr]
  have hu (z : Space d) : (∫⁻ q, F q z ∂ρ) ≤ ENNReal.ofReal (C * (4*r)^s) := by
    let S : Set (Point d) := {q | dist z q.1 < r}
    have hS : MeasurableSet S := measurableSet_lt (measurable_const.dist measurable_fst)
      measurable_const
    change (∫⁻ q, S.indicator (fun _ => (1 : ℝ≥0∞)) q ∂ρ) ≤ _
    rw [lintegral_indicator hS, setLIntegral_const, one_mul]
    unfold ρ
    rw [Measure.restrict_apply hS]
    exact slab_slice_bound hμ hd hr hrR hthin z
  calc
    _ = ∫⁻ _q, volume (Metric.ball (0 : Space d) r) ∂ρ := by
      rw [lintegral_const, Measure.restrict_apply_univ]
    _ = ∫⁻ q, ∫⁻ z, F q z ∂ν ∂ρ :=
      lintegral_congr_ae ((ae_restrict_mem (measurable_ball p R)).mono hl)
    _ = ∫⁻ z, ∫⁻ q, F q z ∂ρ ∂ν := lintegral_lintegral_swap hm.aemeasurable
    _ ≤ ∫⁻ _z, ENNReal.ofReal (C * (4*r)^s) ∂ν := lintegral_mono hu
    _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ]

/-- Thinness at a support ball forces a dimension-dependent inequality. -/
theorem spatial_slab_bound (hμ : ADR par s C μ) (hp : p ∈ μ.support)
    (hR : 0 < R) (hd : Below par μ R) (hr : 0 < r) (hrR : 4*r ≤ R)
    (hthin : ∀ u ∈ μ.support ∩ ball par p R, ∀ v ∈ μ.support ∩ ball par p R,
      |u.2 - v.2| < r^2) :
    r^d * (R^s / C) ≤ C * (4*r)^s * (2*R)^d := by
  have hC := hμ.positive
  have hm := (mul_le_mul_right (hμ.bounds p hp R hR hd).1 _).trans
    (spatial_slab_volume_bound hμ hd hr hrR hthin)
  rw [(volume : Measure (Space d)).addHaar_ball_of_pos (0 : Space d) hr,
    (volume : Measure (Space d)).addHaar_ball_of_pos p.1 (mul_pos zero_lt_two hR),
    finrank_euclideanSpace_fin, mul_right_comm, ← mul_assoc] at hm
  have hV := Metric.measure_ball_pos (volume : Measure (Space d)) (0 : Space d) zero_lt_one
  have h := (ENNReal.mul_le_mul_iff_left hV.ne' measure_ball_ne_top).mp hm
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ r^d),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ C * (4*r)^s)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

private theorem exists_spatial_ratio (hs : (d : ℝ) < s) (C : ℝ) :
    ∃ θ : ℝ, 0 < θ ∧ 4*θ ≤ 1 ∧ C^2 * 4^s * 2^d * θ^(s - d) < 1 := by
  have hd : 0 < s - d := sub_pos.mpr hs
  have ht : Tendsto (fun θ : ℝ => C^2 * 4^s * 2^d * θ^(s - d)) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun θ : ℝ => C^2 * 4^s * 2^d * θ^(s - d)) (𝓝 0)
        (𝓝 (C^2 * 4^s * 2^d * (0:ℝ)^(s - d))) :=
      (tendsto_id.rpow_const (Or.inr hd.le)).const_mul _
    simpa [Real.zero_rpow hd.ne'] using tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi (0:ℝ)) h
  have hθ : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ ∈ Ioo 0 (1/4) := Ioo_mem_nhdsGT (by norm_num)
  obtain ⟨θ,hθ',hsmall⟩ := (hθ.and (ht.eventually (Iio_mem_nhds zero_lt_one))).exists
  exact ⟨θ,hθ'.1,by linarith [hθ'.2],hsmall⟩

private theorem spatial_ratio_contradiction {θ : ℝ}
    (hC : 0 < C) (hR : 0 < R) (hθ : 0 < θ)
    (hsmall : C^2 * 4^s * 2^d * θ^(s - d) < 1)
    (h : (θ*R)^d * (R^s / C) ≤ C * (4*(θ*R))^s * (2*R)^d) : False := by
  have he : θ^s = θ^(s - d) * θ^d := by
    rw [← Real.rpow_natCast θ d, ← Real.rpow_add hθ, sub_add_cancel]
  have hfactor : C * (4*(θ*R))^s * (2*R)^d =
      ((θ*R)^d * (R^s / C)) * (C^2 * 4^s * 2^d * θ^(s - d)) := by
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (mul_nonneg hθ.le hR.le),
      Real.mul_rpow hθ.le hR.le, he, mul_pow θ R, mul_pow (2:ℝ) R]
    field_simp
  rw [hfactor] at h
  exact (mul_lt_of_lt_one_right (by positivity : 0 < (θ*R)^d * (R^s / C)) hsmall).not_ge h

/-- In dimensions above the spatial dimension, ADR alone forces time spread.
The constant depends only on d, s and C. -/
theorem spread_of_spatial_dimension (hs : (d : ℝ) < s) (C : ℝ) :
    ∃ b : ℝ, 0 < b ∧ ∀ μ : Measure (Point d), ADR par s C μ → Spread μ b := by
  obtain ⟨θ,hθ,hθ4,hsmall⟩ := exists_spatial_ratio hs C
  refine ⟨θ^2,by positivity,?_⟩
  intro μ hμ p hp R hR hd
  by_contra! hthin
  have ht : 4 * (θ*R) ≤ R := by
    rw [← mul_assoc]
    exact mul_le_of_le_one_left hR.le hθ4
  apply spatial_ratio_contradiction hμ.positive hR hθ hsmall
  apply spatial_slab_bound hμ hp hR hd (mul_pos hθ hR) ht
  rwa [mul_pow]

end Parabolic
