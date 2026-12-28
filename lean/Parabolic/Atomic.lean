-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Transfer
public import Parabolic.ScalarTest

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic
variable {j d : ℕ} {γ : Measure ℝ} [IsLocallyFiniteMeasure γ]
  {s C R M : ℝ} {δ : Diff d} {μ : Measure (Point d)}

/-- At the endpoint s = j the time factor has an atom at the center. -/
theorem center_atom (hC : 0 < C) (hR : 0 < R)
    (hg : ∀ r : ℝ, 0 < r → r < R →
      ENNReal.ofReal (r^(j:ℝ) / C) ≤ (volume.prod γ) (ball par (0 : Point j) r) ∧
      (volume.prod γ) (ball par (0 : Point j) r) ≤ ENNReal.ofReal (C * r^(j:ℝ))) :
    0 < γ {0} := by
  obtain ⟨A,hA,h⟩ := product_time_growth (j := j) (s := (j:ℝ)) le_rfl hC
  by_contra! hzero
  obtain ⟨V,hV,ho,hlt⟩ := Set.exists_isOpen_lt_of_lt {0} (ENNReal.ofReal (1 / A))
    (lt_of_le_of_lt hzero (ENNReal.ofReal_pos.mpr (by positivity)))
  obtain ⟨r,hr,hrV⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds (hV (mem_singleton (0:ℝ))))
  let u := min r (R^2/32)
  have hu : 0 < u := by unfold u; positivity
  have hu' : u < R^2/16 :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith [sq_pos_of_pos hR])
  have hlow := (h γ 0 0 R hR hg u hu hu').1
  rw [sub_self, zero_div, Real.rpow_zero] at hlow
  refine hlt.not_ge (hlow.trans (measure_mono (subset_trans ?_ hrV)))
  intro t ht
  rw [Metric.mem_ball, Real.dist_eq, sub_zero]
  have htu : |t| < u := abs_lt.mpr (by simpa only [mem_Ioo,zero_sub,zero_add] using ht)
  exact htu.trans_le (min_le_left _ _)

private def disk (j : ℕ) (r : ℝ) : Set (Point j) :=
  Metric.ball (0 : Space j) r ×ˢ {(0:ℝ)}

private theorem disk_measurable (j : ℕ) (r : ℝ) : MeasurableSet (disk j r) :=
  measurableSet_ball.prod (measurableSet_singleton _)

private def sliceMeasure (j : ℕ) (γ : Measure ℝ) : Measure (Point j) :=
  ((volume : Measure (Space j)).prod γ).restrict (univ ×ˢ {(0:ℝ)})

private theorem slice_ball_mass (γ : Measure ℝ) [IsLocallyFiniteMeasure γ] (x : Space j)
    (r : ℝ) (hr : 0 < r) :
    sliceMeasure j γ (ball par (x,0) r) =
      ENNReal.ofReal (r^(j:ℝ)) *
        ((volume : Measure (Space j)) (Metric.ball 0 1) * γ {0}) := by
  have he : ball par (x,0) r ∩ (univ ×ˢ {(0:ℝ)}) =
      Metric.ball x r ×ˢ {(0:ℝ)} := by
    ext ⟨y,t⟩
    by_cases ht : t = 0
    · subst t
      simp [ball,par,Metric.mem_ball,dist_comm y x,dist_eq_norm,Prod.mk_sub_mk]
    · simp [ht]
  rw [sliceMeasure, Measure.restrict_apply (measurable_ball (x,0) r), he, Measure.prod_prod,
    (volume : Measure (Space j)).addHaar_ball_of_pos x hr, finrank_euclideanSpace_fin,
    Real.rpow_natCast, mul_assoc]

private theorem slice_growth (hγ : 0 < γ {0}) (j : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ (x : Space j) (r : ℝ), 0 < r →
      sliceMeasure j γ (ball par (x,0) r) ≠ ∞ ∧
      r ^ (j:ℝ) / D ≤ (sliceMeasure j γ).real (ball par (x,0) r) ∧
      (sliceMeasure j γ).real (ball par (x,0) r) ≤ D * r ^ (j:ℝ) := by
  let m := (volume : Measure (Space j)) (Metric.ball 0 1) * γ {0}
  have hm : m ≠ ∞ := ENNReal.mul_ne_top measure_ball_ne_top measure_singleton_lt_top.ne
  have hp : 0 < m.toReal := ENNReal.toReal_pos
    (mul_ne_zero (Metric.measure_ball_pos _ _ zero_lt_one).ne' hγ.ne') hm
  let D := max m.toReal (m.toReal)⁻¹
  have hd : 0 < D := lt_max_of_lt_left hp
  refine ⟨D,hd,?_⟩
  intro x r hr
  rw [measureReal_def, slice_ball_mass _ _ _ hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)]
  have hle : D⁻¹ ≤ m.toReal := by
    simpa using one_div_le_one_div_of_le (inv_pos.mpr hp)
      (show (m.toReal)⁻¹ ≤ D from le_max_right _ _)
  refine ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top hm,?_,?_⟩
  · rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-- A single time atom already contradicts boundedness at the critical spatial
dimension. The test is supported precisely on that atom and a spatial disk. -/
theorem PlaneMap.no_atom {χ : Point j → Point d} (h : PlaneMap δ χ)
    (hδ : Homogeneous δ) (hj : 0 < (j:ℝ)) (hM : 0 < M)
    (hQ : Annular δ μ (scalar (j:ℝ)) M) (hat : 0 < γ {0})
    (he : μ.restrict (ball δ (χ 0) 1) =
      ((volume.prod γ).map χ).restrict (ball δ (χ 0) 1)) : False := by
  let R : ℝ := 1/2
  have hR : 0 < R := by norm_num [R]
  let A := disk j (R/2)
  let B := disk j R
  let ν := sliceMeasure j γ
  have he' (r : ℝ) (hr : r ≤ 1) :
      μ.restrict (χ '' disk j r) = ((volume.prod γ).map χ).restrict (χ '' disk j r) := by
    have hsub : χ '' disk j r ⊆ ball δ (χ 0) 1 := by
      rintro _ ⟨⟨x,t⟩,hp,rfl⟩
      have ht : t = 0 := hp.2
      subst t
      have hx : ‖x‖ < r := by simpa [Metric.mem_ball] using hp.1
      change gauge (δ (χ 0) (χ (x,0))) < 1
      rw [h.distance]
      simpa [par,gauge_neg] using hx.trans_le hr
    rw [← Measure.restrict_restrict_of_subset (μ := μ) hsub, he,
      Measure.restrict_restrict_of_subset hsub]
  have hd (r : ℝ) (hr : r ≤ 1) :
      μ (χ '' disk j r) = (volume : Measure (Space j)) (Metric.ball 0 r) * γ {0} := by
    rw [← Measure.restrict_apply_univ, he' r hr, Measure.restrict_apply_univ,
      h.embed.map_apply, Set.preimage_image_eq _ h.embed.injective, disk, Measure.prod_prod]
  have hA : 0 < μ (χ '' A) := by
    rw [hd (R/2) (by norm_num [R])]
    exact ENNReal.mul_pos (Metric.measure_ball_pos _ _ (by positivity)).ne' hat.ne'
  have hfin (r : ℝ) (hr : r ≤ 1) : μ (χ '' disk j r) ≠ ∞ := by
    rw [hd r hr]
    exact ENNReal.mul_ne_top measure_ball_ne_top measure_singleton_lt_top.ne
  have hm := h.embed.measurableSet_image' (disk_measurable j R)
  have heB : μ.restrict (χ '' B) = (ν.map χ).restrict (χ '' B) := by
    have hsub : B ⊆ (univ : Set (Space j)) ×ˢ {(0:ℝ)} := fun _ hx => ⟨trivial,hx.2⟩
    rw [he' R (by norm_num [R]), Measure.restrict_map h.embed.measurable hm,
      Measure.restrict_map h.embed.measurable hm, Set.preimage_image_eq _ h.embed.injective]
    unfold ν sliceMeasure
    rw [Measure.restrict_restrict_of_subset hsub]
  obtain ⟨L,_,hL⟩ := hQ.small_value hM (h.embed.measurableSet_image' (disk_measurable j (R/2)))
    hm hA (hfin _ (by norm_num [R])) (hfin _ (by norm_num [R]))
  obtain ⟨D,hD,hgrowth⟩ := slice_growth hat j
  obtain ⟨τ,hτ,hlt,hcost⟩ := exists_shell_ratio hj hD
  obtain ⟨n,hn⟩ := exists_nat_gt (L * (4*D))
  let a := τ^n * (R/2) / 2
  have ha : 0 < a := by unfold a; positivity
  have ha' : a < τ^n * (R/2) := half_lt_self (by positivity)
  have haR : a < R := ha'.trans_le ((mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ hτ.le hlt.le)).trans (half_le_self hR.le))
  obtain ⟨_,⟨⟨⟨x,t⟩,hx,rfl⟩,_⟩,hi,hsmall⟩ := hL a R ha haR
  have ht : t = 0 := hx.2
  subst t
  obtain ⟨hint,hval⟩ := h.pull_test hδ (x,0) ν B (disk_measurable _ _) heB hi
  rw [hval] at hsmall
  have hsub : ∀ᵐ q ∂ν, q ∈ ball par (x,0) (R/2) → q ∈ B := by
    have hmem : ∀ᵐ q ∂ν, q ∈ (univ : Set (Space j)) ×ˢ {(0:ℝ)} :=
      ae_restrict_mem (MeasurableSet.univ.prod (measurableSet_singleton _))
    filter_upwards [hmem] with q hq
    intro hq'
    have htq : q.2 = 0 := hq.2
    have hx' : ‖x‖ < R/2 := by simpa [Metric.mem_ball] using hx.1
    have hy : ‖x-q.1‖ < R/2 := (spatial_le_gauge (par (x,0) q)).trans_lt hq'
    refine ⟨?_,htq⟩
    rw [Metric.mem_ball, dist_zero_right]
    have htri := norm_add_le (q.1 - x) x
    rw [sub_add_cancel, norm_sub_rev q.1 x] at htri
    exact htri.trans_lt ((add_lt_add hy hx').trans_eq (add_halves R))
  have hh : ∀ q ∈ ν.support ∩ B, 16*(j:ℝ)*((0:ℝ)-q.2)^2 ≤ a^4 := by
    intro q hq
    have hq' : q.2 = 0 := hq.2.2
    rw [hq']
    simpa using (show 0 ≤ a^4 by positivity)
  have hlow := scalar_test_lower hD hj hτ hlt hcost hR n ha ha'
    (fun r hr _ => hgrowth x r hr) hsub hh hint
  exact ((lt_div_iff₀ (by positivity : 0 < 4*D)).mpr hn).not_ge (hlow.trans hsmall.le)


/-- Both dimension ranges of the local product obstruction on a normalized
unit ball. The endpoint is tested on its time atom, without assuming isolation. -/
theorem no_normalized_product {L : Space j →ₗᵢ[ℝ] Space d}
    (h : PlaneMap δ (linearChart L)) (hδ : Homogeneous δ)
    (hzero : ∀ p, δ p 0 = p)
    (tri : ∀ x y z, gauge (δ x z) ≤ gauge (δ x y) + gauge (δ y z))
    (hs : 0 < s) (hj : (j:ℝ) ≤ s) (hs' : s < (j:ℝ)+2) (hC : 0 < C) (hM : 0 < M)
    (hQ : Annular δ μ (scalar s) M) (hz : 0 ∈ μ.support)
    (he : μ.restrict (ball δ 0 1) = (productModel δ 0 L γ).restrict (ball δ 0 1))
    (hg : ∀ p ∈ μ.support ∩ ball δ 0 (1/2), ∀ r : ℝ, 0 < r → r < 1/2 →
      ENNReal.ofReal (r ^ s / C) ≤ μ (ball δ p r) ∧
      μ (ball δ p r) ≤ ENNReal.ofReal (C * r ^ s)) : False := by
  rcases hj.eq_or_lt with heq | hlt
  · subst s
    have he' : μ.restrict (ball δ 0 1) =
        ((volume.prod γ).map (linearChart L)).restrict (ball δ 0 1) := by
      simp only [productModel, neg_zero, hzero] at he
      exact he
    have hχ : linearChart L 0 = 0 := by simp [linearChart]
    have hat : 0 < γ {0} := by
      apply center_atom (j := j) hC (by norm_num : (0:ℝ) < 1/2)
      intro r hr hsmall
      have hsub : ball δ 0 r ⊆ ball δ 0 1 :=
        fun _ hq => lt_trans (show _ < r from hq) (by linarith)
      have hball : μ (ball δ 0 r) = (volume.prod γ) (ball par (0 : Point j) r) := by
        have hrst := congrArg (fun m : Measure (Point d) => m.restrict (ball δ 0 r)) he'
        simp only [Measure.restrict_restrict_of_subset hsub] at hrst
        have hpre := h.local_ball 0 r
        rw [hχ] at hpre
        rw [← Measure.restrict_apply_univ, hrst, Measure.restrict_apply_univ,
          h.embed.map_apply, hpre]
      rw [← hball]
      apply hg _ ⟨hz,?_⟩ r hr hsmall
      change gauge (δ 0 0) < 1/2
      rw [hδ.diag]
      simp [gauge]
    apply h.no_atom hδ hs hM hQ hat
    rw [hχ]
    exact he'
  · exact no_unit_product h hδ hzero tri hlt hs' hC hM hQ hz he hg

end Parabolic
