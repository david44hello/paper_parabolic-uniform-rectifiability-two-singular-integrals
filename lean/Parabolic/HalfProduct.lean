-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.ProductCoordinates
public import Parabolic.AveragePositive
public import Parabolic.Symmetrize

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d j k : ℕ} {γ : Measure ℝ} {C : ℝ}

private theorem half_chart (L : Space j →ₗᵢ[ℝ] Space d) (z : Point j) :
    chart par 0 L z = (L z.1, z.2) := by
  simp [chart, par]

private theorem half_chart_isometry (L : Space j →ₗᵢ[ℝ] Space d) :
    Isometry (chart par 0 L) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [half_chart, half_chart, Prod.dist_eq, Prod.dist_eq, L.isometry.dist_eq]

private theorem half_regular (L : Space j →ₗᵢ[ℝ] Space d) (hγ : γ.Regular) :
    (productModel par 0 L γ).Regular := by
  have he := (half_chart_isometry L).isClosedEmbedding
  have : IsFiniteMeasureOnCompacts (productModel par 0 L γ) := by
    constructor
    intro K hK
    change ((volume.prod γ).map (chart par 0 L)) K < ∞
    rw [he.measurableEmbedding.map_apply]
    exact (he.isCompact_preimage hK).measure_lt_top
  infer_instance

/-- At zero translation the chart has closed spatial range and preserves
the entire time support. -/
private theorem half_support (L : Space j →ₗᵢ[ℝ] Space d) (hγ : γ.Regular) :
    (productModel par 0 L γ).support =
      {p | p.1 ∈ LinearMap.range L.toLinearMap ∧ p.2 ∈ γ.support} := by
  let V := LinearMap.range L.toLinearMap
  let S : Set (Point d) := {p | p.1 ∈ V ∧ p.2 ∈ γ.support}
  have hS : IsClosed S :=
    (V.isClosed_of_finiteDimensional.preimage continuous_fst).inter
      (Measure.isClosed_support.preimage continuous_snd)
  apply Set.Subset.antisymm
  · apply Measure.support_subset_of_isClosed hS
    change S ∈ ae ((volume.prod γ).map (chart par 0 L))
    rw [mem_ae_iff, (half_chart_isometry L).isClosedEmbedding.measurableEmbedding.map_apply]
    have hsub : chart par 0 L ⁻¹' Sᶜ ⊆ (univ : Set (Space j)) ×ˢ γ.supportᶜ := by
      intro z hz
      refine ⟨mem_univ _, fun ht => hz ?_⟩
      rw [half_chart]
      exact ⟨⟨z.1, rfl⟩, ht⟩
    apply measure_mono_null hsub
    rw [Measure.prod_prod, Measure.measure_compl_support, mul_zero]
  · rintro ⟨x, t⟩ ⟨⟨v, hv⟩, ht⟩
    change L v = x at hv
    subst x
    exact mem_support_productModel_zero L v ht

private theorem half_below (L : Space (k+1) →ₗᵢ[ℝ] Space d)
    (hγ : γ.Regular) (hne : γ ≠ 0) (R : ℝ) :
    Below par (productModel par 0 L γ) R := by
  obtain ⟨t, ht⟩ := Measure.nonempty_support hne
  let v : Space (k+1) := EuclideanSpace.single 0 (|R| + 1)
  refine ⟨(L v, t), mem_support_productModel_zero L v ht, (L 0, t),
    mem_support_productModel_zero L 0 ht, ?_⟩
  change R < gauge (L v - L 0, t - t)
  rw [map_zero, sub_zero, sub_self, gauge_time_zero, L.norm_map]
  simp only [v, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < |R| + 1)]
  exact (le_abs_self R).trans_lt (lt_add_one _)

private theorem half_axis (u : ℝ) : gauge ((0 : Space j), u) = 2 * Real.sqrt |u| := by
  apply (pow_left_inj₀ (gauge_nonneg _) (by positivity) (by decide : 4 ≠ 0)).mp
  rw [gauge_fourth, mul_pow, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul (Real.sqrt |u|),
    Real.sq_sqrt (abs_nonneg _), sq_abs]
  norm_num

private def half_box (x : Space j) (t r : ℝ) : Set (Point j) :=
  Metric.ball x r ×ˢ {u | 2 * Real.sqrt |t - u| < r}

private theorem half_box_bounds (x : Space j) (t r : ℝ) :
    half_box x t (r / 2) ⊆ ball par (x, t) r ∧
      ball par (x, t) r ⊆ half_box x t r := by
  constructor
  · rintro ⟨y, u⟩ ⟨hy, hu⟩
    have hx : gauge (par (x, t) (y, t)) < r / 2 := by
      change gauge (x - y, t - t) < r / 2
      rw [sub_self, gauge_time_zero, ← dist_eq_norm]
      exact Metric.mem_ball'.mp hy
    have ht : gauge (par (y, t) (y, u)) < r / 2 := by
      change gauge (y - y, t - u) < r / 2
      rw [sub_self, half_axis]
      exact hu
    exact (par_triangle (x, t) (y, t) (y, u)).trans_lt
      ((add_lt_add hx ht).trans_eq (add_halves r))
  · rintro ⟨y, u⟩ h
    have hxy : gauge (x - y, t - u) < r := h
    constructor
    · rw [Metric.mem_ball', dist_eq_norm]
      exact (spatial_le_gauge (x - y, t - u)).trans_lt hxy
    · change 2 * Real.sqrt |t - u| < r
      rw [← half_axis (j := j)]
      refine lt_of_le_of_lt ?_ hxy
      simp only [gauge, norm_zero, zero_pow (by norm_num : 4 ≠ 0), zero_add]
      exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (le_add_of_nonneg_left (by positivity)))

private def half_unit (j : ℕ) : ℝ :=
  ((volume : Measure (Space j)) (Metric.ball 0 1)).toReal

private theorem half_unit_pos (j : ℕ) : 0 < half_unit j :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume _ zero_lt_one).ne' measure_ball_ne_top

private theorem half_disk_mass (x : Space j) {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball x r) = ENNReal.ofReal (half_unit j * r ^ j) := by
  rw [(volume : Measure (Space j)).addHaar_ball_of_pos x hr, finrank_euclideanSpace_fin,
    mul_comm (half_unit j), ENNReal.ofReal_mul (by positivity), half_unit,
    ENNReal.ofReal_toReal measure_ball_ne_top]

private theorem half_box_mass [IsLocallyFiniteMeasure γ] (x : Space j) {t r : ℝ}
    (hr : 0 < r)
    (ht : ENNReal.ofReal (r / C) ≤ γ {u | 2 * Real.sqrt |t - u| < r} ∧
      γ {u | 2 * Real.sqrt |t - u| < r} ≤ ENNReal.ofReal (C * r)) :
    ENNReal.ofReal (half_unit j * r ^ (j + 1) / C) ≤ (volume.prod γ) (half_box x t r) ∧
      (volume.prod γ) (half_box x t r) ≤ ENNReal.ofReal (half_unit j * C * r ^ (j + 1)) := by
  have hw := half_unit_pos j
  rw [half_box, Measure.prod_prod, half_disk_mass x hr]
  constructor
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ht.1 zero_le)
    rw [← ENNReal.ofReal_mul (by positivity), pow_succ]
    congr 1
    ring
  · refine (mul_le_mul_of_nonneg_left ht.2 zero_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), pow_succ]
    congr 1
    ring

/-- The spatial (k+1)-plane contributes k+1 powers of the parabolic
radius and the time factor contributes one. The support is unbounded
along every spatial direction of the plane. -/
theorem half_product (_hk : k < d) (L : Space (k+1) →ₗᵢ[ℝ] Space d)
    (γ : Measure ℝ) (hγ : γ.Regular) (hne : γ ≠ 0) (hC : 0 < C)
    (htime : ∀ t ∈ γ.support, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (r / C) ≤ γ {u | 2 * Real.sqrt |t - u| < r} ∧
      γ {u | 2 * Real.sqrt |t - u| < r} ≤ ENNReal.ofReal (C * r)) :
    let μ := productModel par 0 L γ
    μ.support = {p | p.1 ∈ LinearMap.range L.toLinearMap ∧ p.2 ∈ γ.support} ∧
      (∀ R : ℝ, Below par μ R) ∧ ∃ A : ℝ, 0 < A ∧ ADR par ((k : ℝ) + 2) A μ := by
  intro μ
  have hs := half_support L hγ
  have hd := half_below L hγ hne
  have hw := half_unit_pos (k + 1)
  let A := max ((2 : ℝ) ^ (k + 1 + 1) * C / half_unit (k + 1)) (half_unit (k + 1) * C)
  have hA : 0 < A := by unfold A; positivity
  refine ⟨hs, hd, A, hA, half_regular L hγ, hd 0, hA, ?_⟩
  rintro ⟨x, t⟩ hp r hr _
  change (x, t) ∈ (productModel par 0 L γ).support at hp
  rw [hs] at hp
  obtain ⟨⟨v, hv⟩, ht⟩ := hp
  change L v = x at hv
  subst x
  have he : chart par 0 L (v, t) = (L v, t) := half_chart L _
  have hpow : r ^ ((k : ℝ) + 2) = r ^ (k + 1 + 1) := by
    rw [← Real.rpow_natCast, Nat.cast_add, Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  unfold μ
  rw [← he, par_product_ball, hpow]
  obtain ⟨hin, hout⟩ := half_box_bounds v t r
  have hlo := (half_box_mass v (half_pos hr) (htime t ht _ (half_pos hr))).1
  have hhi := (half_box_mass v hr (htime t ht r hr)).2
  constructor
  · refine le_trans (ENNReal.ofReal_le_ofReal ?_) (hlo.trans (measure_mono hin))
    have hle : (2 : ℝ) ^ (k + 1 + 1) * C / half_unit (k + 1) ≤ A := le_max_left _ _
    refine (div_le_div_of_nonneg_left (by positivity) (by positivity) hle).trans_eq ?_
    rw [div_pow]
    field_simp
  · exact (measure_mono hout).trans (hhi.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))))

end Parabolic
