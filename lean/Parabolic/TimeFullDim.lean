-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.ProductCoordinates
public import Parabolic.ScalarTest
public import Parabolic.Symmetrize

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d j : ℕ} {μ ν : Measure (Point d)} {s t A B C D c R : ℝ}

/-- Count pairs at distance less than r in opposite orders. The outer ball
on the right has twice the radius so it contains all relevant neighbors. -/
private theorem compare_ball_masses {o : Point d} {r : ℝ} (hr : r < R)
    {a b : ℝ≥0∞} (hμ : μ (ball par o (2 * R)) ≠ ∞) (hν : ν (ball par o R) ≠ ∞)
    (hl : ∀ᵐ x ∂ν, a ≤ μ (ball par x r)) (hu : ∀ᵐ y ∂μ, ν (ball par y r) ≤ b) :
    a * ν (ball par o R) ≤ b * μ (ball par o (2 * R)) := by
  let P := ball par o R
  let Q := ball par o (2 * R)
  have : IsFiniteMeasure (ν.restrict P) := ⟨by rw [Measure.restrict_apply_univ]; exact hν.lt_top⟩
  have : IsFiniteMeasure (μ.restrict Q) := ⟨by rw [Measure.restrict_apply_univ]; exact hμ.lt_top⟩
  let W := {z : Point d × Point d | gauge (par z.1 z.2) < r}
  have hm : MeasurableSet W :=
    (continuous_gauge.comp (continuous_fst.sub continuous_snd)).measurable measurableSet_Iio
  calc
    _ = ∫⁻ _ in P, a ∂ν := (setLIntegral_const P a).symm
    _ ≤ ((ν.restrict P).prod (μ.restrict Q)) W := by
      rw [Measure.prod_apply hm]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_mem (measurable_ball o R), ae_restrict_of_ae hl] with x hx hxl
      have hsub : ball par x r ⊆ Q := by
        intro y hy
        have h₁ : gauge (par o x) < R := hx
        have h₂ : gauge (par x y) < r := hy
        exact (par_triangle o x y).trans_lt (by linarith only [hr, h₁, h₂])
      change a ≤ (μ.restrict Q) (ball par x r)
      rw [Measure.restrict_apply (measurable_ball x r), inter_eq_left.mpr hsub]
      exact hxl
    _ ≤ ∫⁻ _ in Q, b ∂μ := by
      rw [Measure.prod_apply_symm hm]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_of_ae hu] with y hy
      refine le_trans (Measure.restrict_le_self _) (le_trans (measure_mono ?_) hy)
      intro x hx
      change gauge (par y x) < r
      rw [gauge_par_comm]
      exact hx
    _ = _ := setLIntegral_const Q b

private theorem compare_ball_exponents {o : Point d} (hR : 0 < R) (ha : 0 < A) (hb : 0 < B)
    (hμ : μ (ball par o (2 * R)) ≠ ∞)
    (hν : 0 < ν (ball par o R)) (hν' : ν (ball par o R) ≠ ∞)
    (hl : ∀ r : ℝ, 0 < r → r < R → ∀ᵐ x ∂ν, ENNReal.ofReal (A * r ^ s) ≤ μ (ball par x r))
    (hu : ∀ r : ℝ, 0 < r → r < R → ∀ᵐ y ∂μ, ν (ball par y r) ≤ ENNReal.ofReal (B * r ^ t)) :
    t ≤ s := by
  by_contra! hst
  let P := ν (ball par o R)
  let Q := μ (ball par o (2 * R))
  have hp : 0 < P.toReal := ENNReal.toReal_pos hν.ne' hν'
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < R :=
    eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hR)
  have hlarge := (tendsto_rpow_neg_nhdsGT_zero (sub_neg.mpr hst)).eventually
    (eventually_gt_atTop (B * Q.toReal / (A * P.toReal)))
  obtain ⟨r, hr, hrR, hbig⟩ := (eventually_mem_nhdsWithin.and (hsmall.and hlarge)).exists
  have hr' : 0 < r := hr
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ)
    (compare_ball_masses (show r < R from hrR) hμ hν' (hl r hr' hrR) (hu r hr' hrR))
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)] at h
  change B * Q.toReal / (A * P.toReal) < r ^ (s - t) at hbig
  rw [Real.rpow_sub hr'] at hbig
  have hbad := (div_lt_div_iff₀ (mul_pos ha hp) (Real.rpow_pos_of_pos hr' t)).mp hbig
  change A * r ^ s * P.toReal ≤ B * r ^ t * Q.toReal at h
  linarith only [h, hbad]

/-- On a common nonempty set of full measure for both measures, uniform
two-sided power bounds at all sufficiently small scales determine the exponent. -/
theorem equal_par_growth_exponents {S : Set (Point d)} {o : Point d} (ho : o ∈ S)
    (hm : ∀ᵐ p ∂μ, p ∈ S) (hn : ∀ᵐ p ∂ν, p ∈ S)
    (hR : 0 < R) (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hd : 0 < D)
    (hμ : ∀ p ∈ S, ∀ r : ℝ, 0 < r → r < R →
      ENNReal.ofReal (A * r ^ s) ≤ μ (ball par p r) ∧
        μ (ball par p r) ≤ ENNReal.ofReal (B * r ^ s))
    (hν : ∀ p ∈ S, ∀ r : ℝ, 0 < r → r < R →
      ENNReal.ofReal (C * r ^ t) ≤ ν (ball par p r) ∧
        ν (ball par p r) ≤ ENNReal.ofReal (D * r ^ t)) :
    s = t := by
  let u := R / 3
  have hu : 0 < u := by unfold u; positivity
  have huR : u < R := by unfold u; linarith
  have h2 : 2 * u < R := by unfold u; linarith
  have h₁ := hμ o ho u hu huR
  have h₂ := hν o ho u hu huR
  apply le_antisymm
  · refine compare_ball_exponents (o := o) (μ := ν) (ν := μ) hu hc hb
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hν o ho _ (by positivity) h2).2)
      ((ENNReal.ofReal_pos.mpr (by positivity)).trans_le h₁.1)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h₁.2) ?_ ?_
    · exact fun r hr hru => hm.mono fun x hx => (hν x hx r hr (hru.trans huR)).1
    · exact fun r hr hru => hn.mono fun x hx => (hμ x hx r hr (hru.trans huR)).2
  · refine compare_ball_exponents (o := o) (μ := μ) (ν := ν) hu ha hd
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hμ o ho _ (by positivity) h2).2)
      ((ENNReal.ofReal_pos.mpr (by positivity)).trans_le h₂.1)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h₂.2) ?_ ?_
    · exact fun r hr hru => hn.mono fun x hx => (hμ x hx r hr (hru.trans huR)).1
    · exact fun r hr hru => hm.mono fun x hx => (hν x hx r hr (hru.trans huR)).2

private def spatialUnitMass (j : ℕ) : ℝ :=
  ((volume : Measure (Space j)) (Metric.ball (0 : Space j) 1)).toReal

private theorem spatialUnitMass_pos (j : ℕ) : 0 < spatialUnitMass j :=
  ENNReal.toReal_pos (Metric.measure_ball_pos _ _ zero_lt_one).ne' measure_ball_ne_top

private theorem spatial_ball_mass (x : Space j) {r : ℝ} (hr : 0 < r) :
    (volume : Measure (Space j)) (Metric.ball x r) =
      ENNReal.ofReal (r ^ j * spatialUnitMass j) := by
  rw [(volume : Measure (Space j)).addHaar_ball_of_pos x hr, finrank_euclideanSpace_fin,
    ENNReal.ofReal_mul (pow_nonneg hr.le _), spatialUnitMass,
    ENNReal.ofReal_toReal measure_ball_ne_top]

/-- At translation zero the product model is vertical volume. A projected
time from the closed half-ball pairs with every spatial half-ball point. -/
private theorem product_support_boxes {T : Set ℝ} (L : Space j →ₗᵢ[ℝ] Space d)
    (hsupp : ∀ q, q ∈ ν.support ↔ (∃ u, L u = q.1) ∧ q.2 ∈ T)
    {p : Point d} {x : Space j} (hx : L x = p.1) {r : ℝ} :
    let E := (fun z : Point j => (L z.1, z.2)) ⁻¹' (ball par p r ∩ ν.support)
    (Metric.ball x (r / 2) ×ˢ (Prod.snd '' (ν.support ∩ closedBall par p (r / 2)))) ⊆ E ∧
      E ⊆ Metric.ball x r ×ˢ Icc (p.2 - r ^ 2) (p.2 + r ^ 2) := by
  have hdist (u : Space j) : ‖p.1 - L u‖ = dist x u := by
    rw [← hx, ← dist_eq_norm, L.isometry.dist_eq]
  constructor
  · rintro ⟨u, t⟩ ⟨hu, q, ⟨hq, hqp⟩, rfl⟩
    refine ⟨?_, (hsupp _).mpr ⟨⟨u, rfl⟩, ((hsupp q).mp hq).2⟩⟩
    have ht : gauge (par p (p.1, q.2)) ≤ r / 2 := by
      refine le_trans ?_ (show gauge (par p q) ≤ r / 2 from hqp)
      simp only [gauge, par, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero,
        zero_pow (by decide : 4 ≠ 0), zero_add]
      exact Real.sqrt_le_sqrt (Real.sqrt_le_sqrt (le_add_of_nonneg_left (by positivity)))
    have hsp : gauge (par (p.1, q.2) (L u, q.2)) < r / 2 := by
      change gauge (p.1 - L u, q.2 - q.2) < r / 2
      rw [sub_self, gauge_time_zero, hdist]
      exact Metric.mem_ball'.mp hu
    exact (par_triangle p (p.1, q.2) (L u, q.2)).trans_lt
      ((add_lt_add_of_le_of_lt ht hsp).trans_eq (add_halves r))
  · rintro ⟨u, t⟩ ⟨h, _⟩
    have hlt : gauge (par p (L u, t)) < r := h
    constructor
    · rw [Metric.mem_ball', ← hdist]
      exact (spatial_le_gauge (par p (L u, t))).trans_lt hlt
    · have htime : 4 * |p.2 - t| ≤ r ^ 2 :=
        (four_mul_abs_snd_le_gauge_sq (par p (L u, t))).trans
          (pow_le_pow_left₀ (gauge_nonneg _) hlt.le 2)
      have hbound : |p.2 - t| ≤ r ^ 2 := by linarith [abs_nonneg (p.2 - t)]
      change t ∈ Icc _ _
      constructor <;> linarith [abs_le.mp hbound]

/-- Restricting vertical volume to a product support keeps the full
parabolic power j+2 when time projections have a uniform lower bound. -/
theorem product_support_volume_growth {T : Set ℝ} (L : Space j →ₗᵢ[ℝ] Space d)
    (hsupp : ∀ q, q ∈ ν.support ↔ (∃ u, L u = q.1) ∧ q.2 ∈ T)
    (hD : ∀ R, Below par ν R) (hc : 0 < c) (hproj : Projection ν c) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ p ∈ ν.support, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (A * r ^ ((j : ℝ) + 2)) ≤
        ((productModel par 0 L volume).restrict ν.support) (ball par p r) ∧
      ((productModel par 0 L volume).restrict ν.support) (ball par p r) ≤
        ENNReal.ofReal (B * r ^ ((j : ℝ) + 2)) := by
  have hω := spatialUnitMass_pos j
  refine ⟨(1 / 2) ^ j * spatialUnitMass j * (c / 4), 2 * spatialUnitMass j,
    by positivity, by positivity, ?_⟩
  intro p hp r hr
  obtain ⟨x, hx⟩ := ((hsupp p).mp hp).1
  have hproj' := hproj p hp _ (half_pos hr) (hD _)
  obtain ⟨hl, hu⟩ := product_support_boxes (r := r) L hsupp hx
  have hmap : productModel par 0 L volume =
      ((volume : Measure (Space j)).prod volume).map (fun z : Point j => (L z.1, z.2)) := by
    simp [productModel, par]
  have hm : Measurable (fun z : Point j => (L z.1, z.2)) :=
    ((L.continuous.comp continuous_fst).prodMk continuous_snd).measurable
  rw [Measure.restrict_apply (measurable_ball p r), hmap,
    Measure.map_apply hm ((measurable_ball p r).inter Measure.isClosed_support.measurableSet),
    Real.rpow_add hr, Real.rpow_natCast, Real.rpow_two]
  constructor
  · refine le_trans ?_ (measure_mono hl)
    rw [Measure.prod_prod, spatial_ball_mass x (half_pos hr)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hproj' zero_le)
    rw [← ENNReal.ofReal_mul (by positivity), show r / 2 = 1 / 2 * r by ring,
      mul_pow (1 / 2 : ℝ) r j]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  · refine le_trans (measure_mono hu) ?_
    rw [Measure.prod_prod, spatial_ball_mass x hr, Real.volume_Icc,
      ← ENNReal.ofReal_mul (by positivity)]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))

/-- A product support with full-size time projections forces s = j + 2.
No product decomposition of ν or independent regularity of T is required. -/
theorem dimension_eq_of_product_support (hν : ADR par s C ν) (h0 : 0 ∈ ν.support)
    (hD : ∀ R, Below par ν R) {V : Submodule ℝ (Space d)} {T : Set ℝ}
    (hV : Module.finrank ℝ V = j)
    (hsupp : ν.support = {p | p.1 ∈ V ∧ p.2 ∈ T}) (hc : 0 < c) (hproj : Projection ν c) :
    s = (j : ℝ) + 2 := by
  subst j
  let E := (stdOrthonormalBasis ℝ V).repr.symm
  let L : Space (Module.finrank ℝ V) →ₗᵢ[ℝ] Space d :=
    V.subtypeₗᵢ.comp E.toLinearIsometry
  have hrange (x : Space d) : (∃ u, L u = x) ↔ x ∈ V := by
    constructor
    · rintro ⟨u, rfl⟩
      exact (E u).property
    · intro hx
      obtain ⟨u, hu⟩ := E.surjective ⟨x, hx⟩
      exact ⟨u, congrArg Subtype.val hu⟩
  have hprod (p : Point d) : p ∈ ν.support ↔ (∃ u, L u = p.1) ∧ p.2 ∈ T := by
    rw [hsupp, hrange]
    rfl
  obtain ⟨A, B, ha, hb, hvol⟩ := product_support_volume_growth L hprod hD hc hproj
  let η := (productModel par 0 L volume).restrict ν.support
  have hη : ∀ᵐ p ∂η, p ∈ ν.support := ae_restrict_mem Measure.isClosed_support.measurableSet
  have hC := hν.positive
  refine equal_par_growth_exponents (μ := ν) (ν := η) h0 Measure.support_mem_ae hη
    zero_lt_one (inv_pos.mpr hC) hC ha hb ?_ (fun p hp r hr _ => hvol p hp r hr)
  intro p hp r hr _
  rw [inv_mul_eq_div]
  exact hν.bounds p hp r hr (hD r)

end Parabolic
