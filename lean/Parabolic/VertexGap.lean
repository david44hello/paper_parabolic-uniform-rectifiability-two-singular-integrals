-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Simplex
public import Parabolic.Maximal
public import Parabolic.TailPacking

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d m k : ℕ} {μ σ : Measure (Point d)} {p q : Point d} {s C c r r₀ ρ : ℝ}

/-- A tent of height and radius ρ, centered at the selected support vertex. -/
def vertexTent (q : Point d) (ρ : ℝ) (x : Point d) : ℝ :=
  max (ρ - gauge (par q x)) 0

theorem continuous_vertexTent (q : Point d) (ρ : ℝ) : Continuous (vertexTent q ρ) :=
  (continuous_const.sub (continuous_gauge.comp
    (continuous_const.sub continuous_id))).max continuous_const

theorem vertexTent_lipschitz (q : Point d) (ρ : ℝ) (x y : Point d) :
    |vertexTent q ρ x - vertexTent q ρ y| ≤ gauge (par x y) := by
  have symm (u v : Point d) : gauge (par v u) = gauge (par u v) := by
    rw [par, par, ← neg_sub u v, gauge_neg]
  have step (u v : Point d) :
      vertexTent q ρ u - vertexTent q ρ v ≤ gauge (par u v) := by
    have h := par_triangle q u v
    have hv : ρ - gauge (par q v) ≤ vertexTent q ρ v := le_max_left _ _
    rw [sub_le_iff_le_add]
    refine max_le ?_ (add_nonneg (Real.sqrt_nonneg _) (le_max_right _ _))
    linarith only [h, hv]
  exact abs_sub_le_iff.mpr ⟨step x y, (step y x).trans_eq (symm x y)⟩

theorem vertexTent_tsupport_subset (hr : 0 < r) (hqp : q ∈ ball par p (r / 2))
    (hρ : ρ ≤ r / 2) : tsupport (vertexTent q ρ) ⊆ ball par p (3 * r) := by
  have hs : tsupport (vertexTent q ρ) ⊆ {x | gauge (par q x) ≤ ρ} := by
    refine closure_minimal ?_ (isClosed_le
      (continuous_gauge.comp (continuous_const.sub continuous_id)) continuous_const)
    intro x hx
    exact le_of_not_gt fun h => hx (max_eq_right (sub_nonpos.mpr h.le))
  intro x hx
  have hqx : gauge (par q x) ≤ ρ := hs hx
  have hpq : gauge (par p q) < r / 2 := hqp
  exact (par_triangle p q x).trans_lt (by linarith)

/-- Every model point has spatial coordinate in the translated range of L. -/
theorem integral_vertexTent_productModel (g : Point d) (L : Space m →ₗᵢ[ℝ] Space d)
    (ν : Measure ℝ) (hfar : ρ ≤ spatialDistance g.1 (LinearMap.range L.toLinearMap) q) :
    (∫ x, vertexTent q ρ x ∂(productModel par g L ν)) = 0 := by
  have hm : Continuous (fun z : Point m => par (L z.1, z.2) (-g)) :=
    ((L.continuous.comp continuous_fst).prodMk continuous_snd).sub continuous_const
  rw [productModel, integral_map hm.aemeasurable (continuous_vertexTent q ρ).aestronglyMeasurable]
  apply integral_eq_zero_of_ae
  filter_upwards with z
  let x := par (L z.1, z.2) (-g)
  have hx : spatialDistance g.1 (LinearMap.range L.toLinearMap) x = 0 := by
    apply Metric.infDist_zero_of_mem
    exact ⟨z.1, by simp [x, par]⟩
  have h := hfar.trans (spatialDistance_le_add_gauge g.1 (LinearMap.range L.toLinearMap) q x)
  rw [hx, zero_add] at h
  exact max_eq_right (sub_nonpos.mpr h)

/-- The competitor only has to agree with a product on the test region. -/
theorem LocalProduct.vertexTent_plane {B : Set (Point d)} (hσ : LocalProduct par m B σ) :
    ∃ (a : Space d) (V : Submodule ℝ (Space d)), Module.finrank ℝ V = m ∧
      ∀ (q : Point d) (ρ : ℝ), tsupport (vertexTent q ρ) ⊆ B → ρ ≤ spatialDistance a V q →
        (∫ x, vertexTent q ρ x ∂σ) = 0 := by
  obtain ⟨g, L, ν, _, _, _, he⟩ := hσ
  refine ⟨g.1, LinearMap.range L.toLinearMap, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj L.injective]
    simp [Space]
  intro q ρ hs hfar
  have hz : ∀ x ∉ B, vertexTent q ρ x = 0 := by
    intro x hx
    by_contra hne
    exact hx (hs (subset_tsupport _ hne))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, he,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  exact integral_vertexTent_productModel g L ν hfar

theorem integrable_vertexTent (hρ : 0 < ρ) (hfin : μ (ball par q ρ) ≠ ∞) :
    Integrable (vertexTent q ρ) μ := by
  have hi : Integrable ((ball par q ρ).indicator (fun _ => ρ)) μ :=
    (integrable_indicator_iff (measurable_ball q ρ)).mpr (integrableOn_const hfin)
  refine hi.mono' (continuous_vertexTent q ρ).aestronglyMeasurable ?_
  filter_upwards with x
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ vertexTent q ρ x from le_max_right _ _)]
  by_cases hx : x ∈ ball par q ρ
  · rw [indicator_of_mem hx]
    exact max_le (sub_le_self _ (Real.sqrt_nonneg _)) hρ.le
  · rw [indicator_of_notMem hx]
    exact max_le (sub_nonpos.mpr (le_of_not_gt hx)) le_rfl

/-- On the half-radius ball the tent is at least half its height. -/
theorem integral_vertexTent_lower (hμ : ADR par s C μ) (hq : q ∈ μ.support)
    (hρ : 0 < ρ) (hD : Below par μ ρ) :
    (ρ / 2) ^ (s + 1) / C ≤ ∫ x, vertexTent q ρ x ∂μ := by
  have hi := integrable_vertexTent hρ (hμ.real_bounds hq hρ hD).1
  obtain ⟨hfin, hmass, _⟩ := hμ.real_bounds hq (half_pos hρ) (hD.mono (half_le_self hρ.le))
  calc
    _ = (ρ / 2) ^ s / C * (ρ / 2) := by
      rw [Real.rpow_add (half_pos hρ), Real.rpow_one]
      ring
    _ ≤ μ.real (ball par q (ρ / 2)) * (ρ / 2) :=
      mul_le_mul_of_nonneg_right hmass (half_pos hρ).le
    _ = ∫ _ in ball par q (ρ / 2), ρ / 2 ∂μ := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ x in ball par q (ρ / 2), vertexTent q ρ x ∂μ := by
      refine setIntegral_mono_on (integrableOn_const hfin) hi.integrableOn
        (measurable_ball _ _) fun x hx => le_max_of_le_left ?_
      have hx' : gauge (par q x) < ρ / 2 := hx
      linarith only [hx']
    _ ≤ _ := setIntegral_le_integral hi (Filter.Eventually.of_forall fun _ => le_max_right _ _)

/-- Each affine m-plane has a separated vertex in the inner half ball. -/
def HasPlaneVertices (μ : Measure (Point d)) (m : ℕ) (p : Point d) (r c : ℝ) : Prop :=
  ∀ (a : Space d) (V : Submodule ℝ (Space d)), Module.finrank ℝ V = m →
    ∃ q ∈ μ.support, q ∈ ball par p (r / 2) ∧ c * r ≤ spatialDistance a V q

/-- The loss of a factor two from the tent radius comes from the inner ball
on which both the mass and the test height have explicit lower bounds. -/
theorem discrepancy_lower_of_vertices (hμ : ADR par s C μ) (hc : 0 < c)
    (hr : 0 < r) (hD : Below par μ r) (hv : HasPlaneVertices μ m p r c)
    (hσ : LocalProduct par m (ball par p (3 * r)) σ) :
    ENNReal.ofReal ((min (c / 2) (1 / 2) / 2) ^ (s + 1) / C * r ^ (s + 1)) ≤
      discrepancy par μ σ (ball par p (3 * r)) := by
  obtain ⟨a, V, hV, hzero⟩ := hσ.vertexTent_plane
  obtain ⟨q, hq, hqp, hfar⟩ := hv a V hV
  let t := min (c / 2) (1 / 2)
  have ht : 0 < t := by unfold t; positivity
  have htr : t * r ≤ r / 2 := by
    calc t * r ≤ (1 / 2) * r := mul_le_mul_of_nonneg_right (min_le_right _ _) hr.le
         _ = r / 2 := by ring
  have hsep : t * r ≤ spatialDistance a V q :=
    le_trans (mul_le_mul_of_nonneg_right
      ((min_le_left _ _).trans (half_le_self hc.le)) hr.le) hfar
  have hs := vertexTent_tsupport_subset hr hqp htr
  have hl := integral_vertexTent_lower hμ hq (mul_pos ht hr)
    (hD.mono (htr.trans (half_le_self hr.le)))
  refine le_iSup_of_le (vertexTent q (t * r)) (le_iSup_of_le hs
    (le_iSup_of_le (vertexTent_lipschitz q (t * r)) ?_))
  rw [hzero q (t * r) hs hsep, sub_zero]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (hl.trans (le_abs_self _))
  rw [show t * r / 2 = t / 2 * r by ring, Real.mul_rpow (half_pos ht).le hr.le]
  unfold t
  exact le_of_eq (by ring)

/-- The same constant works for every competitor, including when the class
of admissible products is empty. -/
theorem productError_lower_of_vertices (hμ : ADR par s C μ) (hc : 0 < c)
    (hr : 0 < r) (hD : Below par μ r) (hv : HasPlaneVertices μ m p r c) :
    ENNReal.ofReal ((min (c / 2) (1 / 2) / 2) ^ (s + 1) / C) ≤
      productError par μ s C m p r := by
  refine le_iInf fun σ => le_iInf fun _ => le_iInf fun hσ => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (discrepancy_lower_of_vertices hμ hc hr hD hv hσ) zero_le)
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), mul_left_comm,
    ← Real.rpow_add hr, show -s - 1 + (s + 1) = 0 by ring, Real.rpow_zero, mul_one]

/-- A single positive discrepancy threshold for both candidate dimensions
at every support center and every scale below r₀. -/
theorem productError_gap_of_vertices (hμ : ADR par s C μ) (hc : 0 < c)
    (hD : Below par μ r₀)
    (hv : ∀ p ∈ μ.support, ∀ r : ℝ, 0 < r → r < r₀ →
      HasPlaneVertices μ (k + 1) p r c ∧ HasPlaneVertices μ (k + 2) p r c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ μ.support, ∀ r : ℝ, 0 < r → r < r₀ →
      ENNReal.ofReal ε ≤ min (productError par μ s C (k + 1) p r)
        (productError par μ s C (k + 2) p r) := by
  have hC := hμ.positive
  refine ⟨(min (c / 2) (1 / 2) / 2) ^ (s + 1) / C, by positivity, ?_⟩
  intro p hp r hr hr₀
  obtain ⟨h₁, h₂⟩ := hv p hp r hr hr₀
  exact le_min (productError_lower_of_vertices hμ hc hr (hD.mono hr₀.le) h₁)
    (productError_lower_of_vertices hμ hc hr (hD.mono hr₀.le) h₂)

/-- At and above the cutoff only the total mass bound is used. -/
theorem hsdc_of_vertices {G : ℝ} (hμ : ADR par s C μ) (hs : 1 ≤ s) (hc : 0 < c)
    (hr₀ : 0 < r₀) (hD : Below par μ r₀) (hG : 0 < G)
    (hm : μ univ ≤ ENNReal.ofReal (G * r₀ ^ s))
    (hv : ∀ p ∈ μ.support, ∀ r : ℝ, 0 < r → r < r₀ →
      HasPlaneVertices μ (k + 1) p r c ∧ HasPlaneVertices μ (k + 2) p r c) :
    ∃ ε : ℝ, 0 < ε ∧ HSDC par μ s C k ε G := by
  obtain ⟨ε, hε, hgap⟩ := productError_gap_of_vertices hμ hc hD hv
  refine ⟨ε, hε, ?_⟩
  unfold HSDC
  refine large_scale_packing hs hr₀ hG hm ?_ ?_
  · intro p _ r _
    split <;> simp
  · intro p hp r hr hlt
    exact ite_eq_right (not_lt.mpr (hgap p hp r hr hlt))

end Parabolic
