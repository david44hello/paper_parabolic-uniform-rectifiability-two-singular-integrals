-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.ProductCoordinates

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {m d : ℕ} {δ : Diff d} {r : ℝ} {γ : Measure ℝ}

/-- The spatial Jacobian and the normalization are both absorbed in the time factor. -/
def productTimeScale (m : ℕ) (s r : ℝ) (γ : Measure ℝ) : Measure ℝ :=
  ENNReal.ofReal (r ^ ((m : ℝ) - s)) • γ.map (fun t => (r⁻¹) ^ 2 * t)

theorem productTimeScale_regular (m : ℕ) (s : ℝ) (hr : 0 < r) [γ.Regular] :
    (productTimeScale m s r γ).Regular := by
  have : (γ.map (fun t => (r⁻¹) ^ 2 * t)).Regular :=
    Measure.Regular.map (Homeomorph.mulLeft₀ ((r⁻¹) ^ 2) (by positivity))
  exact Measure.Regular.smul ENNReal.ofReal_ne_top

theorem productTimeScale_ne_zero (m : ℕ) (s : ℝ) (hr : 0 < r) (hγ : γ ≠ 0) :
    productTimeScale m s r γ ≠ 0 := by
  have ht : Measurable (fun t : ℝ => (r⁻¹) ^ 2 * t) := by fun_prop
  rw [productTimeScale, Ne, Measure.ennreal_smul_eq_zero, Measure.map_eq_zero_iff ht.aemeasurable]
  exact not_or.mpr ⟨(ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr _)).ne', hγ⟩

theorem product_spatial_scale (m : ℕ) (hr : 0 < r) :
    (volume : Measure (Space m)).map (fun x => r⁻¹ • x) =
      ENNReal.ofReal (r ^ m) • (volume : Measure (Space m)) := by
  rw [Measure.map_addHaar_smul _ (inv_ne_zero hr.ne'), finrank_euclideanSpace_fin,
    inv_pow, inv_inv, abs_of_pos (pow_pos hr m)]

/-- Dilation of the coordinate product keeps the spatial measure equal to volume. -/
theorem product_volume_scale (m : ℕ) (s : ℝ) (hr : 0 < r) (γ : Measure ℝ) [SFinite γ] :
    ENNReal.ofReal (r ^ (-s)) • ((volume : Measure (Space m)).prod γ).map (scale r⁻¹) =
      (volume : Measure (Space m)).prod (productTimeScale m s r γ) := by
  have hx : Measurable (fun x : Space m => r⁻¹ • x) := by fun_prop
  have ht : Measurable (fun t : ℝ => (r⁻¹) ^ 2 * t) := by fun_prop
  have hprod := Measure.map_prod_map volume γ hx ht
  change _ = ((volume : Measure (Space m)).prod γ).map (scale r⁻¹) at hprod
  rw [← hprod, product_spatial_scale m hr, Measure.prod_smul_left, smul_smul,
    productTimeScale, Measure.prod_smul_right, sub_eq_add_neg, add_comm (m : ℝ),
    Real.rpow_add hr, Real.rpow_natCast, ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]

/-- The translate in the new chart is the image of the old translate.
The argument uses only the difference laws, even for the group chart. -/
theorem chart_rescale (hδ : Homogeneous δ) (hzero : ∀ x, δ x 0 = x)
    (hneg : ∀ x, δ 0 x = -x) (a : ℝ) (p g : Point d) (L : Space m →ₗᵢ[ℝ] Space d)
    (z : Point m) :
    scale a (δ (chart δ g L z) p) = chart δ (scale a (δ g p)) L (scale a z) := by
  have undo (x y : Point d) : δ (δ x y) (-y) = x := by
    rw [← hneg y, hδ.translate, hzero]
  have hc : δ (chart δ g L z) g = (L z.1, z.2) := by
    simpa only [chart, neg_neg] using undo (L z.1, z.2) (-g)
  calc
    _ = δ (δ (scale a (δ (chart δ g L z) p)) (scale a (δ g p))) (-(scale a (δ g p))) :=
      (undo _ _).symm
    _ = _ := by
      rw [hδ.dilate, hδ.translate, hc]
      simp only [chart, scale, L.map_smul]

private theorem product_scale_measurable (d : ℕ) (a : ℝ) :
    Measurable (scale (d := d) a) := by
  unfold scale
  fun_prop

private theorem product_rescale_measurable (hδ : Homogeneous δ) (a : ℝ) (p : Point d) :
    Measurable (fun q => scale a (δ q p)) := by
  have hd : Continuous (fun q => δ q p) :=
    hδ.continuous.comp (continuous_id.prodMk continuous_const)
  exact (product_scale_measurable d a).comp hd.measurable

/-- The rescaled global product keeps the same spatial isometry. -/
theorem productModel_rescale (hδ : Homogeneous δ) (hzero : ∀ x, δ x 0 = x)
    (hneg : ∀ x, δ 0 x = -x) (s : ℝ) (hr : 0 < r) (p g : Point d)
    (L : Space m →ₗᵢ[ℝ] Space d) (γ : Measure ℝ) [SFinite γ] :
    ENNReal.ofReal (r ^ (-s)) • (productModel δ g L γ).map (fun q => scale r⁻¹ (δ q p)) =
      productModel δ (scale r⁻¹ (δ g p)) L (productTimeScale m s r γ) := by
  let T := fun q => scale r⁻¹ (δ q p)
  have hT : Measurable T := product_rescale_measurable hδ r⁻¹ p
  have hc : T ∘ chart δ g L = chart δ (T g) L ∘ scale r⁻¹ :=
    funext (chart_rescale hδ hzero hneg r⁻¹ p g L)
  have hc' := (chart_continuous hδ (T g) L).measurable
  change ENNReal.ofReal (r ^ (-s)) • ((volume.prod γ).map (chart δ g L)).map T =
    (volume.prod (productTimeScale m s r γ)).map (chart δ (T g) L)
  rw [Measure.map_map hT (chart_continuous hδ g L).measurable, hc,
    ← Measure.map_map hc' (product_scale_measurable m r⁻¹),
    ← Measure.map_smul _ hc'.aemeasurable, product_volume_scale m s hr]

private theorem product_ball_preimage (hδ : Homogeneous δ) (hr : 0 < r) (p : Point d) (R : ℝ) :
    (fun q => scale r⁻¹ (δ q p)) ⁻¹' ball δ 0 R = ball δ p (R * r) := by
  have hp : scale r⁻¹ (δ p p) = 0 := by simp [hδ.diag, scale]
  ext q
  change gauge (δ 0 (scale r⁻¹ (δ q p))) < R ↔ gauge (δ p q) < R * r
  rw [← hp, hδ.dilate, hδ.translate, gauge_scale (inv_pos.mpr hr), inv_mul_lt_iff₀ hr,
    mul_comm r R]

/-- Local agreement on the original ball suffices. The spatial isometry, hence
also the isotropy witness, is unchanged. Take R = 3 for the normalized ball. -/
theorem LocalProduct.rescale {ν : Measure (Point d)} {p : Point d} {R : ℝ}
    (h : LocalProduct δ m (ball δ p (R * r)) ν) (hδ : Homogeneous δ)
    (hzero : ∀ x, δ x 0 = x) (hneg : ∀ x, δ 0 x = -x) (hr : 0 < r) (s : ℝ) :
    LocalProduct δ m (ball δ 0 R)
      (ENNReal.ofReal (r ^ (-s)) • ν.map (fun q => scale r⁻¹ (δ q p))) := by
  obtain ⟨g, L, γ, hL, hreg, hne, he⟩ := h
  refine ⟨scale r⁻¹ (δ g p), L, productTimeScale m s r γ, hL,
    productTimeScale_regular m s hr, productTimeScale_ne_zero m s hr hne, ?_⟩
  have hB : MeasurableSet (ball δ 0 R) :=
    measurableSet_gauge_mem hδ.continuous.measurable measurableSet_Iio _
  have hT := product_rescale_measurable hδ r⁻¹ p
  rw [← productModel_rescale hδ hzero hneg s hr p g L γ, Measure.restrict_smul,
    Measure.restrict_smul, Measure.restrict_map hT hB, Measure.restrict_map hT hB,
    product_ball_preimage hδ hr p R, he]

theorem LocalProduct.rescale_par {ν : Measure (Point d)} {p : Point d}
    (h : LocalProduct par m (ball par p (3 * r)) ν) (hr : 0 < r) (s : ℝ) :
    LocalProduct par m (ball par 0 3)
      (ENNReal.ofReal (r ^ (-s)) • ν.map (fun q => scale r⁻¹ (par q p))) :=
  h.rescale par_homogeneous (fun x => sub_zero x) (fun x => zero_sub x) hr s

theorem LocalProduct.rescale_groupDiff {n : ℕ} {ν : Measure (Point (n+n))} {p : Point (n+n)}
    (h : LocalProduct (groupDiff n) m (ball (groupDiff n) p (3 * r)) ν)
    (hr : 0 < r) (s : ℝ) :
    LocalProduct (groupDiff n) m (ball (groupDiff n) 0 3)
      (ENNReal.ofReal (r ^ (-s)) • ν.map (fun q => scale r⁻¹ (groupDiff n q p))) := by
  refine h.rescale (group_homogeneous n) ?_ ?_ hr s
  · intro x
    have hz : rotate (0 : Space (n+n)) = 0 := by
      simpa using rotate_smul (n := n) 0 0
    apply Prod.ext <;> simp [groupDiff, hz]
  · intro x
    apply Prod.ext <;> simp [groupDiff]

end Parabolic
