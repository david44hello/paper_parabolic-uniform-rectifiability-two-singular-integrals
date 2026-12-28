-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Growth

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d : ℕ} {δ : Diff d} {p : Point d} {r s C : ℝ} {μ : Measure (Point d)}

/-- Translate the center to zero and dilate the given radius to one. -/
def normalizeMap (δ : Diff d) (p : Point d) (r : ℝ) (q : Point d) : Point d :=
  scale r⁻¹ (δ q p)

def denormalizeMap (δ : Diff d) (p : Point d) (r : ℝ) (q : Point d) : Point d :=
  δ (scale r q) (-p)

def normalizeMeasure (δ : Diff d) (s : ℝ) (μ : Measure (Point d)) (p : Point d) (r : ℝ) :
    Measure (Point d) :=
  ENNReal.ofReal (r ^ (-s)) • μ.map (normalizeMap δ p r)

/-- Invertibility of the translations, separate from the difference invariance law. -/
def InvertibleTranslations (δ : Diff d) : Prop :=
  ∀ q p, δ (δ q p) (-p) = q

theorem Homogeneous.invertibleTranslations (hδ : Homogeneous δ)
    (hzero : ∀ q, δ q 0 = q) (hneg : ∀ p, δ 0 p = -p) : InvertibleTranslations δ := by
  intro q p
  rw [← hneg p, hδ.translate, hzero]

theorem par_invertibleTranslations : InvertibleTranslations (par : Diff d) :=
  par_homogeneous.invertibleTranslations (by simp [par]) (by simp [par])

theorem group_invertibleTranslations (n : ℕ) : InvertibleTranslations (groupDiff n) := by
  apply (group_homogeneous n).invertibleTranslations
  · intro q
    have hrot : rotate (0 : Space (n+n)) = 0 := by
      simpa using rotate_smul 0 (0 : Space (n+n))
    simp [groupDiff, hrot]
  · intro p
    apply Prod.ext <;> simp [groupDiff]

theorem scale_inv_scale (hr : 0 < r) (q : Point d) :
    scale r⁻¹ (scale r q) = q := by
  simp [scale, smul_smul, hr.ne']

theorem scale_scale_inv (hr : 0 < r) (q : Point d) :
    scale r (scale r⁻¹ q) = q := by
  simpa using scale_inv_scale (inv_pos.mpr hr) q

theorem InvertibleTranslations.denormalize_normalize (h : InvertibleTranslations δ)
    (hr : 0 < r) (p q : Point d) :
    denormalizeMap δ p r (normalizeMap δ p r q) = q := by
  rw [denormalizeMap, normalizeMap, scale_scale_inv hr, h]

theorem InvertibleTranslations.normalize_denormalize (h : InvertibleTranslations δ)
    (hr : 0 < r) (p q : Point d) :
    normalizeMap δ p r (denormalizeMap δ p r q) = q := by
  have h' := h (scale r q) (-p)
  rw [neg_neg] at h'
  rw [normalizeMap, denormalizeMap, h', scale_inv_scale hr]

theorem Homogeneous.continuous_normalizeMap (hδ : Homogeneous δ) (p : Point d) (r : ℝ) :
    Continuous (normalizeMap δ p r) := by
  have h : Continuous (fun q => δ q p) :=
    hδ.continuous.comp (continuous_id.prodMk continuous_const)
  have h' : Continuous (scale r⁻¹ : Point d → Point d) := by unfold scale; fun_prop
  exact h'.comp h

theorem Homogeneous.continuous_denormalizeMap (hδ : Homogeneous δ) (p : Point d) (r : ℝ) :
    Continuous (denormalizeMap δ p r) := by
  have h : Continuous (scale r : Point d → Point d) := by unfold scale; fun_prop
  exact hδ.continuous.comp (h.prodMk continuous_const)

def Homogeneous.normalizeHomeomorph (hδ : Homogeneous δ) (h : InvertibleTranslations δ)
    (p : Point d) (hr : 0 < r) : Point d ≃ₜ Point d where
  toFun := normalizeMap δ p r
  invFun := denormalizeMap δ p r
  left_inv := h.denormalize_normalize hr p
  right_inv := h.normalize_denormalize hr p
  continuous_toFun := hδ.continuous_normalizeMap p r
  continuous_invFun := hδ.continuous_denormalizeMap p r

@[simp] theorem Homogeneous.normalizeHomeomorph_apply (hδ : Homogeneous δ)
    (h : InvertibleTranslations δ) (p : Point d) (hr : 0 < r) (q : Point d) :
    hδ.normalizeHomeomorph h p hr q = normalizeMap δ p r q := rfl

@[simp] theorem Homogeneous.normalizeHomeomorph_symm_apply (hδ : Homogeneous δ)
    (h : InvertibleTranslations δ) (p : Point d) (hr : 0 < r) (q : Point d) :
    (hδ.normalizeHomeomorph h p hr).symm q = denormalizeMap δ p r q := rfl

theorem Homogeneous.normalizeMap_center (hδ : Homogeneous δ) (p : Point d) (r : ℝ) :
    normalizeMap δ p r p = 0 := by
  simp [normalizeMap, hδ.diag, scale]

theorem Homogeneous.gauge_normalizeMap (hδ : Homogeneous δ) (hr : 0 < r) (p x y : Point d) :
    gauge (δ (normalizeMap δ p r x) (normalizeMap δ p r y)) = r⁻¹ * gauge (δ x y) := by
  unfold normalizeMap
  rw [hδ.dilate, hδ.translate, gauge_scale (inv_pos.mpr hr)]

theorem Homogeneous.preimage_ball_normalizeMap (hδ : Homogeneous δ) (hr : 0 < r)
    (p x : Point d) (t : ℝ) :
    normalizeMap δ p r ⁻¹' ball δ (normalizeMap δ p r x) t = ball δ x (r * t) := by
  ext y
  change gauge (δ (normalizeMap δ p r x) (normalizeMap δ p r y)) < t ↔ _
  rw [hδ.gauge_normalizeMap hr, inv_mul_lt_iff₀ hr]
  rfl

theorem Homogeneous.preimage_closedBall_normalizeMap (hδ : Homogeneous δ) (hr : 0 < r)
    (p x : Point d) (t : ℝ) :
    normalizeMap δ p r ⁻¹' closedBall δ (normalizeMap δ p r x) t = closedBall δ x (r * t) := by
  ext y
  change gauge (δ (normalizeMap δ p r x) (normalizeMap δ p r y)) ≤ t ↔ _
  rw [hδ.gauge_normalizeMap hr, inv_mul_le_iff₀ hr]
  rfl

theorem Homogeneous.preimage_ball_denormalizeCenter (hδ : Homogeneous δ)
    (h : InvertibleTranslations δ) (hr : 0 < r) (p y : Point d) (t : ℝ) :
    normalizeMap δ p r ⁻¹' ball δ y t = ball δ (denormalizeMap δ p r y) (r * t) := by
  simpa only [h.normalize_denormalize hr] using
    hδ.preimage_ball_normalizeMap hr p (denormalizeMap δ p r y) t

theorem Homogeneous.preimage_ball_denormalizeMap (hδ : Homogeneous δ)
    (h : InvertibleTranslations δ) (hr : 0 < r) (p x : Point d) (t : ℝ) :
    denormalizeMap δ p r ⁻¹' ball δ x t = ball δ (normalizeMap δ p r x) (r⁻¹ * t) := by
  ext y
  change gauge (δ x (denormalizeMap δ p r y)) < t ↔
    gauge (δ (normalizeMap δ p r x) y) < r⁻¹ * t
  have hg := hδ.gauge_normalizeMap hr p x (denormalizeMap δ p r y)
  rw [h.normalize_denormalize hr] at hg
  rw [hg, mul_lt_mul_iff_right₀ (inv_pos.mpr hr)]

theorem Homogeneous.preimage_unit_ball (hδ : Homogeneous δ) (hr : 0 < r) (p : Point d) :
    normalizeMap δ p r ⁻¹' ball δ 0 1 = ball δ p r := by
  simpa only [hδ.normalizeMap_center, mul_one] using hδ.preimage_ball_normalizeMap hr p p 1

theorem Homogeneous.normalizeMap_mem_support (hδ : Homogeneous δ) (hr : 0 < r)
    (s : ℝ) (p : Point d) {x : Point d} (hx : x ∈ μ.support) :
    normalizeMap δ p r x ∈ (normalizeMeasure δ s μ p r).support := by
  rw [Measure.mem_support_iff_forall]
  intro U hU
  have hc := hδ.continuous_normalizeMap p r
  have hu := (Measure.mem_support_iff_forall x).mp hx _ (hc.continuousAt.preimage_mem_nhds hU)
  rw [normalizeMeasure, smul_apply, smul_eq_mul]
  exact pos_iff_ne_zero.mpr (mul_ne_zero
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr _)).ne'
    (hu.trans_le (Measure.le_map_apply hc.measurable.aemeasurable U)).ne')

theorem Homogeneous.zero_mem_support_normalizeMeasure (hδ : Homogeneous δ)
    (hr : 0 < r) (s : ℝ) (hp : p ∈ μ.support) :
    0 ∈ (normalizeMeasure δ s μ p r).support := by
  simpa only [hδ.normalizeMap_center] using hδ.normalizeMap_mem_support hr s p hp

theorem Homogeneous.support_normalizeMeasure_closure (hδ : Homogeneous δ)
    (hr : 0 < r) (s : ℝ) (μ : Measure (Point d)) (p : Point d) :
    (normalizeMeasure δ s μ p r).support = closure (normalizeMap δ p r '' μ.support) := by
  apply Subset.antisymm
  · apply Measure.support_subset_of_isClosed isClosed_closure
    rw [mem_ae_iff, normalizeMeasure, smul_apply,
      Measure.map_apply (hδ.continuous_normalizeMap p r).measurable
        isClosed_closure.measurableSet.compl]
    have hsub : normalizeMap δ p r ⁻¹' (closure (normalizeMap δ p r '' μ.support))ᶜ ⊆
        μ.supportᶜ := fun x hx h => hx (subset_closure (mem_image_of_mem _ h))
    rw [measure_mono_null hsub Measure.measure_compl_support, smul_zero]
  · apply closure_minimal _ Measure.isClosed_support
    rintro _ ⟨x,hx,rfl⟩
    exact hδ.normalizeMap_mem_support hr s p hx

theorem Homogeneous.support_normalizeMeasure (hδ : Homogeneous δ)
    (h : InvertibleTranslations δ) (hr : 0 < r) (s : ℝ) (μ : Measure (Point d)) (p : Point d) :
    (normalizeMeasure δ s μ p r).support = normalizeMap δ p r '' μ.support := by
  rw [hδ.support_normalizeMeasure_closure hr]
  exact ((hδ.normalizeHomeomorph h p hr).isClosedMap _ Measure.isClosed_support).closure_eq

theorem Homogeneous.mem_support_normalizeMeasure_iff (hδ : Homogeneous δ)
    (h : InvertibleTranslations δ) (hr : 0 < r) (s : ℝ) (μ : Measure (Point d)) (p y : Point d) :
    y ∈ (normalizeMeasure δ s μ p r).support ↔ denormalizeMap δ p r y ∈ μ.support := by
  rw [hδ.support_normalizeMeasure h hr]
  constructor
  · rintro ⟨x,hx,rfl⟩
    rwa [h.denormalize_normalize hr]
  · exact fun hy => ⟨_,hy,h.normalize_denormalize hr p y⟩

theorem Homogeneous.normalizeMap_mem_support_iff (hδ : Homogeneous δ)
    (h : InvertibleTranslations δ) (hr : 0 < r) (s : ℝ) (μ : Measure (Point d)) (p x : Point d) :
    normalizeMap δ p r x ∈ (normalizeMeasure δ s μ p r).support ↔ x ∈ μ.support := by
  rw [hδ.mem_support_normalizeMeasure_iff h hr, h.denormalize_normalize hr]

theorem Homogeneous.normalizeMeasure_ball (hδ : Homogeneous δ) (hr : 0 < r)
    (s : ℝ) (μ : Measure (Point d)) (p x : Point d) (t : ℝ) :
    normalizeMeasure δ s μ p r (ball δ (normalizeMap δ p r x) t) =
      ENNReal.ofReal (r ^ (-s)) * μ (ball δ x (r * t)) := by
  have ho (y : Point d) : IsOpen (ball δ y t) :=
    isOpen_Iio.preimage (continuous_gauge.comp
      (hδ.continuous.comp (continuous_const.prodMk continuous_id)))
  rw [normalizeMeasure, smul_apply, smul_eq_mul,
    Measure.map_apply (hδ.continuous_normalizeMap p r).measurable (ho _).measurableSet,
    hδ.preimage_ball_normalizeMap hr]

theorem Homogeneous.below_normalizeMeasure_iff (hδ : Homogeneous δ) (hr : 0 < r)
    (s : ℝ) (μ : Measure (Point d)) (p : Point d) (t : ℝ) :
    Below δ (normalizeMeasure δ s μ p r) t ↔ Below δ μ (r * t) := by
  constructor
  · rintro ⟨x,hx,y,hy,hxy⟩
    rw [hδ.support_normalizeMeasure_closure hr] at hx hy
    let A := normalizeMap δ p r '' μ.support
    have hcl : (x,y) ∈ closure (A ×ˢ A) := by
      rw [closure_prod_eq]
      exact ⟨hx,hy⟩
    have ho : IsOpen {z : Point d × Point d | t < gauge (δ z.1 z.2)} :=
      isOpen_Ioi.preimage (continuous_gauge.comp hδ.continuous)
    obtain ⟨⟨a,b⟩,hab,⟨u,hu,rfl⟩,⟨v,hv,rfl⟩⟩ :=
      mem_closure_iff_nhds.mp hcl _ (ho.mem_nhds hxy)
    refine ⟨u,hu,v,hv,?_⟩
    change t < gauge (δ (normalizeMap δ p r u) (normalizeMap δ p r v)) at hab
    rwa [hδ.gauge_normalizeMap hr, lt_inv_mul_iff₀ hr] at hab
  · rintro ⟨x,hx,y,hy,hxy⟩
    refine ⟨_,hδ.normalizeMap_mem_support hr s p hx,_,hδ.normalizeMap_mem_support hr s p hy,?_⟩
    rwa [hδ.gauge_normalizeMap hr, lt_inv_mul_iff₀ hr]

theorem Homogeneous.below_one_normalizeMeasure (hδ : Homogeneous δ) (hr : 0 < r)
    (s : ℝ) (p : Point d) (hb : Below δ μ r) :
    Below δ (normalizeMeasure δ s μ p r) 1 := by
  rwa [hδ.below_normalizeMeasure_iff hr, mul_one]

theorem ADR.normalize_bounds (hμ : ADR δ s C μ) (hδ : Homogeneous δ)
    (hr : 0 < r) (p : Point d) {x : Point d} (hx : x ∈ μ.support)
    {t : ℝ} (ht : 0 < t) (hb : Below δ (normalizeMeasure δ s μ p r) t) :
    ENNReal.ofReal (t ^ s / C) ≤
      normalizeMeasure δ s μ p r (ball δ (normalizeMap δ p r x) t) ∧
    normalizeMeasure δ s μ p r (ball δ (normalizeMap δ p r x) t) ≤
      ENNReal.ofReal (C * t ^ s) := by
  rw [hδ.below_normalizeMeasure_iff hr] at hb
  obtain ⟨hl,hu⟩ := hμ.bounds x hx _ (mul_pos hr ht) hb
  have hmul : r ^ (-s) * (r * t) ^ s = t ^ s := by
    rw [Real.mul_rpow hr.le ht.le, ← mul_assoc, ← Real.rpow_add hr, neg_add_cancel,
      Real.rpow_zero, one_mul]
  have hpos := (Real.rpow_pos_of_pos hr (-s)).le
  rw [hδ.normalizeMeasure_ball hr]
  constructor
  · refine le_trans ?_ (mul_le_mul_right hl (ENNReal.ofReal (r ^ (-s))))
    rw [← ENNReal.ofReal_mul hpos, ← mul_div_assoc, hmul]
  · refine le_trans (mul_le_mul_right hu (ENNReal.ofReal (r ^ (-s)))) ?_
    rw [← ENNReal.ofReal_mul hpos, mul_left_comm, hmul]

/-- The centers of two balls may be perturbed at the cost of an arbitrarily small
increase in radius. Compactness of bounded differences suffices, even without a
triangle inequality or invertibility of translations. -/
theorem Homogeneous.ball_subset_near (hδ : Homogeneous δ) (x : Point d)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∀ᶠ y in 𝓝 x, ball δ y a ⊆ ball δ x b ∧ ball δ x a ⊆ ball δ y b := by
  have flip (y z : Point d) : δ 0 (δ y z) = δ z y := by
    simpa only [hδ.diag] using hδ.translate z y z
  have hc : Continuous (δ 0) :=
    hδ.continuous.comp (continuous_const.prodMk continuous_id)
  have hs : Continuous (scale a : Point d → Point d) := by unfold scale; fun_prop
  -- A compact set containing all reverse differences from balls of radius a.
  let K := (δ 0 ∘ scale a) '' Metric.closedBall (0 : Point d) 1 ∩
    {w | gauge (δ 0 w) ≤ a}
  have hK : IsCompact K :=
    ((isCompact_closedBall _ _).image (hc.comp hs)).inter_right
      (isClosed_le (continuous_gauge.comp hc) continuous_const)
  have hmem (y z : Point d) (hz : z ∈ ball δ y a) : δ z y ∈ K := by
    change gauge (δ y z) < a at hz
    refine ⟨⟨scale a⁻¹ (δ y z),unit_box ?_,?_⟩,?_⟩
    · rw [gauge_scale (inv_pos.mpr ha), inv_mul_le_iff₀ ha, mul_one]
      exact hz.le
    · rw [Function.comp_apply, scale_scale_inv ha, flip]
    · change gauge (δ 0 (δ z y)) ≤ a
      rw [flip]
      exact hz.le
  have ho : IsOpen {w : Point d × Point d | gauge (δ w.1 w.2) < b} :=
    isOpen_Iio.preimage (continuous_gauge.comp hδ.continuous)
  have hin : {(0 : Point d)} ×ˢ K ⊆ {w : Point d × Point d | gauge (δ w.1 w.2) < b} := by
    rintro ⟨u,v⟩ ⟨hu,hv⟩
    change u = 0 at hu
    subst u
    exact lt_of_le_of_lt hv.2 hab
  obtain ⟨U,V,hU,_,hzero,hKV,hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hK ho hin
  have hsub (u v : Point d) (hu : δ u v ∈ U) : ball δ v a ⊆ ball δ u b := by
    intro z hz
    have H : gauge (δ (δ u v) (δ z v)) < b :=
      @hUV (δ u v, δ z v) ⟨hu,hKV (hmem v z hz)⟩
    rwa [hδ.translate] at H
  have hu : U ∈ 𝓝 (δ x x) := by
    rw [hδ.diag]
    exact hU.mem_nhds (hzero (mem_singleton _))
  have hl : Continuous (fun y => δ x y) :=
    hδ.continuous.comp (continuous_const.prodMk continuous_id)
  have hr : Continuous (fun y => δ y x) :=
    hδ.continuous.comp (continuous_id.prodMk continuous_const)
  filter_upwards [(hl.continuousAt (x := x)).preimage_mem_nhds hu,
      (hr.continuousAt (x := x)).preimage_mem_nhds hu]
    with y hy hy' using ⟨hsub x y hy,hsub y x hy'⟩

/-- It suffices to check the ball bounds on a dense subset of the support.
Finiteness on small balls also supplies local finiteness and hence regularity. -/
theorem Homogeneous.adr_of_dense (hδ : Homogeneous δ) (hC : 0 < C)
    (hdiam : Below δ μ 0) {A : Set (Point d)} (hA : μ.support ⊆ closure A)
    (hbound : ∀ y ∈ A, ∀ t : ℝ, 0 < t → Below δ μ t →
      ENNReal.ofReal (t ^ s / C) ≤ μ (ball δ y t) ∧
      μ (ball δ y t) ≤ ENNReal.ofReal (C * t ^ s)) : ADR δ s C μ := by
  have hb (x : Point d) (hx : x ∈ μ.support) (t : ℝ) (ht : 0 < t) (hd : Below δ μ t) :
      ENNReal.ofReal (t ^ s / C) ≤ μ (ball δ x t) ∧
      μ (ball δ x t) ≤ ENNReal.ofReal (C * t ^ s) := by
    obtain ⟨u,hu,v,hv,huv⟩ := hd
    have hl : Tendsto (fun a : ℝ => a ^ s) (𝓝[<] t) (𝓝 (t ^ s)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.rpow_const (Or.inl ht.ne'))
    have hr : Tendsto (fun b : ℝ => b ^ s) (𝓝[>] t) (𝓝 (t ^ s)) :=
      tendsto_nhdsWithin_of_tendsto_nhds (tendsto_id.rpow_const (Or.inl ht.ne'))
    constructor
    · apply le_of_tendsto (ENNReal.tendsto_ofReal (hl.div_const C))
      filter_upwards [Ioo_mem_nhdsLT ht] with a ha
      obtain ⟨y,hy,hyA⟩ := mem_closure_iff_nhds.mp (hA hx) _
        (hδ.ball_subset_near x ha.1 ha.2)
      exact (hbound y hyA a ha.1 ⟨u,hu,v,hv,ha.2.trans huv⟩).1.trans (measure_mono hy.1)
    · apply ge_of_tendsto (ENNReal.tendsto_ofReal (hr.const_mul C))
      filter_upwards [Ioo_mem_nhdsGT huv] with b hb
      obtain ⟨y,hy,hyA⟩ := mem_closure_iff_nhds.mp (hA hx) _
        (hδ.ball_subset_near x ht hb.1)
      exact (measure_mono hy.2).trans (hbound y hyA b (ht.trans hb.1) ⟨u,hu,v,hv,hb.2⟩).2
  refine ⟨?_,hdiam,hC,hb⟩
  suffices IsLocallyFiniteMeasure μ by infer_instance
  refine ⟨fun x => ?_⟩
  by_cases hx : x ∈ μ.support
  · obtain ⟨u,hu,v,hv,huv⟩ := hdiam
    obtain ⟨t,ht,ht'⟩ := exists_between huv
    refine ⟨ball δ x t,?_,(hb x hx t ht ⟨u,hu,v,hv,ht'⟩).2.trans_lt ENNReal.ofReal_lt_top⟩
    have ho : IsOpen (ball δ x t) := isOpen_Iio.preimage (continuous_gauge.comp
      (hδ.continuous.comp (continuous_const.prodMk continuous_id)))
    apply ho.mem_nhds
    change gauge (δ x x) < t
    simpa [hδ.diag, gauge] using ht
  · obtain ⟨U,hU,hnull⟩ := Measure.notMem_support_iff_exists.mp hx
    exact ⟨U,hU,hnull.trans_lt ENNReal.zero_lt_top⟩

/-- Rescaling preserves the ADR constant for every center and positive scale.
The support can acquire limit points if the translations are not invertible. -/
theorem ADR.normalize (hμ : ADR δ s C μ) (hδ : Homogeneous δ)
    (p : Point d) (hr : 0 < r) : ADR δ s C (normalizeMeasure δ s μ p r) := by
  have hd : Below δ (normalizeMeasure δ s μ p r) 0 := by
    rw [hδ.below_normalizeMeasure_iff hr, mul_zero]
    exact hμ.diameter
  refine hδ.adr_of_dense hμ.positive hd (hδ.support_normalizeMeasure_closure hr s μ p).subset ?_
  rintro _ ⟨x,hx,rfl⟩ t ht hb
  exact hμ.normalize_bounds hδ hr p hx ht hb

/-- Section 4.1 normalization of a support ball strictly below the diameter. -/
theorem ADR.normalize_at (hμ : ADR δ s C μ) (hδ : Homogeneous δ)
    (hp : p ∈ μ.support) (hr : 0 < r) (hb : Below δ μ r) :
    let ν := ENNReal.ofReal (r ^ (-s)) • μ.map (fun q => scale r⁻¹ (δ q p))
    ADR δ s C ν ∧ 0 ∈ ν.support ∧ Below δ ν 1 :=
  ⟨hμ.normalize hδ p hr, hδ.zero_mem_support_normalizeMeasure hr s hp,
    hδ.below_one_normalizeMeasure hr s p hb⟩

end Parabolic
