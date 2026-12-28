-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Growth

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d : ℕ} {δ : Diff d} {μ : Measure (Point d)} {r s M : ℝ}

/-- Only the dilation factor is cancelled, so this also holds at the origin. -/
theorem scalar_scale (s : ℝ) {a : ℝ} (ha : 0 < a) (z : Point d) :
    scalar s (scale a z) = (a ^ (-s)) • scalar s z := by
  have hg : 0 ≤ gauge z := Real.sqrt_nonneg _
  have hnum : 8 * s * (a ^ 2 * z.2) ^ 2 = a ^ 4 * (8 * s * z.2 ^ 2) := by ring
  unfold scalar
  rw [gauge_scale ha, Real.mul_rpow ha.le hg, mul_pow, smul_eq_mul]
  simp only [scale, hnum, mul_div_mul_left _ _ (pow_ne_zero 4 ha.ne'), mul_assoc]

theorem heat_scale (s : ℝ) {a : ℝ} (ha : 0 < a) (z : Point d) :
    heat s (scale a z) = a ^ (-(s + 1)) * heat s z := by
  by_cases ht : z.2 = 0
  · simp [heat, scale, ht]
  have he : -(a * ‖z.1‖) ^ 2 / (4 * (a ^ 2 * |z.2|)) =
      -‖z.1‖ ^ 2 / (4 * |z.2|) := by
    rw [mul_pow, ← mul_neg, mul_left_comm (4 : ℝ), mul_div_mul_left _ _ (pow_ne_zero 2 ha.ne')]
  have hp : (a ^ 2) ^ (-(s + 1) / 2) = a ^ (-(s + 1)) := by
    rw [← Real.rpow_natCast_mul ha.le]
    congr 1
    norm_num
    ring
  simp only [heat, scale, ite_eq_right ht, ite_eq_right (mul_ne_zero (pow_ne_zero 2 ha.ne') ht),
    abs_mul, abs_of_nonneg (sq_nonneg a), norm_smul, Real.norm_of_nonneg ha.le, he,
    Real.mul_rpow (sq_nonneg a) (abs_nonneg z.2), hp, mul_assoc]

theorem evenHeat_scale (s : ℝ) {a : ℝ} (ha : 0 < a) (z : Point d) :
    evenHeat s (scale a z) = (a ^ (-s)) • evenHeat s z := by
  have hp : a ^ (-(s + 1)) * a = a ^ (-s) := by
    rw [← Real.rpow_add_one ha.ne', show -(s + 1) + 1 = -s by ring]
  unfold evenHeat
  rw [heat_scale s ha]
  change (a ^ (-(s + 1)) * heat s z) • a • z.1 = _
  rw [smul_smul, mul_right_comm, hp, smul_smul]

variable {F : Type} [NormedAddCommGroup F] {T : Point d → Point d}

namespace Annular

/-- The input and output norms acquire exactly the same factor. -/
theorem eLpNorm_smul_map (hT : MeasurableEmbedding T) {c : ℝ≥0∞} (hc : c ≠ 0)
    (g : Point d → F) (u : ℝ≥0∞) :
    eLpNorm g u (c • μ.map T) = c ^ (1 / u).toReal * eLpNorm (g ∘ T) u μ := by
  rw [eLpNorm_smul_measure_of_ne_zero hc, hT.eLpNorm_map_measure, smul_eq_mul]

theorem memLp_smul_map_iff (hT : MeasurableEmbedding T) {c : ℝ≥0∞} (hc : c ≠ 0)
    (hc' : c ≠ ∞) {g : Point d → F} {u : ℝ≥0∞} :
    MemLp g u (c • μ.map T) ↔ MemLp (g ∘ T) u μ := by
  rw [← hT.memLp_map_measure_iff]
  refine ⟨fun h => ?_, fun h => h.smul_measure hc'⟩
  simpa only [smul_smul, ENNReal.inv_mul_cancel hc hc', one_smul] using
    h.smul_measure (ENNReal.inv_ne_top.mpr hc)

variable [NormedSpace ℝ F] {K : Point d → F}

/-- Pull back the open annulus exactly, including its strict endpoints.
The kernel and measure factors cancel. Integrability is transported separately
so the integral identity does not hide a divergent integral. -/
theorem rescale_truncation (hr : 0 < r) (hT : MeasurableEmbedding T)
    (hδT : ∀ x y, δ (T x) (T y) = scale r⁻¹ (δ x y))
    (hK : ∀ a : ℝ, 0 < a → ∀ z, K (scale a z) = (a ^ (-s)) • K z)
    (μ : Measure (Point d)) (f : Point d → ℝ) (a b : ℝ) (x : Point d) :
    let ν := ENNReal.ofReal (r ^ (-s)) • μ.map T
    (IntegrableOn (fun y => f y • K (δ (T x) y)) {y | gauge (δ (T x) y) ∈ Ioo a b} ν ↔
      IntegrableOn (fun y => (f ∘ T) y • K (δ x y))
        {y | gauge (δ x y) ∈ Ioo (r * a) (r * b)} μ) ∧
    integralOn δ ν K f (Ioo a b) (T x) =
      integralOn δ μ K (f ∘ T) (Ioo (r * a) (r * b)) x := by
  have hp : 0 < r ^ (-s) := Real.rpow_pos_of_pos hr _
  have hc := (ENNReal.ofReal_pos.mpr hp).ne'
  have hpre : T ⁻¹' {y | gauge (δ (T x) y) ∈ Ioo a b} =
      {y | gauge (δ x y) ∈ Ioo (r * a) (r * b)} := by
    ext y
    simp only [mem_preimage, mem_ofPred_eq, mem_Ioo, hδT, gauge_scale (inv_pos.mpr hr),
      lt_inv_mul_iff₀ hr, inv_mul_lt_iff₀ hr]
  have hfun : (fun y => f y • K (δ (T x) y)) ∘ T =
      (fun y => (r ^ (-s))⁻¹ • ((f ∘ T) y • K (δ x y))) := by
    funext y
    simp only [Function.comp_apply, hδT, hK _ (inv_pos.mpr hr), Real.inv_rpow hr.le]
    exact smul_comm _ _ _
  dsimp only
  constructor
  · rw [IntegrableOn, Measure.restrict_smul, integrable_smul_measure hc ENNReal.ofReal_ne_top,
      hT.restrict_map, hT.integrable_map_iff, hpre, hfun, integrable_fun_smul_iff (inv_ne_zero hp.ne')]
    rfl
  · unfold integralOn
    rw [Measure.restrict_smul, integral_smul_measure, hT.restrict_map, hpre, hT.integral_map,
      ENNReal.toReal_ofReal hp.le]
    change (r ^ (-s)) • (∫ y in {y | gauge (δ x y) ∈ Ioo (r * a) (r * b)},
      ((fun z => f z • K (δ (T x) z)) ∘ T) y ∂μ) = _
    rw [hfun, integral_smul, smul_inv_smul₀ hp.ne']

theorem rescale_converges_iff (hr : 0 < r) (hT : MeasurableEmbedding T)
    (hδT : ∀ x y, δ (T x) (T y) = scale r⁻¹ (δ x y))
    (hK : ∀ a : ℝ, 0 < a → ∀ z, K (scale a z) = (a ^ (-s)) • K z)
    (μ : Measure (Point d)) (f : Point d → ℝ) (a b : ℝ) :
    Converges δ (ENNReal.ofReal (r ^ (-s)) • μ.map T) K f (Ioo a b) ↔
      Converges δ μ K (f ∘ T) (Ioo (r * a) (r * b)) := by
  have hc := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr (-s))).ne'
  unfold Converges
  rw [Measure.ae_ennreal_smul_measure_iff hc, hT.ae_map_iff]
  apply Filter.eventually_congr
  exact Filter.Eventually.of_forall fun x => (rescale_truncation hr hT hδT hK μ f a b x).1

/-- Translate by the center and dilate by the inverse radius. The same constant
works for all truncations, with no sign condition on the degree or the bound. -/
theorem rescale (h : Annular δ μ K M) (hδ : Homogeneous δ) (hr : 0 < r) (p : Point d)
    (hT : MeasurableEmbedding (fun q => scale r⁻¹ (δ q p)))
    (hK : ∀ a : ℝ, 0 < a → ∀ z, K (scale a z) = (a ^ (-s)) • K z) :
    Annular δ (ENNReal.ofReal (r ^ (-s)) • μ.map (fun q => scale r⁻¹ (δ q p))) K M := by
  let T := fun q => scale r⁻¹ (δ q p)
  let c := ENNReal.ofReal (r ^ (-s))
  change MeasurableEmbedding T at hT
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hr (-s))).ne'
  have hc' : c ≠ ∞ := ENNReal.ofReal_ne_top
  have hδT (x y : Point d) : δ (T x) (T y) = scale r⁻¹ (δ x y) := by
    unfold T
    rw [hδ.dilate, hδ.translate]
  change Annular δ (c • μ.map T) K M
  intro a b ha hab f hf
  have hf' := (memLp_smul_map_iff hT hc hc').mp hf
  obtain ⟨hconv, hmem, hbound⟩ :=
    h (r * a) (r * b) (mul_pos hr ha) (mul_lt_mul_of_pos_left hab hr) (f ∘ T) hf'
  have hop : integralOn δ (c • μ.map T) K f (Ioo a b) ∘ T =
      integralOn δ μ K (f ∘ T) (Ioo (r * a) (r * b)) :=
    funext fun x => (rescale_truncation hr hT hδT hK μ f a b x).2
  refine ⟨(rescale_converges_iff hr hT hδT hK μ f a b).mpr hconv, ?_, ?_⟩
  · rw [memLp_smul_map_iff hT hc hc', hop]
    exact hmem
  · rw [eLpNorm_smul_map hT hc, eLpNorm_smul_map hT hc, hop, mul_left_comm (ENNReal.ofReal M)]
    exact mul_le_mul_of_nonneg_left hbound zero_le

theorem rescale_scalar (h : Annular δ μ (scalar s) M) (hδ : Homogeneous δ)
    (hr : 0 < r) (p : Point d) (hT : MeasurableEmbedding (fun q => scale r⁻¹ (δ q p))) :
    Annular δ (ENNReal.ofReal (r ^ (-s)) • μ.map (fun q => scale r⁻¹ (δ q p))) (scalar s) M :=
  h.rescale hδ hr p hT (fun _ ha z => scalar_scale s ha z)

theorem rescale_evenHeat (h : Annular δ μ (evenHeat s) M) (hδ : Homogeneous δ)
    (hr : 0 < r) (p : Point d) (hT : MeasurableEmbedding (fun q => scale r⁻¹ (δ q p))) :
    Annular δ (ENNReal.ofReal (r ^ (-s)) • μ.map (fun q => scale r⁻¹ (δ q p))) (evenHeat s) M :=
  h.rescale hδ hr p hT (fun _ ha z => evenHeat_scale s ha z)

theorem rescale_scalar_par (h : Annular par μ (scalar s) M) (hr : 0 < r) (p : Point d)
    (hT : MeasurableEmbedding (fun q => scale r⁻¹ (par q p))) :
    Annular par (ENNReal.ofReal (r ^ (-s)) • μ.map (fun q => scale r⁻¹ (par q p))) (scalar s) M :=
  h.rescale_scalar par_homogeneous hr p hT

theorem rescale_scalar_groupDiff {n : ℕ} {μ : Measure (Point (n+n))}
    (h : Annular (groupDiff n) μ (scalar s) M) (hr : 0 < r) (p : Point (n+n))
    (hT : MeasurableEmbedding (fun q => scale r⁻¹ (groupDiff n q p))) :
    Annular (groupDiff n)
      (ENNReal.ofReal (r ^ (-s)) • μ.map (fun q => scale r⁻¹ (groupDiff n q p))) (scalar s) M :=
  h.rescale_scalar (group_homogeneous n) hr p hT

theorem rescale_evenHeat_par (h : Annular par μ (evenHeat s) M) (hr : 0 < r) (p : Point d)
    (hT : MeasurableEmbedding (fun q => scale r⁻¹ (par q p))) :
    Annular par (ENNReal.ofReal (r ^ (-s)) • μ.map (fun q => scale r⁻¹ (par q p))) (evenHeat s) M :=
  h.rescale_evenHeat par_homogeneous hr p hT

theorem rescale_evenHeat_groupDiff {n : ℕ} {μ : Measure (Point (n+n))}
    (h : Annular (groupDiff n) μ (evenHeat s) M) (hr : 0 < r) (p : Point (n+n))
    (hT : MeasurableEmbedding (fun q => scale r⁻¹ (groupDiff n q p))) :
    Annular (groupDiff n)
      (ENNReal.ofReal (r ^ (-s)) • μ.map (fun q => scale r⁻¹ (groupDiff n q p))) (evenHeat s) M :=
  h.rescale_evenHeat (group_homogeneous n) hr p hT

end Annular

end Parabolic
