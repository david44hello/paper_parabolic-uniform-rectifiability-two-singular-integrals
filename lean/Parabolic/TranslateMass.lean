-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.DensityBalls

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ ν : Measure (Point d)} {s C A : ℝ}
  {K U : Set (Point d)}

/-- Count pairs in K × U of parabolic distance less than r. In the first
order of integration each section contains the full ball. In the reverse
order the intersection with K can only decrease the mass. -/
theorem par_ball_pair_bound [SFinite μ] [SFinite ν] (hK : MeasurableSet K)
    (hU : MeasurableSet U) {r : ℝ} (hin : ∀ x ∈ K, ball par x r ⊆ U)
    {a b : ℝ≥0∞} (hl : ∀ x ∈ μ.support, a ≤ ν (ball par x r))
    (hu : ∀ y ∈ ν.support, μ (ball par y r) ≤ b) :
    a * μ K ≤ b * ν U := by
  let D := {z : Point d × Point d | gauge (par z.1 z.2) < r}
  have hm : MeasurableSet D :=
    measurableSet_lt (measurable_gauge.comp continuous_uncurry_par.measurable) measurable_const
  calc
    a * μ K = ∫⁻ _x in K, a ∂μ := (setLIntegral_const _ _).symm
    _ ≤ (μ.restrict K).prod (ν.restrict U) D := by
      rw [Measure.prod_apply hm]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hK, ae_restrict_of_ae (Measure.support_mem_ae (μ := μ))]
        with x hx hs
      change a ≤ ν.restrict U (ball par x r)
      rw [Measure.restrict_apply' hU, inter_eq_self_of_subset_left (hin x hx)]
      exact hl x hs
    _ ≤ ∫⁻ _y in U, b ∂ν := by
      rw [Measure.prod_apply_symm hm]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae (Measure.support_mem_ae (μ := ν))] with y hy
      rw [Measure.restrict_apply' hK]
      refine (measure_mono ?_).trans (hu y hy)
      rintro x ⟨hx,_⟩
      change gauge (y-x) < r
      rw [← neg_sub x y,gauge_neg]
      exact hx
    _ = b * ν U := setLIntegral_const _ _

/-- The cross-support lower and upper power bounds give a sharp uniform
comparison of regular measures. Neither measure needs finite total mass. -/
theorem measure_le_of_par_ball_bounds (hμ : μ.Regular) (hν : ν.Regular)
    (hC : 0 < C) (hA : 0 < A)
    (hl : ∀ x ∈ μ.support, ∀ r : ℝ, 0 < r → ENNReal.ofReal (r^s / C) ≤ ν (ball par x r))
    (hu : ∀ y ∈ ν.support, ∀ r : ℝ, 0 < r → μ (ball par y r) ≤ ENNReal.ofReal (A * r^s)) :
    μ ≤ ENNReal.ofReal (A*C) • ν := by
  have hreg : (ENNReal.ofReal (A*C) • ν).OuterRegular :=
    Measure.OuterRegular.smul ν ENNReal.ofReal_ne_top
  apply Measure.le_iff'.mpr
  intro S
  rw [S.measure_eq_iInf_isOpen (ENNReal.ofReal (A*C) • ν)]
  refine le_iInf fun U => le_iInf fun hSU => le_iInf fun hU => (measure_mono hSU).trans ?_
  rw [hU.measure_eq_iSup_isCompact μ, smul_apply, smul_eq_mul]
  refine iSup_le fun K => iSup_le fun hKU => iSup_le fun hK => ?_
  obtain ⟨r,hr,hin⟩ := compact_par_ball_neighborhood hK hU hKU
  have hp : 0 < r^s / C := by positivity
  have he : ENNReal.ofReal (r^s / C) * ENNReal.ofReal (A*C) = ENNReal.ofReal (A*r^s) := by
    rw [← ENNReal.ofReal_mul hp.le]
    congr 1
    field_simp
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hp).ne'
    ENNReal.ofReal_ne_top).mp
  rw [← mul_assoc, he]
  exact par_ball_pair_bound hK.measurableSet hU.measurableSet hin
    (fun x hx => hl x hx r hr) (fun y hy => hu y hy r hr)

/-- Translation is normalization at unit scale around the opposite center. -/
theorem par_translate_support_iff (μ : Measure (Point d)) (v x : Point d) :
    x ∈ (μ.map (fun q => q + v)).support ↔ x - v ∈ μ.support := by
  have he : normalizeMap par (-v) 1 = fun q => q + v := by
    funext q
    simp [normalizeMap, scale, par]
    rfl
  have h := par_homogeneous.mem_support_normalizeMeasure_iff par_invertibleTranslations
    one_pos 0 μ (-v) x
  simpa [normalizeMeasure, he, denormalizeMap, scale, par] using h

/-- Translation shifts the center of each ball and leaves its radius unchanged. -/
theorem par_translate_ball (μ : Measure (Point d)) (v x : Point d) (r : ℝ) :
    μ.map (fun q => q + v) (ball par x r) = μ (ball par (x-v) r) := by
  have ho : IsOpen (ball par x r) :=
    isOpen_Iio.preimage (continuous_gauge.comp (continuous_const.sub continuous_id))
  have hm : Measurable (fun q : Point d => q + v) := by fun_prop
  rw [Measure.map_apply hm ho.measurableSet]
  congr 1
  ext y
  change gauge (x - (y + v)) < r ↔ gauge (x - v - y) < r
  rw [show x - (y + v) = x - v - y by abel]

/-- Two-sided comparison for any translation preserving the support.
The bounds are on the original measure alone. -/
theorem translate_mass_of_par_bounds (hμ : μ.Regular) (hC : 0 < C)
    (hb : ∀ x ∈ μ.support, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (r^s / C) ≤ μ (ball par x r) ∧
      μ (ball par x r) ≤ ENNReal.ofReal (C * r^s))
    (v : Point d) (hs : ∀ x, x - v ∈ μ.support ↔ x ∈ μ.support) :
    μ.map (fun q => q + v) ≤ ENNReal.ofReal (C^2) • μ ∧
      μ ≤ ENNReal.ofReal (C^2) • μ.map (fun q => q + v) := by
  let ν := μ.map (fun q => q + v)
  have hν : ν.Regular := hμ.map (Homeomorph.addRight v)
  have he : ν.support = μ.support := by
    ext x
    exact (par_translate_support_iff μ v x).trans (hs x)
  have hb' (x) (hx : x ∈ μ.support) (r : ℝ) (hr : 0 < r) :
      ENNReal.ofReal (r^s / C) ≤ ν (ball par x r) ∧
      ν (ball par x r) ≤ ENNReal.ofReal (C * r^s) := by
    unfold ν
    rw [par_translate_ball]
    exact hb _ ((hs x).mpr hx) r hr
  rw [sq]
  constructor
  · refine measure_le_of_par_ball_bounds (s := s) hν hμ hC hC ?_
      (fun x hx r hr => (hb' x hx r hr).2)
    rw [he]
    exact fun x hx r hr => (hb x hx r hr).1
  · refine measure_le_of_par_ball_bounds (s := s) hμ hν hC hC
      (fun x hx r hr => (hb' x hx r hr).1) ?_
    rw [he]
    exact fun x hx r hr => (hb x hx r hr).2

/-- Every spatial translation along the product support has the same
comparison constant, independently of the translation vector. -/
theorem ADR.translate_mass (hμ : ADR par s C μ) (hd : ∀ R : ℝ, Below par μ R)
    {V : Submodule ℝ (Space d)} {T : Set ℝ}
    (hsupp : μ.support = {p | p.1 ∈ V ∧ p.2 ∈ T}) {h : Space d} (hh : h ∈ V) :
    μ.map (fun q => q + (h,0)) ≤ ENNReal.ofReal (C^2) • μ ∧
      μ ≤ ENNReal.ofReal (C^2) • μ.map (fun q => q + (h,0)) := by
  refine translate_mass_of_par_bounds (s := s) hμ.regular hμ.positive
    (fun x hx r hr => hμ.bounds x hx r hr (hd r)) (h,0) ?_
  intro x
  rw [hsupp]
  simp only [mem_ofPred_eq,Prod.fst_sub,Prod.snd_sub,sub_zero]
  constructor
  · rintro ⟨hx,ht⟩
    exact ⟨by simpa using V.add_mem hx hh,ht⟩
  · rintro ⟨hx,ht⟩
    exact ⟨V.sub_mem hx hh,ht⟩

end Parabolic
