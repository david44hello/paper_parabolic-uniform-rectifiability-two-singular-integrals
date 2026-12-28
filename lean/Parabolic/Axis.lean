-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Maximal

@[expose] public section
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Parabolic
variable {d : ℕ}

def axis (d : ℕ) : Measure (Point d) :=
  (volume : Measure ℝ).map (fun t => ((0 : Space d), t))

private lemma continuous_axisMap (d : ℕ) :
    Continuous (fun t : ℝ => ((0 : Space d), t)) :=
  continuous_const.prodMk continuous_id

private lemma isOpen_ball_par (p : Point d) (r : ℝ) : IsOpen (ball par p r) :=
  isOpen_Iio.preimage (continuous_gauge.comp (continuous_const.sub continuous_id))

private lemma gauge_axis (t : ℝ) : gauge ((0 : Space d), t) = 2 * Real.sqrt |t| := by
  unfold gauge
  dsimp only
  simp only [norm_zero, zero_pow (by norm_num : 4 ≠ 0), zero_add]
  have h1 : (16 : ℝ) * t ^ 2 = (4 * |t|) ^ 2 := by
    rw [mul_pow, sq_abs]
    ring
  rw [h1, Real.sqrt_sq (by positivity), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h4]

private lemma preimage_ball_axis (t₀ r : ℝ) (hr : 0 < r) :
    (fun t : ℝ => ((0 : Space d), t)) ⁻¹' ball par ((0 : Space d), t₀) r =
      Ioo (t₀ - r ^ 2 / 4) (t₀ + r ^ 2 / 4) := by
  ext t
  simp only [mem_preimage, ball, mem_ofPred_eq, mem_Ioo]
  have hpar : par ((0 : Space d), t₀) ((0 : Space d), t) = ((0 : Space d), t₀ - t) :=
    Prod.ext (sub_self (0 : Space d)) rfl
  rw [hpar, gauge_axis]
  constructor
  · intro h
    have hs : 0 ≤ Real.sqrt |t₀ - t| := Real.sqrt_nonneg _
    have hsq : (2 * Real.sqrt |t₀ - t|) ^ 2 < r ^ 2 := by nlinarith
    rw [mul_pow, Real.sq_sqrt (abs_nonneg _)] at hsq
    have h4 : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [h4] at hsq
    have habs : |t₀ - t| < r ^ 2 / 4 := by linarith
    rw [abs_lt] at habs
    constructor <;> linarith
  · intro ⟨h1, h2⟩
    have habs : |t₀ - t| < r ^ 2 / 4 := abs_lt.mpr ⟨by linarith, by linarith⟩
    have hs : 0 ≤ Real.sqrt |t₀ - t| := Real.sqrt_nonneg _
    have hsq : (2 * Real.sqrt |t₀ - t|) ^ 2 = 4 * |t₀ - t| := by
      rw [mul_pow, Real.sq_sqrt (abs_nonneg _)]
      ring
    by_contra hge
    push Not at hge
    nlinarith

private lemma axis_ball (t₀ r : ℝ) (hr : 0 < r) :
    axis d (ball par ((0 : Space d), t₀) r) = ENNReal.ofReal (r ^ 2 / 2) := by
  rw [axis, Measure.map_apply (continuous_axisMap d).measurable
    (isOpen_ball_par _ _).measurableSet, preimage_ball_axis t₀ r hr, Real.volume_Ioo]
  congr 1
  ring

private lemma axis_isLocallyFinite (d : ℕ) : IsLocallyFiniteMeasure (axis d) := by
  refine ⟨fun p => ⟨Set.univ ×ˢ Ioo (p.2 - 1) (p.2 + 1), ?_, ?_⟩⟩
  · exact (isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, by linarith, by linarith⟩
  · rw [axis, Measure.map_apply (continuous_axisMap d).measurable
      (isOpen_univ.prod isOpen_Ioo).measurableSet]
    have hpre : (fun t : ℝ => ((0 : Space d), t)) ⁻¹' (Set.univ ×ˢ Ioo (p.2 - 1) (p.2 + 1)) =
        Ioo (p.2 - 1) (p.2 + 1) := by
      ext t
      simp
    rw [hpre, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top

private lemma axis_pos_of_mem_nhds {t : ℝ} {s : Set (Point d)}
    (hs : s ∈ nhds ((0 : Space d), t)) : 0 < axis d s := by
  rcases mem_nhds_iff.mp hs with ⟨U, hUs, hUopen, htU⟩
  have hpre_open : IsOpen ((fun u : ℝ => ((0 : Space d), u)) ⁻¹' U) :=
    hUopen.preimage (continuous_axisMap d)
  have hpos : 0 < axis d U := by
    rw [axis, Measure.map_apply (continuous_axisMap d).measurable hUopen.measurableSet]
    exact hpre_open.measure_pos volume ⟨t, htU⟩
  exact lt_of_lt_of_le hpos (measure_mono hUs)

private lemma mem_support_axis (t : ℝ) : ((0 : Space d), t) ∈ (axis d).support := by
  exact (Measure.mem_support_iff_forall _).mpr (fun _ hs => axis_pos_of_mem_nhds hs)

lemma axis_fst_eq_zero {p : Point d} (hp : p ∈ (axis d).support) :
    p.1 = 0 := by
  have hC : IsClosed {q : Point d | q.1 = 0} :=
    isClosed_eq continuous_fst continuous_const
  have hU : IsOpen ({q : Point d | q.1 = 0})ᶜ := hC.isOpen_compl
  have hzero : axis d ({q : Point d | q.1 = 0})ᶜ = 0 := by
    rw [axis, Measure.map_apply (continuous_axisMap d).measurable hU.measurableSet]
    have hpre : (fun t : ℝ => ((0 : Space d), t)) ⁻¹' ({q : Point d | q.1 = 0})ᶜ = ∅ := by
      ext t
      simp
    rw [hpre, measure_empty]
  by_contra hne
  have hpU : p ∈ ({q : Point d | q.1 = 0})ᶜ := hne
  have hnhds : ({q : Point d | q.1 = 0})ᶜ ∈ nhds p := hU.mem_nhds hpU
  exact ((Measure.mem_support_iff_forall _).mp hp _ hnhds).ne' hzero

private lemma axis_ae_fst_eq_zero (d : ℕ) : ∀ᵐ q ∂(axis d), q.1 = 0 := by
  filter_upwards [Measure.support_mem_ae (μ := axis d)] with q hq
  exact axis_fst_eq_zero hq

lemma betaSq_axis_eq_zero (δ : Diff d) (q : Point d) (r : ℝ) :
    betaSq δ (axis d) 2 0 q r = 0 := by
  refine le_antisymm ?_ zero_le
  unfold betaSq
  refine iInf_le_of_le (0 : Space d) ?_
  refine iInf_le_of_le (⊥ : Submodule ℝ (Space d)) ?_
  refine iInf_le_of_le (by simp) ?_
  have hae : ∀ᵐ x ∂((axis d).restrict (ball δ q r)),
      ENNReal.ofReal (spatialDistance (0 : Space d) (⊥ : Submodule ℝ (Space d)) x ^ 2) = 0 := by
    filter_upwards [ae_restrict_of_ae (axis_ae_fst_eq_zero d)] with x hx
    unfold spatialDistance
    rw [hx, sub_self, Metric.infDist_zero_of_mem
      (show (0 : Space d) ∈ ((⊥ : Submodule ℝ (Space d)) : Set (Space d)) from Submodule.zero_mem ⊥)]
    simp
  rw [lintegral_congr_ae hae, lintegral_zero, mul_zero]

theorem axis_regular (d : ℕ) : ADR par 2 2 (axis d) := by
  refine
    { regular := by
        have : IsLocallyFiniteMeasure (axis d) := axis_isLocallyFinite d
        infer_instance
      diameter := by
        refine ⟨((0 : Space d), 0), mem_support_axis 0, ((0 : Space d), 1), mem_support_axis 1, ?_⟩
        have hpar : par ((0 : Space d), (0 : ℝ)) ((0 : Space d), (1 : ℝ)) =
            ((0 : Space d), (-1 : ℝ)) :=
          Prod.ext (sub_self (0 : Space d)) (zero_sub (1 : ℝ))
        rw [hpar, gauge_axis]
        simp only [abs_neg, abs_one, Real.sqrt_one, mul_one]
        norm_num
      positive := by norm_num
      bounds := by
        rintro ⟨x, t⟩ hp r hr _
        have hx : x = 0 := axis_fst_eq_zero hp
        subst hx
        rw [axis_ball t r hr, Real.rpow_two]
        constructor
        · exact le_rfl
        · apply ENNReal.ofReal_le_ofReal
          have := sq_nonneg r
          linarith }

theorem axis_square (d : ℕ) : Square par (axis d) 2 0 1 := by
  intro p _ R _
  simp [betaSq_axis_eq_zero]

end Parabolic
