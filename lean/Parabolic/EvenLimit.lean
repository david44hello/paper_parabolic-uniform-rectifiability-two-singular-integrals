-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.LimitKernel

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace Parabolic
open LimitKernel

variable {d : ℕ} {δ : Diff d} {s a b M : ℝ}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Only the exterior of each inner ball needs a bounded continuous model. -/
def HasExteriorExtension (K : Point d → E) : Prop :=
  ∀ a : ℝ, 0 < a → ∃ J : Point d →ᵇ E, ∀ z, a < gauge z → J z = K z

namespace EvenLimit

theorem evenHeat_shift (s : ℝ) (z : Point d) :
    evenHeat s z = |z.2| • evenHeat (s+2) z := by
  by_cases hz : z.2 = 0
  · simp [evenHeat, heat, hz]
  have hp := abs_pos.mpr hz
  unfold evenHeat heat
  rw [smul_smul, ite_eq_right hz, ite_eq_right hz,
    show -(s+1)/2 = 1 + (-(s+2+1)/2) by ring,
    Real.rpow_add hp, Real.rpow_one, mul_assoc]

/-- On a nonzero spatial slice at time zero, extract one power of time
and use the size estimate with exponent s+2 on a neighborhood. -/
theorem continuousAt_evenHeat (hs : 0 < s) {z : Point d} (hz : 0 < gauge z) :
    ContinuousAt (evenHeat s) z := by
  by_cases ht : z.2 = 0
  · let C := heatSizeConst (s+2) * (gauge z / 2) ^ (-(s+2))
    have he : evenHeat s z = 0 := by simp [evenHeat, heat, ht]
    rw [ContinuousAt, he]
    refine squeeze_zero_norm' (a := fun w : Point d => |w.2| * C) ?_ ?_
    · filter_upwards [continuous_gauge.continuousAt.eventually
        (lt_mem_nhds (half_lt_self hz))] with w hw
      rw [evenHeat_shift s w, norm_smul, Real.norm_of_nonneg (abs_nonneg _)]
      exact mul_le_mul_of_nonneg_left
        (norm_evenHeat_le_of_le_gauge (by positivity : 0 < s+2) (half_pos hz) (le_of_lt hw))
        (abs_nonneg _)
    · simpa [ht] using! (continuous_snd.abs.mul (continuous_const (y := C))).tendsto z
  · have hp : |z.2| ≠ 0 := abs_ne_zero.mpr ht
    have hc : ContinuousAt (fun w : Point d =>
        |w.2| ^ (-(s+1)/2) * Real.exp (-(‖w.1‖^2) / (4*|w.2|))) z :=
      by
        have hn : (4:ℝ) * |z.2| ≠ 0 := mul_ne_zero (by norm_num) hp
        fun_prop (disch := first | exact hn | exact Or.inl hp | exact hp)
    refine (hc.smul continuous_fst.continuousAt).congr ?_
    filter_upwards [continuous_snd.continuousAt.eventually (eventually_ne_nhds ht)] with w hw
    simp only [evenHeat, heat, ite_eq_right (show w.2 ≠ 0 from hw)]
    rfl

def clippedHeat (s a : ℝ) (z : Point d) : Space d :=
  ramp (a/2) (gauge z - a/2) • evenHeat s z

theorem clippedHeat_zero (s : ℝ) {z : Point d} (hz : gauge z ≤ a/2) :
    clippedHeat s a z = 0 := by
  rw [clippedHeat, ramp, max_eq_right ((min_le_right _ _).trans (sub_nonpos.mpr hz)),
    zero_div, zero_smul]

theorem heat_extension (hs : 0 < s) : HasExteriorExtension (evenHeat s : Point d → Space d) := by
  intro a ha
  have hc : Continuous (clippedHeat s a : Point d → Space d) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : 0 < gauge z
    · have hr : Continuous (fun w : Point d => ramp (a/2) (gauge w - a/2)) :=
        ((continuous_const.min (continuous_gauge.sub continuous_const)).max
          continuous_const).div_const _
      exact hr.continuousAt.smul (continuousAt_evenHeat hs hz)
    · refine (continuousAt_const (y := (0 : Space d))).congr ?_
      have hl := lt_of_le_of_lt (le_of_not_gt hz) (half_pos ha)
      filter_upwards [continuous_gauge.continuousAt.eventually (gt_mem_nhds hl)] with w hw
      exact (clippedHeat_zero s (le_of_lt hw)).symm
  have hb (z : Point d) : ‖clippedHeat s a z‖ ≤ heatSizeConst s * (a/2)^(-s) := by
    rcases le_total (gauge z) (a/2) with h|h
    · rw [clippedHeat_zero s h, norm_zero]
      exact mul_nonneg (heatSizeConst_nonneg _) (Real.rpow_nonneg (half_pos ha).le _)
    obtain ⟨hl,hu⟩ := ramp_range (half_pos ha) (gauge z - a/2)
    rw [clippedHeat, norm_smul, Real.norm_of_nonneg hl]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans
      (norm_evenHeat_le_of_le_gauge hs (half_pos ha) h)
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hc _ hb, fun z hz => ?_⟩
  change clippedHeat s a z = _
  rw [clippedHeat, ramp, min_eq_left (show a/2 ≤ gauge z - a/2 by linarith),
    max_eq_left (half_pos ha).le, div_self (half_pos ha).ne', one_smul]

section Cutoffs

variable {D F : Point d × Point d → ℝ} {C L : ℝ}

theorem ramp_integral (x c : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∫ t in Ioo (0:ℝ) ε, if t < x then c else 0) = ε * (ramp ε x * c) := by
  have he : (fun t => if t < x then c else 0) = (Iio x).indicator (fun _ => c) := by
    funext t
    simp [indicator, mem_Iio]
  have hi : Ioo (0:ℝ) ε ∩ Iio x = Ioo 0 (min ε x) := by
    ext t
    simp only [mem_inter_iff, mem_Ioo, mem_Iio, lt_min_iff, and_assoc]
  rw [he, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    inter_comm, hi, setIntegral_const, Real.volume_real_Ioo, sub_zero, smul_eq_mul,
    ramp, ← mul_assoc, mul_div_cancel₀ _ hε.ne']

theorem ramp_estimate (P : Measure (Point d × Point d)) [IsFiniteMeasure P]
    (hD : Continuous D) (hF : Continuous F) (hC : ∀ z, ‖F z‖ ≤ C)
    {ε : ℝ} (hε : 0 < ε)
    (h : ∀ t ∈ Ioo (0:ℝ) ε, (∫ z, if t < D z then F z else 0 ∂P) ≤ L) :
    (∫ z, ramp ε (D z) * F z ∂P) ≤ L := by
  let I := Ioo (0:ℝ) ε
  let G := fun (t : ℝ) (z : Point d × Point d) => if t < D z then F z else 0
  have hm : Measurable (Function.uncurry G) :=
    Measurable.ite (measurableSet_lt measurable_fst (hD.measurable.comp measurable_snd))
      (hF.measurable.comp measurable_snd) measurable_const
  have hi : Integrable (Function.uncurry G) ((volume.restrict I).prod P) := by
    have : IsFiniteMeasure (volume.restrict I) := by unfold I; infer_instance
    refine (MemLp.of_bound (p := 1) hm.aestronglyMeasurable C ?_).integrable le_rfl
    refine Eventually.of_forall fun w => ?_
    change ‖if w.1 < D w.2 then F w.2 else 0‖ ≤ C
    split
    · exact hC _
    · rw [norm_zero]
      exact (norm_nonneg _).trans (hC w.2)
  have hu : (∫ t in I, ∫ z, G t z ∂P) ≤ ∫ _ in I, L :=
    setIntegral_mono_on hi.integral_prod_left (integrableOn_const (by unfold I; finiteness))
      measurableSet_Ioo h
  rw [integral_integral_swap hi, setIntegral_const, Real.volume_real_Ioo, sub_zero,
    max_eq_left hε.le, smul_eq_mul] at hu
  apply le_of_mul_le_mul_left _ hε
  rw [← integral_const_mul]
  exact le_trans (le_of_eq (integral_congr_ae
    (Eventually.of_forall fun z => (ramp_integral (D z) (F z) hε).symm))) hu

/-- Transfer a continuous pair test across the strict cutoff D > 0.
Averaging 0 < t < ε and then letting ε decrease to zero removes all of D = 0. -/
theorem cut_limit (hD : Continuous D) (hF : Continuous F) (hC : ∀ z, ‖F z‖ ≤ C)
    {ρ : ℕ → FiniteMeasure (Point d)} {ν : FiniteMeasure (Point d)}
    (ht : Tendsto ρ atTop (𝓝 ν)) {A : ℕ → ℝ} (hA : Tendsto A atTop (𝓝 L)) (hL : 0 ≤ L)
    {r : ℝ} (hr : 0 < r)
    (h : ∀ i, ∀ t ∈ Ioo (0:ℝ) r, (∫ z, if t < D z then F z else 0 ∂(ρ i).prod (ρ i)) ≤ A i) :
    (∫ z, if 0 < D z then F z else 0 ∂ν.prod ν) ≤ L := by
  by_cases hn : ν = 0
  · subst ν
    simpa using hL
  obtain ⟨ε,_,he,hl⟩ := exists_seq_strictAnti_tendsto' hr
  let U := fun (n : ℕ) (z : Point d × Point d) => ramp (ε n) (D z) * F z
  have hc (n : ℕ) : Continuous (U n) :=
    (((continuous_const.min hD).max continuous_const).div_const (ε n)).mul hF
  have hb (n : ℕ) (z : Point d × Point d) : ‖U n z‖ ≤ C := by
    obtain ⟨h₁,h₂⟩ := ramp_range (he n).1 (D z)
    unfold U
    rw [norm_mul, Real.norm_of_nonneg h₁]
    exact (mul_le_of_le_one_left (norm_nonneg _) h₂).trans (hC z)
  have hu (n : ℕ) : (∫ z, U n z ∂ν.prod ν) ≤ L := by
    have hleft := FiniteMeasure.tendsto_integral_of_continuous_of_norm_le C (hc n) (hb n)
      (tendsto_square ht hn)
    refine le_of_tendsto_of_tendsto hleft hA (Eventually.of_forall fun i => ?_)
    exact ramp_estimate _ hD hF hC (he n).1 fun t ht' =>
      h i t ⟨ht'.1, ht'.2.trans (he n).2⟩
  refine le_of_tendsto (tendsto_integral_of_dominated_convergence (F := U)
    (fun _ => C) (fun n => (hc n).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall (hb n)) ?_) (Eventually.of_forall hu)
  refine Eventually.of_forall fun z => tendsto_const_nhds.congr' ?_
  by_cases hz : 0 < D z
  · filter_upwards [hl.eventually (gt_mem_nhds hz)] with n hn'
    unfold U
    rw [ite_eq_left hz, ramp, min_eq_left (show ε n < D z from hn').le,
      max_eq_left (he n).1.le, div_self (he n).1.ne', one_mul]
  · filter_upwards with n
    unfold U
    rw [ite_eq_right hz, ramp, max_eq_right ((min_le_right _ _).trans (le_of_not_gt hz)),
      zero_div, zero_mul]

end Cutoffs

variable [SecondCountableTopology E]
variable {μ : Measure (Point d)} {K : Point d → E} {J : Point d →ᵇ E}
variable {f : Point d → ℝ}

omit [InnerProductSpace ℝ E] in
theorem test_mem_E [IsFiniteMeasure μ] (g : Point d →ᵇ E) : MemLp g 2 μ :=
  MemLp.of_bound g.continuous.aestronglyMeasurable ‖g‖ (Eventually.of_forall g.norm_coe_le_norm)

omit [InnerProductSpace ℝ E] in
theorem test_norm [IsFiniteMeasure μ] (g : Point d →ᵇ E) :
    N μ g.normComp = (eLpNorm g 2 μ).toReal := by
  change (eLpNorm (fun p => ‖g p‖) 2 μ).toReal = _
  rw [eLpNorm_norm g (test_mem_E g).aestronglyMeasurable]

theorem test_inner [IsFiniteMeasure μ] (g : Point d →ᵇ E)
    {u : Point d → E} (hu : MemLp u 2 μ) :
    ⟪(test_mem_E (μ := μ) g).toLp g, hu.toLp u⟫ = ∫ p, ⟪g p, u p⟫ ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(test_mem_E (μ := μ) g).coeFn_toLp, hu.coeFn_toLp] with p h₁ h₂
  rw [h₁,h₂]

/-- Density on the output side, with no loss from summing coordinate estimates. -/
theorem vector_dual [IsFiniteMeasure μ] {u : Point d → E} (hu : MemLp u 2 μ)
    {A : ℝ} (hA : 0 ≤ A)
    (h : ∀ g : Point d →ᵇ E, (∫ p, ⟪g p, u p⟫ ∂μ) ≤ A * N μ g.normComp) :
    (eLpNorm u 2 μ).toReal ≤ A := by
  let U := hu.toLp u
  have hd := BoundedContinuousFunction.toLp_denseRange E μ ℝ (by simp : (2:ℝ≥0∞) ≠ ∞)
  have hi : ⟪U,U⟫ ≤ A * ‖U‖ := by
    refine hd.induction_on (p := fun v => ⟪v,U⟫ ≤ A * ‖v‖) U
      (isClosed_le (continuous_id.inner continuous_const) (continuous_const.mul continuous_norm)) ?_
    intro g
    change ⟪(test_mem_E (μ := μ) g).toLp g, hu.toLp u⟫ ≤ A * ‖(test_mem_E (μ := μ) g).toLp g‖
    rw [test_inner g hu, Lp.norm_toLp, ← test_norm]
    exact h g
  rw [real_inner_self_eq_norm_sq] at hi
  rw [← Lp.norm_toLp u hu]
  change ‖U‖ ≤ A
  nlinarith [norm_nonneg U]

/-- A bounded continuous kernel acts on every L² input on a finite measure. -/
theorem section_integrable [IsFiniteMeasure μ] (hδ : Homogeneous δ) (J : Point d →ᵇ E)
    (hf : MemLp f 2 μ) (p : Point d) :
    Integrable (fun q => f q • J (δ p q)) μ := by
  have hc : Continuous (fun q => J (δ p q)) :=
    J.continuous.comp (hδ.continuous.comp (continuous_const.prodMk continuous_id))
  exact (hf.integrable (by norm_num)).smul_bdd ‖J‖ hc.aestronglyMeasurable
    (Eventually.of_forall fun q => J.norm_coe_le_norm _)

theorem output_mem [IsFiniteMeasure μ] (hδ : Homogeneous δ) (J : Point d →ᵇ E)
    (hf : MemLp f 2 μ) (a b : ℝ) :
    MemLp (integralOn δ μ J f (Ioo a b)) 2 μ := by
  have hm := aestronglyMeasurable_integralOn_of_stronglyMeasurable hδ.continuous.measurable
    J.continuous.stronglyMeasurable hf.aestronglyMeasurable (measurableSet_Ioo (a := a) (b := b))
  have hi := (hf.integrable (by norm_num)).norm.mul_const ‖J‖
  refine MemLp.of_bound hm (∫ q, ‖f q‖ * ‖J‖ ∂μ) (Eventually.of_forall fun p => ?_)
  unfold integralOn
  refine (norm_integral_le_of_norm_le hi.integrableOn ?_).trans
    (setIntegral_le_integral hi (Eventually.of_forall fun _ => by positivity))
  refine Eventually.of_forall fun q => ?_
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (J.norm_coe_le_norm _) (norm_nonneg _)

omit [SecondCountableTopology E] in
theorem replace_kernel (hδ : Homogeneous δ) (he : ∀ z, a < gauge z → J z = K z)
    {u v : ℝ} (hu : a ≤ u) (μ : Measure (Point d)) (f : Point d → ℝ) :
    integralOn δ μ J f (Ioo u v) = integralOn δ μ K f (Ioo u v) := by
  funext p
  apply setIntegral_congr_fun (measurableSet_gauge_mem hδ.continuous.measurable measurableSet_Ioo p)
  intro q hq
  exact congrArg (fun x => f q • x) (he _ (hu.trans_lt hq.1))

/-- Extend a scalar form estimate in the input by testing its transpose. -/
theorem extend_input [IsFiniteMeasure μ] {k : Point d × Point d → ℝ} (hk : Measurable k)
    {B A : ℝ} (hb : ∀ z, ‖k z‖ ≤ B) (hA : 0 ≤ A)
    (h : ∀ v : Point d →ᵇ ℝ, form μ k v 1 ≤ A * N μ v)
    (hf : MemLp f 2 μ) : form μ k f 1 ≤ A * N μ f := by
  have h1 : MemLp (1 : Point d → ℝ) 2 μ := memLp_const 1
  have hks := hk.comp measurable_swap
  have hbs : ∀ z, ‖(k ∘ Prod.swap) z‖ ≤ B := fun z => hb _
  have ht := op_mem hks hbs h1
  have hd : N μ (op μ (k ∘ Prod.swap) 1) ≤ A := by
    refine dual ht hA ?_
    intro v
    rw [← form_eq hks hbs h1 (test_mem v), ← form_swap]
    exact h v
  rw [form_swap, form_eq hks hbs h1 hf, ← inner_eq ht hf]
  refine (real_inner_le_norm _ _).trans ?_
  rw [Lp.norm_toLp, Lp.norm_toLp]
  exact mul_le_mul_of_nonneg_right hd ENNReal.toReal_nonneg

section Pair
omit [SecondCountableTopology E]

/-- Pair the vector kernel with a bounded continuous output test on the first factor. -/
def paired (δ : Diff d) (J g : Point d →ᵇ E) (z : Point d × Point d) : ℝ :=
  ⟪g z.1, J (δ z.1 z.2)⟫

theorem paired_cont (hδ : Homogeneous δ) (J g : Point d →ᵇ E) :
    Continuous (paired δ J g) :=
  (g.continuous.comp continuous_fst).inner (J.continuous.comp hδ.continuous)

theorem paired_bound (δ : Diff d) (J g : Point d →ᵇ E) (z : Point d × Point d) :
    ‖paired δ J g z‖ ≤ ‖g‖ * ‖J‖ :=
  (norm_inner_le_norm _ _).trans (mul_le_mul (g.norm_coe_le_norm _)
    (J.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))

def trunc (δ : Diff d) (J g : Point d →ᵇ E) (a b t : ℝ) (z : Point d × Point d) : ℝ :=
  if t < depth δ a b z then paired δ J g z else 0

theorem trunc_meas (hδ : Homogeneous δ) (J g : Point d →ᵇ E) (a b t : ℝ) :
    Measurable (trunc δ J g a b t) :=
  Measurable.ite (measurableSet_lt measurable_const (depth_cont hδ a b).measurable)
    (paired_cont hδ J g).measurable measurable_const

theorem trunc_bound (δ : Diff d) (J g : Point d →ᵇ E) (a b t : ℝ) (z : Point d × Point d) :
    ‖trunc δ J g a b t z‖ ≤ ‖g‖ * ‖J‖ := by
  unfold trunc
  split
  · exact paired_bound _ _ _ _
  · rw [norm_zero]; positivity

theorem trunc_form (μ : Measure (Point d)) (δ : Diff d) (J g : Point d →ᵇ E)
    (a b t : ℝ) (f : Point d → ℝ) :
    form μ (trunc δ J g a b t) f 1 =
    ∫ z, if t < depth δ a b z then paired δ J g z * f z.2 else 0 ∂μ.prod μ := by
  unfold form trunc
  simp [ite_mul]

end Pair

variable [CompleteSpace E]

theorem form_inner [IsFiniteMeasure μ] (hδ : Homogeneous δ) (J g : Point d →ᵇ E)
    (a b t : ℝ) (hf : MemLp f 2 μ) :
    form μ (trunc δ J g a b t) f 1 =
    ∫ p, ⟪g p, integralOn δ μ J f (Ioo (a+t) (b-t)) p⟫ ∂μ := by
  have h1 : MemLp (1 : Point d → ℝ) 2 μ := memLp_const 1
  rw [form_eq (trunc_meas hδ J g a b t) (trunc_bound δ J g a b t) hf h1]
  apply integral_congr_ae
  refine Eventually.of_forall fun p => ?_
  let S := {q | gauge (δ p q) ∈ Ioo (a+t) (b-t)}
  have hS : MeasurableSet S :=
    measurableSet_gauge_mem hδ.continuous.measurable measurableSet_Ioo p
  have hi : IntegrableOn (fun q => f q • J (δ p q)) S μ :=
    (section_integrable hδ J hf p).integrableOn
  change 1 * (∫ q, trunc δ J g a b t (p,q) * f q ∂μ) =
    ⟪g p, ∫ q in S, f q • J (δ p q) ∂μ⟫
  rw [one_mul, ← integral_inner hi (g p), ← integral_indicator hS]
  apply integral_congr_ae
  refine Eventually.of_forall fun q => ?_
  have he : t < depth δ a b (p,q) ↔ q ∈ S := by
    simp only [S, mem_ofPred_eq, depth, lt_min_iff, mem_Ioo]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  by_cases hq : q ∈ S
  · simp only [trunc, ite_eq_left (he.mpr hq), indicator_of_mem hq, real_inner_smul_right]
    exact mul_comm _ _
  · simp only [trunc, ite_eq_right (mt he.mp hq), indicator_of_notMem hq, zero_mul]

theorem shifted_test [IsFiniteMeasure μ] (hδ : Homogeneous δ)
    (he : ∀ z, a < gauge z → J z = K z)
    (hM : 0 ≤ M) (h : Annular δ μ K M) (ha : 0 < a)
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) ((b-a)/2)) (v : Point d →ᵇ ℝ) (g : Point d →ᵇ E) :
    form μ (trunc δ J g a b t) v 1 ≤ M * N μ v * N μ g.normComp := by
  have hv : MemLp v 2 μ := test_mem v
  obtain ⟨_, hu, hb⟩ := h (a+t) (b-t) (add_pos ha ht.1) (by linarith [ht.2]) v hv
  have hn := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv.eLpNorm_lt_top.ne) hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] at hn
  rw [form_inner hδ J g a b t hv, replace_kernel hδ he (le_add_of_nonneg_right ht.1.le),
    ← test_inner g hu, test_norm]
  refine (real_inner_le_norm _ _).trans ?_
  rw [Lp.norm_toLp, Lp.norm_toLp, mul_comm]
  exact mul_le_mul_of_nonneg_right hn ENNReal.toReal_nonneg

theorem limit_test (hδ : Homogeneous δ) (he : ∀ z, a < gauge z → J z = K z)
    (hM : 0 ≤ M) (ha : 0 < a) (hab : a < b)
    {ρ : ℕ → FiniteMeasure (Point d)} {ν : FiniteMeasure (Point d)}
    (ht : Tendsto ρ atTop (𝓝 ν)) (h : ∀ i, Annular δ (ρ i) K M)
    (v : Point d →ᵇ ℝ) (g : Point d →ᵇ E) :
    form ν (trunc δ J g a b 0) v 1 ≤ M * N ν v * N ν g.normComp := by
  let F := fun z : Point d × Point d => paired δ J g z * v z.2
  have hc : Continuous F := (paired_cont hδ J g).mul (v.continuous.comp continuous_snd)
  have hb (z : Point d × Point d) : ‖F z‖ ≤ ‖g‖ * ‖J‖ * ‖v‖ := by
    rw [show F z = paired δ J g z * v z.2 from rfl, norm_mul]
    exact mul_le_mul (paired_bound δ J g z) (v.norm_coe_le_norm _) (norm_nonneg _) (by positivity)
  have hright := (tendsto_const_nhds (x := M) |>.mul (tendsto_N ht v)).mul
    (tendsto_N ht g.normComp)
  rw [trunc_form]
  refine cut_limit (depth_cont hδ a b) hc hb ht hright
    (mul_nonneg (mul_nonneg hM ENNReal.toReal_nonneg) ENNReal.toReal_nonneg)
    (show 0 < (b-a)/2 by linarith) ?_
  intro i t ht'
  have hi := shifted_test hδ he hM (h i) ha ht' v g
  rw [trunc_form] at hi
  exact hi

end EvenLimit

open EvenLimit

/-- A uniform annular bound for a real Hilbert-space-valued kernel passes
to weak limits of finite measures, provided it has bounded continuous
extensions from the exteriors of the inner balls. -/
theorem annular_of_tendsto_of_extension [CompleteSpace E] [SecondCountableTopology E]
    {K : Point d → E} (hδ : Homogeneous δ) (hK : HasExteriorExtension K) (hM : 0 ≤ M)
    {ρ : ℕ → FiniteMeasure (Point d)} {ν : FiniteMeasure (Point d)}
    (ht : Tendsto ρ atTop (𝓝 ν)) (h : ∀ i, Annular δ (ρ i) K M) :
    Annular δ ν K M := by
  intro a b ha hab f hf
  obtain ⟨J,he⟩ := hK a ha
  have hu := output_mem hδ J hf a b
  refine ⟨Eventually.of_forall fun p => ?_, ?_⟩
  · refine (section_integrable hδ J hf p).integrableOn.congr_fun ?_
      (measurableSet_gauge_mem hδ.continuous.measurable measurableSet_Ioo p)
    intro q hq
    exact congrArg (fun x => f q • x) (he _ hq.1)
  rw [← replace_kernel hδ he (le_refl a)]
  refine ⟨hu, (ENNReal.toReal_le_toReal hu.eLpNorm_lt_top.ne
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_lt_top.ne)).mp ?_⟩
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM]
  refine vector_dual hu (mul_nonneg hM ENNReal.toReal_nonneg) ?_
  intro g
  have heq := form_inner hδ J g a b 0 hf
  rw [add_zero, sub_zero] at heq
  rw [← heq, mul_right_comm M]
  refine extend_input (trunc_meas hδ J g a b 0) (trunc_bound δ J g a b 0)
    (mul_nonneg hM ENNReal.toReal_nonneg) ?_ hf
  intro v
  rw [mul_right_comm M]
  exact limit_test hδ he hM ha hab ht h v g

/-- Weak closure for the full even heat kernel, preserving the vector bound. -/
theorem evenHeat_annular_of_tendsto (hs : 0 < s) (hM : 0 ≤ M)
    {ρ : ℕ → FiniteMeasure (Point d)} {ν : FiniteMeasure (Point d)}
    (ht : Tendsto ρ atTop (𝓝 ν)) (h : ∀ i, Annular (par : Diff d) (ρ i) (evenHeat s) M) :
    Annular (par : Diff d) ν (evenHeat s) M :=
  annular_of_tendsto_of_extension par_homogeneous (heat_extension hs) hM ht h

/-- The estimate for a single coordinate needs only the corresponding
coordinate hypothesis on the approximants. -/
theorem evenHeat_coord_annular_of_tendsto (hs : 0 < s) (hM : 0 ≤ M) (j : Fin d)
    {ρ : ℕ → FiniteMeasure (Point d)} {ν : FiniteMeasure (Point d)}
    (ht : Tendsto ρ atTop (𝓝 ν))
    (h : ∀ i, Annular par (ρ i) (fun z => evenHeat s z j) M) :
    Annular par ν (fun z => evenHeat s z j) M := by
  refine annular_of_tendsto_of_extension par_homogeneous ?_ hM ht h
  intro a ha
  obtain ⟨J,he⟩ := heat_extension (d := d) hs a ha
  have hc : Continuous (fun z => J z j) :=
    (EuclideanSpace.proj j : StrongDual ℝ (Space d)).continuous.comp J.continuous
  have hb (z : Point d) : ‖J z j‖ ≤ ‖J‖ :=
    (PiLp.norm_apply_le (J z) j).trans (J.norm_coe_le_norm z)
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup _ hc _ hb, fun z hz => ?_⟩
  exact congrArg (fun x : Space d => x j) (he z hz)

end Parabolic
