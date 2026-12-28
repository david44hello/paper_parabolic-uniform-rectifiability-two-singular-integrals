-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Growth
public import Parabolic.Symmetrize

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace Parabolic
namespace LimitKernel

variable {d : ℕ} {δ : Diff d} {s a b M : ℝ}

/-- Continuous extension from the exterior of the inner ball. -/
def capped (s a : ℝ) (z : Point d) : ℝ :=
  (max a (gauge z)) ^ (-s) * (1 - 8*s*z.2^2 / (max a (gauge z))^4)

theorem continuous_capped (s : ℝ) (ha : 0 < a) :
    Continuous (capped s a : Point d → ℝ) := by
  have h : Continuous (fun z : Point d => max a (gauge z)) :=
    continuous_const.max continuous_gauge
  have hn (z : Point d) : max a (gauge z) ≠ 0 := (ha.trans_le (le_max_left _ _)).ne'
  exact (h.rpow_const (fun z => Or.inl (hn z))).mul
    (continuous_const.sub ((continuous_const.mul (continuous_snd.pow 2)).div
      (h.pow 4) (fun z => pow_ne_zero _ (hn z))))

theorem capped_bound (hs : 0 < s) (ha : 0 < a) (z : Point d) :
    ‖capped s a z‖ ≤ (1+s/2)*a^(-s) := by
  let r := max a (gauge z)
  have hr : a ≤ r := le_max_left _ _
  have hp := ha.trans_le hr
  have h4 := pow_le_pow_left₀ (gauge_nonneg z) (show gauge z ≤ r from le_max_right _ _) 4
  rw [gauge_fourth] at h4
  have hu : 8*s*z.2^2 / r^4 ≤ s/2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h4 hs.le, show 0 ≤ s*‖z.1‖^4 by positivity]
  have hl : 0 ≤ 8*s*z.2^2 / r^4 := by positivity
  have h : |1 - 8*s*z.2^2 / r^4| ≤ 1+s/2 := by rw [abs_le]; constructor <;> linarith
  change ‖r^(-s) * (1 - 8*s*z.2^2 / r^4)‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hp.le _), mul_comm]
  exact mul_le_mul h (Real.rpow_le_rpow_of_nonpos ha hr (by linarith))
    (Real.rpow_nonneg hp.le _) (by positivity)

variable {μ : Measure (Point d)}

/-- Real L² norm for passage to the limit. -/
def N (μ : Measure (Point d)) (f : Point d → ℝ) := (eLpNorm f 2 μ).toReal

theorem norm_eq {f : Point d → ℝ} (hf : MemLp f 2 μ) :
    N μ f = Real.sqrt (∫ x, (f x)^2 ∂μ) := by
  have h := congrArg ENNReal.toReal (eLpNorm_two_sq_eq_ofReal_integral hf)
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)] at h
  rw [← h, Real.sqrt_sq ENNReal.toReal_nonneg]
  rfl

theorem inner_eq {f g : Point d → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    ⟪hf.toLp f, hg.toLp g⟫ = ∫ x, g x * f x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h₁ h₂
  rw [h₁, h₂, Real.inner_apply, mul_comm]

theorem test_mem [IsFiniteMeasure μ] (g : Point d →ᵇ ℝ) : MemLp g 2 μ :=
  MemLp.of_bound g.continuous.aestronglyMeasurable ‖g‖ (Eventually.of_forall g.norm_coe_le_norm)

theorem dual [IsFiniteMeasure μ] {u : Point d → ℝ} (hu : MemLp u 2 μ) {A : ℝ}
    (hA : 0 ≤ A)
    (h : ∀ g : Point d →ᵇ ℝ, (∫ x, g x * u x ∂μ) ≤ A * N μ g) :
    N μ u ≤ A := by
  let U := hu.toLp u
  have hd := BoundedContinuousFunction.toLp_denseRange ℝ μ ℝ (by simp : (2:ℝ≥0∞) ≠ ∞)
  have hi : ⟪U,U⟫ ≤ A * ‖U‖ := by
    refine hd.induction_on (p := fun v => ⟪U,v⟫ ≤ A * ‖v‖) U
      (isClosed_le (continuous_const.inner continuous_id) (continuous_const.mul continuous_norm)) ?_
    intro g
    have hg : MemLp g 2 μ := test_mem g
    change ⟪hu.toLp u, hg.toLp g⟫ ≤ A * ‖hg.toLp g‖
    rw [inner_eq hu hg, Lp.norm_toLp]
    exact h g
  rw [real_inner_self_eq_norm_sq] at hi
  change (eLpNorm u 2 μ).toReal ≤ A
  rw [← Lp.norm_toLp u hu]
  change ‖U‖ ≤ A
  nlinarith [norm_nonneg U]

/-- Bilinear pairing for a bounded measurable kernel on the product. -/
def form (μ : Measure (Point d)) (k : Point d × Point d → ℝ) (f g : Point d → ℝ) :=
  ∫ z, k z * (g z.1 * f z.2) ∂μ.prod μ

def op (μ : Measure (Point d)) (k : Point d × Point d → ℝ) (f : Point d → ℝ)
    (p : Point d) := ∫ q, k (p,q) * f q ∂μ

section Finite
variable [IsFiniteMeasure μ] {k : Point d × Point d → ℝ} {B : ℝ} {f g : Point d → ℝ}

theorem op_mem (hk : Measurable k) (hb : ∀ z, ‖k z‖ ≤ B) (hf : MemLp f 2 μ) :
    MemLp (op μ k f) 2 μ := by
  have hi : Integrable f μ := hf.integrable (by norm_num)
  have hm : AEStronglyMeasurable (fun z => k z * f z.2) (μ.prod μ) :=
    hk.aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd
  refine MemLp.of_bound hm.integral_prod_right' (∫ q, B * ‖f q‖ ∂μ) ?_
  exact Eventually.of_forall fun p =>
    norm_integral_le_of_norm_le (hi.norm.const_mul B)
      (Eventually.of_forall fun q => by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb (p,q)) (norm_nonneg _))

theorem form_eq (hk : Measurable k) (hb : ∀ z, ‖k z‖ ≤ B)
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    form μ k f g = ∫ p, g p * op μ k f p ∂μ := by
  have hi := ((hg.integrable (by norm_num)).mul_prod (hf.integrable (by norm_num))).bdd_mul
    hk.aestronglyMeasurable (Eventually.of_forall hb)
  rw [form, integral_prod _ hi]
  apply integral_congr_ae
  refine Eventually.of_forall fun p => ?_
  change (∫ q, k (p,q) * (g p * f q) ∂μ) = g p * ∫ q, k (p,q) * f q ∂μ
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun q => by dsimp; ring)

theorem form_swap (k : Point d × Point d → ℝ) (f g : Point d → ℝ) :
    form μ k f g = form μ (k ∘ Prod.swap) g f := by
  unfold form
  rw [← integral_prod_swap]
  simp only [Function.comp_apply, Prod.fst_swap, Prod.snd_swap, mul_comm]

theorem op_bound (hk : Measurable k) (hb : ∀ z, ‖k z‖ ≤ B) (hM : 0 ≤ M)
    (h : ∀ f g : Point d →ᵇ ℝ, form μ k f g ≤ M * N μ f * N μ g)
    (hf : MemLp f 2 μ) : N μ (op μ k f) ≤ M * N μ f := by
  refine dual (op_mem hk hb hf) (mul_nonneg hM ENNReal.toReal_nonneg) ?_
  intro g
  have hg : MemLp g 2 μ := test_mem g
  have hks := hk.comp measurable_swap
  have hbs : ∀ z, ‖(k ∘ Prod.swap) z‖ ≤ B := fun z => hb _
  have ht := op_mem hks hbs hg
  have hdual : N μ (op μ (k ∘ Prod.swap) g) ≤ M * N μ g := by
    refine dual ht (mul_nonneg hM ENNReal.toReal_nonneg) ?_
    intro v
    rw [← form_eq hks hbs hg (test_mem v), ← form_swap, mul_right_comm]
    exact h v g
  rw [← form_eq hk hb hf hg, form_swap, form_eq hks hbs hg hf, ← inner_eq ht hf]
  refine (real_inner_le_norm _ _).trans ?_
  rw [Lp.norm_toLp, Lp.norm_toLp, mul_right_comm M]
  exact mul_le_mul_of_nonneg_right hdual ENNReal.toReal_nonneg

end Finite

/-- Depth inside an open annulus. Zero on either boundary. -/
def depth (δ : Diff d) (a b : ℝ) (z : Point d × Point d) : ℝ :=
  min (gauge (δ z.1 z.2) - a) (b - gauge (δ z.1 z.2))

theorem depth_cont (hδ : Homogeneous δ) (a b : ℝ) : Continuous (depth δ a b) := by
  have h := continuous_gauge.comp hδ.continuous
  exact (h.sub continuous_const).min (continuous_const.sub h)

def hard (δ : Diff d) (s a b t : ℝ) : Point d × Point d → ℝ :=
  {z | t < depth δ a b z}.indicator (capped s a ∘ Function.uncurry δ)

theorem hard_meas (hδ : Homogeneous δ) (s : ℝ) (ha : 0 < a) (b t : ℝ) :
    Measurable (hard δ s a b t) :=
  ((continuous_capped s ha).comp hδ.continuous).measurable.indicator
    (measurableSet_lt measurable_const (depth_cont hδ a b).measurable)

theorem hard_bound (δ : Diff d) (hs : 0 < s) (ha : 0 < a) (b t : ℝ)
    (z : Point d × Point d) : ‖hard δ s a b t z‖ ≤ (1+s/2)*a^(-s) := by
  unfold hard
  by_cases h : t < depth δ a b z
  · rw [indicator_of_mem (show z ∈ {z | t < depth δ a b z} from h)]
    exact capped_bound hs ha _
  · rw [indicator_of_notMem (show z ∉ {z | t < depth δ a b z} from h), norm_zero]
    positivity

theorem hard_section (δ : Diff d) (s a b : ℝ) {t : ℝ} (ht : 0 ≤ t)
    (p : Point d) (f : Point d → ℝ) :
    (fun q => hard δ s a b t (p,q) * f q) =
    {q | gauge (δ p q) ∈ Ioo (a+t) (b-t)}.indicator (fun q => f q • scalar s (δ p q)) := by
  funext q
  have he : (p,q) ∈ {z | t < depth δ a b z} ↔
      q ∈ {q | gauge (δ p q) ∈ Ioo (a+t) (b-t)} := by
    simp only [mem_ofPred_eq, depth, lt_min_iff, mem_Ioo]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  unfold hard
  by_cases h : (p,q) ∈ {z | t < depth δ a b z}
  · have hl : a+t < gauge (δ p q) := (he.mp h).1
    rw [indicator_of_mem h, indicator_of_mem (he.mp h)]
    simp only [Function.comp_apply, Function.uncurry_apply_pair, capped, scalar,
      max_eq_right (show a ≤ gauge (δ p q) by linarith), smul_eq_mul, mul_comm]
  · rw [indicator_of_notMem h, indicator_of_notMem (mt he.mpr h), zero_mul]

theorem op_hard (μ : Measure (Point d)) (hδ : Homogeneous δ) (s a b : ℝ)
    {t : ℝ} (ht : 0 ≤ t) (f : Point d → ℝ) :
    op μ (hard δ s a b t) f = integralOn δ μ (scalar s) f (Ioo (a+t) (b-t)) := by
  funext p
  unfold op integralOn
  rw [hard_section δ s a b ht p f, integral_indicator
    (measurableSet_gauge_mem hδ.continuous.measurable measurableSet_Ioo p)]

/-- The annular estimate against any two real L² functions. -/
theorem pairing (h : Annular δ μ (scalar s) M) (hM : 0 ≤ M)
    (ha : 0 < a) (hab : a < b) {f g : Point d → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ p, g p * integralOn δ μ (scalar s) f (Ioo a b) p ∂μ) ≤ M * N μ f * N μ g := by
  obtain ⟨_,hu,hb⟩ := h a b ha hab f hf
  have hn := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_lt_top.ne) hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] at hn
  rw [← inner_eq hu hg]
  refine (real_inner_le_norm _ _).trans ?_
  rw [Lp.norm_toLp, Lp.norm_toLp]
  exact mul_le_mul_of_nonneg_right hn ENNReal.toReal_nonneg

/-- Testing on bounded continuous functions suffices on a finite measure. -/
theorem of_tests [IsFiniteMeasure μ] (hδ : Homogeneous δ) (hs : 0 < s) (hM : 0 ≤ M)
    (h : ∀ a b : ℝ, 0 < a → a < b → ∀ f g : Point d →ᵇ ℝ,
      (∫ p, g p * integralOn δ μ (scalar s) f (Ioo a b) p ∂μ) ≤ M * N μ f * N μ g) :
    Annular δ μ (scalar s) M := by
  intro a b ha hab f hf
  have hm := hard_meas hδ s ha b 0
  have hb := hard_bound δ hs ha b 0
  have he (v : Point d → ℝ) : op μ (hard δ s a b 0) v =
      integralOn δ μ (scalar s) v (Ioo a b) := by
    simpa using op_hard μ hδ s a b (le_refl 0) v
  have hu := op_mem hm hb hf
  refine ⟨Eventually.of_forall fun p => ?_, he f ▸ hu, ?_⟩
  · have hi := (hf.integrable (by norm_num)).bdd_mul
      (hm.comp measurable_prodMk_left).aestronglyMeasurable
      (Eventually.of_forall fun q => hb (p,q))
    change Integrable (fun q => hard δ s a b 0 (p,q) * f q) μ at hi
    rw [hard_section δ s a b (le_refl 0) p f, add_zero, sub_zero,
      integrable_indicator_iff (measurableSet_gauge_mem hδ.continuous.measurable
        measurableSet_Ioo p)] at hi
    exact hi
  · rw [← he f]
    apply (ENNReal.toReal_le_toReal hu.eLpNorm_lt_top.ne
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_lt_top.ne)).mp
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM]
    refine op_bound hm hb hM ?_ hf
    intro v g
    rw [form_eq hm hb (test_mem v) (test_mem g), he]
    exact h a b ha hab v g

theorem form_majorant {k : Point d × Point d → ℝ} {B : ℝ} (hb : ∀ z, ‖k z‖ ≤ B)
    (f g : Point d →ᵇ ℝ) (z : Point d × Point d) :
    ‖k z * (g z.1 * f z.2)‖ ≤ B * (‖g‖ * ‖f‖) := by
  rw [norm_mul, norm_mul]
  exact mul_le_mul (hb z)
    (mul_le_mul (g.norm_coe_le_norm _) (f.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _))
    (by positivity) ((norm_nonneg _).trans (hb z))

section Weak
variable {ρ : ℕ → FiniteMeasure (Point d)} {ν : FiniteMeasure (Point d)}

theorem tendsto_N (ht : Tendsto ρ atTop (𝓝 ν)) (f : Point d →ᵇ ℝ) :
    Tendsto (fun i => N (ρ i) f) atTop (𝓝 (N ν f)) := by
  simp_rw [norm_eq (test_mem f)]
  exact (FiniteMeasure.tendsto_integral_of_continuous_of_norm_le (‖f‖^2)
    (f.continuous.pow 2) (fun x => by
      rw [Pi.pow_apply, norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm x) _) ht).sqrt

/-- Product convergence, by retaining the masses and normalizing the measures. -/
theorem tendsto_square (ht : Tendsto ρ atTop (𝓝 ν)) (hn : ν ≠ 0) :
    Tendsto (fun i => (ρ i).prod (ρ i)) atTop (𝓝 (ν.prod ν)) := by
  have he (σ : FiniteMeasure (Point d)) :
      σ.prod σ = σ.mass • σ.mass • (σ.normalize.prod σ.normalize).toFiniteMeasure := by
    apply Subtype.ext
    change (σ.prod σ).toMeasure = (σ.mass • σ.mass •
      (σ.normalize.prod σ.normalize).toFiniteMeasure).toMeasure
    rw [FiniteMeasure.toMeasure_prod, FiniteMeasure.toMeasure_smul, FiniteMeasure.toMeasure_smul]
    nth_rw 1 2 [σ.self_eq_mass_smul_normalize]
    rw [FiniteMeasure.toMeasure_smul, Measure.prod_smul_left, Measure.prod_smul_right]
    rfl
  have hn' := ν.tendsto_normalize_of_tendsto ht hn
  have hp := (ProbabilityMeasure.continuous_prod.tendsto (ν.normalize, ν.normalize)).comp
    (hn'.prodMk_nhds hn')
  have hm := ht.mass
  simp_rw [he]
  exact hm.smul (hm.smul ((ProbabilityMeasure.toFiniteMeasure_continuous.tendsto _).comp hp))

theorem tendsto_form (ht : Tendsto ρ atTop (𝓝 ν)) (hn : ν ≠ 0)
    {k : Point d × Point d → ℝ} (hk : Continuous k) {B : ℝ} (hb : ∀ z, ‖k z‖ ≤ B)
    (f g : Point d →ᵇ ℝ) :
    Tendsto (fun i => form (ρ i) k f g) atTop (𝓝 (form ν k f g)) := by
  refine FiniteMeasure.tendsto_integral_of_continuous_of_norm_le (B * (‖g‖ * ‖f‖))
    (hk.mul ((g.continuous.comp continuous_fst).mul (f.continuous.comp continuous_snd)))
    ?_ (tendsto_square ht hn)
  exact form_majorant hb f g

end Weak

/-- Linear ramp from 0 to 1 over an interval of length ε. -/
def ramp (ε x : ℝ) : ℝ := max (min ε x) 0 / ε

theorem ramp_range {ε : ℝ} (hε : 0 < ε) (x : ℝ) : ramp ε x ∈ Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (le_max_right _ _) hε.le, (div_le_one hε).mpr ?_⟩
  exact max_le (min_le_left _ _) hε.le

def soft (δ : Diff d) (s a b ε : ℝ) (z : Point d × Point d) : ℝ :=
  ramp ε (depth δ a b z) * capped s a (δ z.1 z.2)

theorem soft_cont (hδ : Homogeneous δ) (s : ℝ) (ha : 0 < a) (b ε : ℝ) :
    Continuous (soft δ s a b ε) :=
  ((((continuous_const.min (depth_cont hδ a b)).max continuous_const).div_const ε)).mul
    ((continuous_capped s ha).comp hδ.continuous)

theorem soft_bound (δ : Diff d) (hs : 0 < s) (ha : 0 < a) (b : ℝ)
    {ε : ℝ} (hε : 0 < ε) (z : Point d × Point d) :
    ‖soft δ s a b ε z‖ ≤ (1+s/2)*a^(-s) := by
  obtain ⟨hl,hu⟩ := ramp_range hε (depth δ a b z)
  rw [soft, norm_mul, Real.norm_of_nonneg hl]
  exact (mul_le_of_le_one_left (norm_nonneg _) hu).trans (capped_bound hs ha _)

/-- Average of inward shifts, with strict inequalities at both ends. -/
theorem integral_hard (δ : Diff d) (s a b : ℝ) {ε : ℝ} (hε : 0 < ε)
    (z : Point d × Point d) :
    (∫ t in Ioo (0:ℝ) ε, hard δ s a b t z) = ε * soft δ s a b ε z := by
  let x := depth δ a b z
  let c := capped s a (δ z.1 z.2)
  have he : (fun t => hard δ s a b t z) = (Iio x).indicator (fun _ => c) := by
    funext t
    by_cases h : t < x
    · exact (indicator_of_mem (show z ∈ {z | t < depth δ a b z} from h) _).trans
        (indicator_of_mem (show t ∈ Iio x from h) (fun _ => c)).symm
    · exact (indicator_of_notMem (show z ∉ {z | t < depth δ a b z} from h) _).trans
        (indicator_of_notMem (show t ∉ Iio x from h) (fun _ => c)).symm
  have hi : Ioo (0:ℝ) ε ∩ Iio x = Ioo 0 (min ε x) := by
    ext t
    simp only [mem_inter_iff, mem_Ioo, mem_Iio, lt_min_iff, and_assoc]
  rw [he, integral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
    inter_comm, hi, setIntegral_const, Real.volume_real_Ioo, sub_zero, smul_eq_mul]
  change _ = ε * (max (min ε x) 0 / ε * c)
  rw [← mul_assoc, mul_div_cancel₀ _ hε.ne']

/-- Fubini turns the estimate for every sharp truncation into the same
estimate for the linear ramp, without any bound on the mass of thin shells. -/
theorem soft_test [IsFiniteMeasure μ] (hδ : Homogeneous δ) (hs : 0 < s)
    (hM : 0 ≤ M) (h : Annular δ μ (scalar s) M) (ha : 0 < a)
    {ε : ℝ} (hε : 0 < ε) (hgap : ε < (b-a)/2) (f g : Point d →ᵇ ℝ) :
    form μ (soft δ s a b ε) f g ≤ M * N μ f * N μ g := by
  let I := Ioo (0:ℝ) ε
  let P := μ.prod μ
  let F := fun (t : ℝ) (z : Point d × Point d) => hard δ s a b t z * (g z.1 * f z.2)
  let A := M * N μ f * N μ g
  have hm : Measurable (Function.uncurry F) := by
    have hk : Measurable (fun w : ℝ × Point d × Point d => hard δ s a b w.1 w.2) := by
      let S := {w : ℝ × Point d × Point d | w.1 < depth δ a b w.2}
      have hS : MeasurableSet S := measurableSet_lt measurable_fst
        ((depth_cont hδ a b).measurable.comp measurable_snd)
      have he : (fun w : ℝ × Point d × Point d => hard δ s a b w.1 w.2) =
          S.indicator ((capped s a ∘ Function.uncurry δ) ∘ Prod.snd) := by
        funext w
        by_cases hw : w ∈ S
        · rw [indicator_of_mem hw, hard, indicator_of_mem
            (show w.2 ∈ {z | w.1 < depth δ a b z} from hw)]
          rfl
        · rw [indicator_of_notMem hw, hard, indicator_of_notMem
            (show w.2 ∉ {z | w.1 < depth δ a b z} from hw)]
      rw [he]
      exact (((continuous_capped s ha).comp hδ.continuous).comp continuous_snd).measurable.indicator hS
    exact hk.mul ((g.continuous.measurable.comp measurable_snd.fst).mul
      (f.continuous.measurable.comp measurable_snd.snd))
  have hi : Integrable (Function.uncurry F) ((volume.restrict I).prod P) := by
    have : IsFiniteMeasure (volume.restrict I) := by unfold I; infer_instance
    exact (MemLp.of_bound (p := 1) hm.aestronglyMeasurable
      ((1+s/2)*a^(-s) * (‖g‖ * ‖f‖))
      (Eventually.of_forall fun w => form_majorant (hard_bound δ hs ha b w.1) f g w.2)).integrable
        le_rfl
  have htest (t : ℝ) (ht : t ∈ I) : (∫ z, F t z ∂P) ≤ A := by
    change form μ (hard δ s a b t) f g ≤ _
    rw [form_eq (hard_meas hδ s ha b t) (hard_bound δ hs ha b t)
      (test_mem f) (test_mem g), op_hard μ hδ s a b ht.1.le]
    exact pairing h hM (add_pos ha ht.1) (by linarith [ht.2]) (test_mem f) (test_mem g)
  have hu : (∫ t in I, ∫ z, F t z ∂P) ≤ ∫ _ in I, A :=
    setIntegral_mono_on hi.integral_prod_left (integrableOn_const (by unfold I; finiteness))
      measurableSet_Ioo htest
  rw [integral_integral_swap hi, setIntegral_const, Real.volume_real_Ioo, sub_zero,
    max_eq_left hε.le, smul_eq_mul] at hu
  apply le_of_mul_le_mul_left _ hε
  refine le_trans (le_of_eq ?_) hu
  unfold form
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  change ε * (soft δ s a b ε z * (g z.1 * f z.2)) =
    ∫ t in Ioo (0:ℝ) ε, hard δ s a b t z * (g z.1 * f z.2)
  rw [integral_mul_const, integral_hard δ s a b hε, mul_assoc]

theorem tendsto_hard [IsFiniteMeasure μ] (hδ : Homogeneous δ) (hs : 0 < s)
    (ha : 0 < a) (b : ℝ) (f g : Point d →ᵇ ℝ)
    {ε : ℕ → ℝ} (hp : ∀ n, 0 < ε n) (ht : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n => form μ (soft δ s a b (ε n)) f g) atTop
      (𝓝 (form μ (hard δ s a b 0) f g)) := by
  unfold form
  refine tendsto_integral_of_dominated_convergence
    (fun _ => (1+s/2)*a^(-s) * (‖g‖ * ‖f‖)) ?_ (integrable_const _) ?_ ?_
  · intro n
    exact ((soft_cont hδ s ha b (ε n)).mul ((g.continuous.comp continuous_fst).mul
      (f.continuous.comp continuous_snd))).aestronglyMeasurable
  · exact fun n => Eventually.of_forall (form_majorant (soft_bound δ hs ha b (hp n)) f g)
  · refine Eventually.of_forall fun z => tendsto_const_nhds.congr' ?_
    by_cases h : 0 < depth δ a b z
    · filter_upwards [ht.eventually (gt_mem_nhds h)] with n hn
      rw [hard, indicator_of_mem (show z ∈ {z | 0 < depth δ a b z} from h),
        soft, ramp, min_eq_left (show ε n < depth δ a b z from hn).le,
        max_eq_left (hp n).le, div_self (hp n).ne', one_mul]
      rfl
    · filter_upwards with n
      rw [hard, indicator_of_notMem (show z ∉ {z | 0 < depth δ a b z} from h),
        soft, ramp, max_eq_right ((min_le_right _ _).trans (le_of_not_gt h)),
        zero_div, zero_mul, zero_mul, zero_mul]

end LimitKernel

open LimitKernel
variable {d : ℕ} {δ : Diff d} {s M : ℝ}

/-- The scalar annular bound passes to weak limits of finite measures with the same
constant. Averaging inward shifts produces continuous bounded kernels on the product.
Their pointwise limit excludes both boundary spheres, even when they have positive mass.
No uniform support condition is needed. -/
theorem scalar_annular_of_tendsto (hδ : Homogeneous δ) (hs : 0 < s) (hM : 0 ≤ M)
    {ρ : ℕ → FiniteMeasure (Point d)} {ν : FiniteMeasure (Point d)}
    (ht : Tendsto ρ atTop (𝓝 ν)) (h : ∀ i, Annular δ (ρ i) (scalar s) M) :
    Annular δ ν (scalar s) M := by
  apply of_tests hδ hs hM
  intro a b ha hab f g
  by_cases hn : ν = 0
  · subst ν
    simp [N]
  obtain ⟨ε,_,he,hl⟩ := exists_seq_strictAnti_tendsto' (show 0 < (b-a)/2 by linarith)
  have hu (n : ℕ) : form ν (soft δ s a b (ε n)) f g ≤ M * N ν f * N ν g := by
    have hleft := tendsto_form ht hn (soft_cont hδ s ha b (ε n))
      (soft_bound δ hs ha b (he n).1) f g
    have hright := (tendsto_const_nhds (x := M) |>.mul (tendsto_N ht f)).mul (tendsto_N ht g)
    exact le_of_tendsto_of_tendsto hleft hright (Eventually.of_forall fun i =>
      soft_test hδ hs hM (h i) ha (he n).1 (he n).2 f g)
  have hh := le_of_tendsto (tendsto_hard (μ := ν) hδ hs ha b f g (fun n => (he n).1) hl)
    (Eventually.of_forall hu)
  rw [form_eq (hard_meas hδ s ha b 0) (hard_bound δ hs ha b 0)
    (test_mem f) (test_mem g), op_hard ν hδ s a b (le_refl 0), add_zero, sub_zero] at hh
  exact hh

end Parabolic
