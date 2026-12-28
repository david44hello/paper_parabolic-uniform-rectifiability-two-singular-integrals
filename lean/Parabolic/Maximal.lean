-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Definitions

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
noncomputable section
namespace Parabolic
variable {d : ℕ}

/-- The parabolic gauge is continuous. -/
theorem continuous_gauge : Continuous (gauge : Point d → ℝ) :=
  Real.continuous_sqrt.comp <| Real.continuous_sqrt.comp <|
    (continuous_fst.norm.pow 4).add (continuous_const.mul (continuous_snd.pow 2))

/-- The parabolic gauge is Borel measurable. -/
theorem measurable_gauge : Measurable (gauge : Point d → ℝ) :=
  continuous_gauge.measurable

/-- Each radial section `{q | gauge (δ p q) ∈ I}` is measurable for measurable `δ` and `I`. -/
theorem measurableSet_gauge_mem {δ : Diff d} (hδ : Measurable (Function.uncurry δ))
    {I : Set ℝ} (hI : MeasurableSet I) (p : Point d) :
    MeasurableSet {q | gauge (δ p q) ∈ I} :=
  hI.preimage (measurable_gauge.comp (hδ.comp measurable_prodMk_left))

/-- Joint measurability implies strong a.e. measurability of the truncated integral on any
measurable radial set `I`, for strongly measurable kernels and `σ`-finite `μ`. -/
theorem aestronglyMeasurable_integralOn_of_stronglyMeasurable
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {δ : Diff d} {μ : Measure (Point d)} [SigmaFinite μ] {K : Point d → F}
    {f : Point d → ℝ} {I : Set ℝ}
    (hδ : Measurable (Function.uncurry δ)) (hK : StronglyMeasurable K)
    (hf : AEStronglyMeasurable f μ) (hI : MeasurableSet I) :
    AEStronglyMeasurable (integralOn δ μ K f I) μ := by
  let S : Set (Point d × Point d) := {z | gauge (δ z.1 z.2) ∈ I}
  have hS : MeasurableSet S := hI.preimage (measurable_gauge.comp hδ)
  have hKδ : StronglyMeasurable (fun z : Point d × Point d => K (δ z.1 z.2)) :=
    hK.comp_measurable hδ
  have hprod : AEStronglyMeasurable
      (fun z : Point d × Point d => S.indicator (fun w => f w.2 • K (δ w.1 w.2)) z)
      (μ.prod μ) :=
    (hf.comp_snd.smul hKδ.aestronglyMeasurable).indicator hS
  have heq : integralOn δ μ K f I =
      fun p => ∫ q, S.indicator (fun w => f w.2 • K (δ w.1 w.2)) (p, q) ∂μ := by
    ext p
    rw [integralOn, ← integral_indicator (measurableSet_gauge_mem hδ hI p)]
    congr 1
  rw [heq]
  exact hprod.integral_prod_right'

/-- Joint measurability implies strong a.e. measurability of the truncated integral on any
measurable radial set `I`, for measurable kernels into a finite-dimensional real normed space. -/
theorem aestronglyMeasurable_integralOn
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [OpensMeasurableSpace F]
    {δ : Diff d} {μ : Measure (Point d)} [SigmaFinite μ] {K : Point d → F}
    {f : Point d → ℝ} {I : Set ℝ}
    (hδ : Measurable (Function.uncurry δ)) (hK : Measurable K)
    (hf : AEStronglyMeasurable f μ) (hI : MeasurableSet I) :
    AEStronglyMeasurable (integralOn δ μ K f I) μ :=
  aestronglyMeasurable_integralOn_of_stronglyMeasurable hδ hK.stronglyMeasurable hf hI

/-- A.e. integrability on a radial set passes to radial subsets. -/
theorem Converges.mono
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {δ : Diff d} {μ : Measure (Point d)} {K : Point d → F}
    {f : Point d → ℝ} {I J : Set ℝ}
    (h : Converges δ μ K f J) (hIJ : I ⊆ J) :
    Converges δ μ K f I := by
  filter_upwards [h] with p hp
  exact hp.mono_set fun _ hq => hIJ hq

/-- On the half-open annulus `Ioc a c`, the integral equals the difference of the lower
truncations at `a` and `c` whenever the tail at `a` is integrable. -/
theorem integralOn_Ioc_eq_sub
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {δ : Diff d} {μ : Measure (Point d)} {K : Point d → F}
    {f : Point d → ℝ} {a c : ℝ} {p : Point d}
    (hδ : Measurable (Function.uncurry δ)) (hac : a < c)
    (hint : IntegrableOn (fun q => f q • K (δ p q)) {q | gauge (δ p q) ∈ Ioi a} μ) :
    integralOn δ μ K f (Ioc a c) p =
      integralOn δ μ K f (Ioi a) p - integralOn δ μ K f (Ioi c) p := by
  have hdiff : {q | gauge (δ p q) ∈ Ioc a c} =
      {q | gauge (δ p q) ∈ Ioi a} \ {q | gauge (δ p q) ∈ Ioi c} := by
    ext q
    simp [mem_Ioc, mem_Ioi, not_lt]
  rw [integralOn, hdiff]
  exact setIntegral_sdiff (measurableSet_gauge_mem hδ measurableSet_Ioi p) hint
    (fun _ hq => hac.trans hq)

/-- Strictly increasing sequence in `(a, b)` converging to `b`. -/
def innerSeq (a b : ℝ) (n : ℕ) : ℝ :=
  b - (b - a) / ((n : ℝ) + 2)

theorem lt_innerSeq {a b : ℝ} (hab : a < b) (n : ℕ) :
    a < innerSeq a b n := by
  unfold innerSeq
  have hpos : 0 < b - a := sub_pos.mpr hab
  have hdiv : (b - a) / ((n : ℝ) + 2) < b - a :=
    div_lt_self hpos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  linarith

theorem innerSeq_lt {a b : ℝ} (hab : a < b) (n : ℕ) :
    innerSeq a b n < b := by
  unfold innerSeq
  have hpos : 0 < (b - a) / ((n : ℝ) + 2) :=
    div_pos (sub_pos.mpr hab) (by positivity)
  linarith

theorem tendsto_innerSeq (a b : ℝ) :
    Tendsto (innerSeq a b) atTop (𝓝 b) := by
  unfold innerSeq
  have hden : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hden)

/-- As `u n < b` tends to `b`, the half-open annular integrals on `Ioc a (u n)` converge to
the open annular integral on `Ioo a b`, by dominated convergence on the tail `Ioi a`. -/
theorem tendsto_integralOn_Ioc
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {δ : Diff d} {μ : Measure (Point d)} {K : Point d → F}
    {f : Point d → ℝ} {a b : ℝ} {u : ℕ → ℝ} {p : Point d}
    (hδ : Measurable (Function.uncurry δ))
    (hu_lt : ∀ n, u n < b) (hu_lim : Tendsto u atTop (𝓝 b))
    (hint : IntegrableOn (fun q => f q • K (δ p q)) {q | gauge (δ p q) ∈ Ioi a} μ) :
    Tendsto (fun n => integralOn δ μ K f (Ioc a (u n)) p) atTop
      (𝓝 (integralOn δ μ K f (Ioo a b) p)) := by
  let g : Point d → F := fun q => f q • K (δ p q)
  let S : Set ℝ → Set (Point d) := fun I => {q | gauge (δ p q) ∈ I}
  have hmeas_Ioc : ∀ n, MeasurableSet (S (Ioc a (u n))) :=
    fun _ => measurableSet_gauge_mem hδ measurableSet_Ioc p
  have hmeas_Ioo : MeasurableSet (S (Ioo a b)) :=
    measurableSet_gauge_mem hδ measurableSet_Ioo p
  have hmeas_Ioi : MeasurableSet (S (Ioi a)) :=
    measurableSet_gauge_mem hδ measurableSet_Ioi p
  have hsub : ∀ n, S (Ioc a (u n)) ⊆ S (Ioi a) := fun _ _ hq => hq.1
  have hF_meas : ∀ n, AEStronglyMeasurable ((S (Ioc a (u n))).indicator g) μ := by
    intro n
    exact ((integrable_indicator_iff (hmeas_Ioc n)).mpr
      (hint.mono_set (hsub n))).aestronglyMeasurable
  have hbound_int : Integrable ((S (Ioi a)).indicator (fun q => ‖g q‖)) μ :=
    (integrable_indicator_iff hmeas_Ioi).mpr hint.norm
  have hbound : ∀ n, ∀ᵐ q ∂μ,
      ‖(S (Ioc a (u n))).indicator g q‖ ≤ (S (Ioi a)).indicator (fun q => ‖g q‖) q := by
    intro n
    refine Eventually.of_forall fun q => ?_
    rw [norm_indicator_eq_indicator_norm]
    exact indicator_le_indicator_of_subset (hsub n) (fun _ => norm_nonneg _) q
  have hlim : ∀ᵐ q ∂μ,
      Tendsto (fun n => (S (Ioc a (u n))).indicator g q) atTop
        (𝓝 ((S (Ioo a b)).indicator g q)) := by
    refine Eventually.of_forall fun q => tendsto_nhds_of_eventually_eq ?_
    by_cases hq : q ∈ S (Ioo a b)
    · filter_upwards [hu_lim.eventually (eventually_gt_nhds hq.2)] with n hn
      have hqn : q ∈ S (Ioc a (u n)) := ⟨hq.1, hn.le⟩
      simp [hq, hqn]
    · refine Eventually.of_forall fun n => ?_
      have hqn : q ∉ S (Ioc a (u n)) := fun h => hq ⟨h.1, h.2.trans_lt (hu_lt n)⟩
      simp [hq, hqn]
  have hdct := tendsto_integral_of_dominated_convergence
    ((S (Ioi a)).indicator (fun q => ‖g q‖)) hF_meas hbound_int hbound hlim
  simpa only [integralOn, S, g, integral_indicator (hmeas_Ioc _),
    integral_indicator hmeas_Ioo] using hdct

/-- Pointwise bound of an open annular integral by twice the maximal lower truncation. -/
theorem eNorm_integralOn_Ioo_le
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {δ : Diff d} {μ : Measure (Point d)} {K : Point d → F}
    {f : Point d → ℝ} {a b : ℝ} {p : Point d}
    (hδ : Measurable (Function.uncurry δ)) (ha : 0 < a) (hab : a < b)
    (hint : IntegrableOn (fun q => f q • K (δ p q)) {q | gauge (δ p q) ∈ Ioi a} μ) :
    ‖integralOn δ μ K f (Ioo a b) p‖ₑ ≤ 2 * maximal δ μ K f p := by
  have hstep : ∀ n,
      ‖integralOn δ μ K f (Ioc a (innerSeq a b n)) p‖ₑ ≤ 2 * maximal δ μ K f p := by
    intro n
    have han : a < innerSeq a b n := lt_innerSeq hab n
    have hbn_pos : 0 < innerSeq a b n := ha.trans han
    rw [integralOn_Ioc_eq_sub hδ han hint, ← ofReal_norm]
    calc ENNReal.ofReal ‖integralOn δ μ K f (Ioi a) p -
            integralOn δ μ K f (Ioi (innerSeq a b n)) p‖
        ≤ ENNReal.ofReal (‖integralOn δ μ K f (Ioi a) p‖ +
            ‖integralOn δ μ K f (Ioi (innerSeq a b n)) p‖) :=
          ENNReal.ofReal_le_ofReal (norm_sub_le _ _)
      _ = ENNReal.ofReal ‖integralOn δ μ K f (Ioi a) p‖ +
            ENNReal.ofReal ‖integralOn δ μ K f (Ioi (innerSeq a b n)) p‖ :=
          ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)
      _ ≤ maximal δ μ K f p + maximal δ μ K f p :=
          add_le_add (le_iSup₂_of_le a ha le_rfl)
            (le_iSup₂_of_le (innerSeq a b n) hbn_pos le_rfl)
      _ = 2 * maximal δ μ K f p := (two_mul _).symm
  have htend := tendsto_integralOn_Ioc hδ (innerSeq_lt hab) (tendsto_innerSeq a b) hint
  have htend_enorm : Tendsto
      (fun n => ‖integralOn δ μ K f (Ioc a (innerSeq a b n)) p‖ₑ) atTop
      (𝓝 ‖integralOn δ μ K f (Ioo a b) p‖ₑ) := by
    simp_rw [← ofReal_norm]
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp htend.norm
  exact le_of_tendsto' htend_enorm hstep

/-- A maximal lower-truncation bound implies an `L²` bound on all open annuli with twice
the constant, for any strongly measurable kernel into a real normed space. -/
theorem max_to_annular_of_stronglyMeasurable
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {δ : Diff d} {μ : Measure (Point d)} [SigmaFinite μ] {K : Point d → F} {M : ℝ}
    (hδ : Measurable (Function.uncurry δ)) (hK : StronglyMeasurable K)
    (hmax : MaxBound δ μ K M) :
    Annular δ μ K (2 * M) := by
  intro a b ha hab f hf
  obtain ⟨hconv, _, hnorm_max⟩ := hmax f hf
  have hconv_ann : Converges δ μ K f (Ioo a b) :=
    (hconv a ha).mono Ioo_subset_Ioi_self
  have hmeas_ann : AEStronglyMeasurable (integralOn δ μ K f (Ioo a b)) μ :=
    aestronglyMeasurable_integralOn_of_stronglyMeasurable hδ hK
      hf.aestronglyMeasurable measurableSet_Ioo
  have hae_le : ∀ᵐ p ∂μ,
      ‖integralOn δ μ K f (Ioo a b) p‖ₑ ≤ 2 * maximal δ μ K f p := by
    filter_upwards [hconv a ha] with p hp
    exact eNorm_integralOn_Ioo_le hδ ha hab hp
  have hofReal_two_mul : (2 : ℝ≥0∞) * ENNReal.ofReal M = ENNReal.ofReal (2 * M) := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat]
  have hnorm_ann : eLpNorm (integralOn δ μ K f (Ioo a b)) 2 μ ≤
      ENNReal.ofReal (2 * M) * eLpNorm f 2 μ := by
    calc eLpNorm (integralOn δ μ K f (Ioo a b)) 2 μ
        ≤ eLpNorm (fun p => (2 : ℝ≥0∞) * maximal δ μ K f p) 2 μ :=
          eLpNorm_mono_eNorm_ae hmeas_ann (hae_le.mono fun _ hp => by simpa using hp)
      _ = 2 * eLpNorm (maximal δ μ K f) 2 μ :=
          eLpNorm_const_mul_ennreal_of_pos (by norm_num)
      _ ≤ 2 * (ENNReal.ofReal M * eLpNorm f 2 μ) := by gcongr
      _ = (2 * ENNReal.ofReal M) * eLpNorm f 2 μ := (mul_assoc _ _ _).symm
      _ = ENNReal.ofReal (2 * M) * eLpNorm f 2 μ := by rw [hofReal_two_mul]
  have hmem_ann : MemLp (integralOn δ μ K f (Ioo a b)) 2 μ := by
    rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num)]
    have hf_lt : eLpNorm f 2 μ < ⊤ :=
      (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mp hf
    exact hnorm_ann.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_lt)
  exact ⟨hconv_ann, hmem_ann, hnorm_ann⟩

/-- A maximal lower-truncation bound implies an `L²` bound on all open annuli with twice
the constant, for measurable kernels into any finite-dimensional real normed space
(including `ℝ` and `Space d`). -/
theorem max_to_annular
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [OpensMeasurableSpace F]
    {δ : Diff d} {μ : Measure (Point d)} [SigmaFinite μ] {K : Point d → F} {M : ℝ}
    (hδ : Measurable (Function.uncurry δ)) (hK : Measurable K)
    (hmax : MaxBound δ μ K M) :
    Annular δ μ K (2 * M) :=
  max_to_annular_of_stronglyMeasurable hδ hK.stronglyMeasurable hmax

/-- Every ADR measure in `Parabolic` is `σ`-finite via regularity on `Point d`. -/
theorem ADR.sigmaFinite {δ : Diff d} {s C : ℝ} {μ : Measure (Point d)}
    (hμ : ADR δ s C μ) : SigmaFinite μ := by
  have := hμ.regular
  infer_instance

/-- Uncurried parabolic subtraction is continuous. -/
theorem continuous_uncurry_par : Continuous (Function.uncurry (par : Diff d)) :=
  continuous_fst.sub continuous_snd

/-- Uncurried parabolic subtraction is Borel measurable. -/
theorem measurable_uncurry_par : Measurable (Function.uncurry (par : Diff d)) :=
  continuous_uncurry_par.measurable

/-- The block complex structure `rotate` on `Space (n + n)` is continuous. -/
theorem continuous_rotate {n : ℕ} :
    Continuous (rotate : Space (n + n) → Space (n + n)) := by
  unfold rotate
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (n + n) => ℝ)).comp (continuous_pi fun k => ?_)
  refine k.addCases (fun i => ?_) (fun i => ?_)
  · simpa using (PiLp.continuous_apply 2 (fun _ : Fin (n + n) => ℝ) (Fin.natAdd n i)).neg
  · simpa using PiLp.continuous_apply 2 (fun _ : Fin (n + n) => ℝ) (Fin.castAdd n i)

/-- Uncurried Heisenberg group difference is continuous. -/
theorem continuous_uncurry_groupDiff (n : ℕ) :
    Continuous (Function.uncurry (groupDiff n)) := by
  have h1 : Continuous (fun z : Point (n + n) × Point (n + n) => z.1.1 - z.2.1) :=
    (continuous_fst.comp continuous_fst).sub (continuous_fst.comp continuous_snd)
  have h2 : Continuous (fun z : Point (n + n) × Point (n + n) =>
      z.1.2 - z.2.2 - inner ℝ (rotate z.2.1) z.1.1 / 2) :=
    ((continuous_snd.comp continuous_fst).sub (continuous_snd.comp continuous_snd)).sub <|
      ((continuous_rotate.comp (continuous_fst.comp continuous_snd)).inner
        (continuous_fst.comp continuous_fst)).div_const 2
  exact h1.prodMk h2

/-- Uncurried Heisenberg group difference is Borel measurable. -/
theorem measurable_uncurry_groupDiff (n : ℕ) :
    Measurable (Function.uncurry (groupDiff n)) :=
  (continuous_uncurry_groupDiff n).measurable

/-- The scalar heat factor `heat s` is Borel measurable. -/
theorem measurable_heat (s : ℝ) : Measurable (heat s : Point d → ℝ) := by
  unfold heat
  refine Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const)
    measurable_const ?_
  have hpow : Measurable (fun z : Point d => |z.2| ^ (-(s + 1) / 2)) :=
    measurable_snd.norm.pow_const _
  have hexp : Measurable (fun z : Point d => Real.exp (-(‖z.1‖ ^ 2) / (4 * |z.2|))) :=
    Real.continuous_exp.measurable.comp <|
      ((measurable_fst.norm.pow_const 2).neg).div (measurable_const.mul measurable_snd.norm)
  exact hpow.mul hexp

/-- The time-even spatial heat kernel `evenHeat s` is Borel measurable. -/
theorem measurable_evenHeat (s : ℝ) : Measurable (evenHeat s : Point d → Space d) :=
  ((measurable_heat s).stronglyMeasurable.smul
    measurable_fst.stronglyMeasurable).measurable

/-- The forward spatial heat kernel `forwardHeat s` is Borel measurable. -/
theorem measurable_forwardHeat (s : ℝ) :
    Measurable (forwardHeat s : Point d → Space d) := by
  unfold forwardHeat
  exact Measurable.ite (measurableSet_lt measurable_const measurable_snd)
    (measurable_evenHeat s) measurable_const

/-- The scalar time-concentration kernel `scalar s` is Borel measurable. -/
theorem measurable_scalar (s : ℝ) : Measurable (scalar s : Point d → ℝ) := by
  unfold scalar
  refine (measurable_gauge.pow_const _).mul (measurable_const.sub ?_)
  exact ((measurable_const.mul (measurable_snd.pow_const 2)).div
    (measurable_gauge.pow_const 4))

/-- The Heisenberg horizontal Riesz kernel `horizontal s` is Borel measurable. -/
theorem measurable_horizontal {n : ℕ} (s : ℝ) :
    Measurable (horizontal s : Point (n + n) → Space (n + n)) := by
  unfold horizontal
  have h0 : StronglyMeasurable (fun z : Point (n + n) => (gauge z ^ (s + 3))⁻¹) :=
    ((measurable_gauge.pow_const _).inv).stronglyMeasurable
  have h1 : StronglyMeasurable (fun z : Point (n + n) => ‖z.1‖ ^ 2 • z.1) :=
    (measurable_fst.norm.pow_const 2).stronglyMeasurable.smul
      measurable_fst.stronglyMeasurable
  have h2 : StronglyMeasurable (fun z : Point (n + n) => (4 * z.2) • rotate z.1) :=
    (measurable_const.mul measurable_snd).stronglyMeasurable.smul
      (continuous_rotate.comp continuous_fst).stronglyMeasurable
  exact (h0.smul (h1.add h2)).measurable

/-- Every kernel in `OddClass` is Borel measurable. -/
theorem OddClass.measurable {s : ℝ} {B : ℕ → ℝ} {K : Point d → ℝ}
    (hK : OddClass s B K) : Measurable K :=
  hK.2.1.continuousOn.measurable_of_countable_compl (by simp)

end Parabolic
