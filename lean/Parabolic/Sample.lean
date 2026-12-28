-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Maximal

@[expose] public section
open MeasureTheory Set
open scoped ENNReal Classical
noncomputable section
namespace Parabolic

variable {d : ℕ} {δ : Diff d} {μ : Measure (Point d)} {p U : Point d}
  {s C R r V : ℝ} {N : ℕ}

/-- Choose a support point at or below the mean square, including when it vanishes. -/
theorem ADR.sample_ball (hμ : ADR δ s C μ) (hU : U ∈ μ.support)
    (hr : 0 < r) (hD : Below δ μ r) {a : Point d → ℝ}
    (ha : AEMeasurable a (μ.restrict (ball δ U r))) :
    ∃ y ∈ μ.support ∩ ball δ U r,
      ENNReal.ofReal (r ^ s * (a y) ^ 2) ≤
        ENNReal.ofReal C * ∫⁻ q in ball δ U r, ENNReal.ofReal ((a q) ^ 2) ∂μ := by
  have hC := hμ.positive
  obtain ⟨hlo, hhi⟩ := hμ.bounds U hU r hr hD
  have hpos : 0 < μ (ball δ U r) := (ENNReal.ofReal_pos.mpr (by positivity)).trans_le hlo
  have hfin := (hhi.trans_lt ENNReal.ofReal_lt_top).ne
  let f := fun q => ENNReal.ofReal ((a q) ^ 2)
  have hf : AEMeasurable f (μ.restrict (ball δ U r)) := by unfold f; fun_prop
  obtain ⟨y, ⟨hy, havg⟩, hsupp⟩ := Measure.nonempty_inter_support_of_pos
    (measure_le_setLAverage_pos hpos.ne' hfin hf)
  refine ⟨y, ⟨hsupp, hy⟩, ?_⟩
  have hmass : ENNReal.ofReal (r ^ s) ≤ ENNReal.ofReal C * μ (ball δ U r) := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hlo zero_le)
    rw [← ENNReal.ofReal_mul hC.le, mul_div_cancel₀ _ hC.ne']
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
  refine (mul_le_mul' hmass havg).trans ?_
  rw [mul_assoc, measure_mul_setLAverage f hfin]

private theorem sample_sum_lintegral_le {α : Type*} [MeasurableSpace α] (ν : Measure α)
    {ι : Type*} (J : Finset ι) (f : ι → α → ℝ≥0∞) :
    (∑ u ∈ J, ∫⁻ q, f u q ∂ν) ≤ ∫⁻ q, ∑ u ∈ J, f u q ∂ν := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert u J hu ih =>
    simp only [Finset.sum_insert hu]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

/-- Bounded overlap charges each point at most N times. Only the sets need
to be measurable, since lower integrals are superadditive. -/
theorem sample_overlap_le {J : Finset (Point d)} {D : Point d → Set (Point d)}
    {B : Set (Point d)} (hD : ∀ U ∈ J, MeasurableSet (D U)) (hsub : ∀ U ∈ J, D U ⊆ B)
    (hover : ∀ q, (J.filter (fun U => q ∈ D U)).card ≤ N) (f : Point d → ℝ≥0∞) :
    (∑ U ∈ J, ∫⁻ q in D U, f q ∂μ) ≤ N * ∫⁻ q in B, f q ∂μ := by
  calc
    _ = ∑ U ∈ J, ∫⁻ q, (D U).indicator f q ∂(μ.restrict B) := by
      refine Finset.sum_congr rfl fun U hU => ?_
      rw [lintegral_indicator (hD U hU), Measure.restrict_restrict (hD U hU),
        inter_eq_left.mpr (hsub U hU)]
    _ ≤ ∫⁻ q in B, ∑ U ∈ J, (D U).indicator f q ∂μ :=
      sample_sum_lintegral_le _ _ (fun U => (D U).indicator f)
    _ ≤ ∫⁻ q in B, (N : ℝ≥0∞) * f q ∂μ := by
      apply lintegral_mono
      intro q
      simp only [Set.indicator, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hover q)) zero_le
    _ = _ := lintegral_const_mul' _ _ (by finiteness)

variable {I : Finset ℤ} {J : ℤ → Finset (Point d)} {a : ℤ → Point d → ℝ}

/-- The integral cost of all fitting balls is controlled by the cost on the triple ball. -/
theorem net_ball_energy_le
    (hδ : Continuous (Function.uncurry δ))
    (htri : ∀ x y z, gauge (δ x z) ≤ gauge (δ x y) + gauge (δ y z))
    (hcent : ∀ i ∈ I, ∀ U ∈ J i, U ∈ closedBall δ p R)
    (hr : ∀ i ∈ I, (2 : ℝ) ^ (-i) ≤ R)
    (hover : ∀ i ∈ I, ∀ q, ((J i).filter (fun U => q ∈ ball δ U ((2 : ℝ) ^ (-i)))).card ≤ N)
    (henergy : (∑ i ∈ I, ∫⁻ q in ball δ p (3 * R), ENNReal.ofReal ((a i q) ^ 2) ∂μ)
      ≤ ENNReal.ofReal V) :
    (∑ i ∈ I, ∑ U ∈ J i,
      ∫⁻ q in ball δ U ((2 : ℝ) ^ (-i)), ENNReal.ofReal ((a i q) ^ 2) ∂μ) ≤
        N * ENNReal.ofReal V := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left henergy (by positivity : (0 : ℝ≥0∞) ≤ N))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  apply sample_overlap_le (D := fun U => ball δ U ((2 : ℝ) ^ (-i))) _ _ (hover i hi)
  · intro U _
    exact measurableSet_gauge_mem hδ.measurable measurableSet_Iio U
  · intro U hU q hq
    have hpU : gauge (δ p U) ≤ R := hcent i hi U hU
    have hUq : gauge (δ U q) < R :=
      (show gauge (δ U q) < (2 : ℝ) ^ (-i) from hq).trans_le (hr i hi)
    have hR : 0 < R := lt_of_lt_of_le (by positivity) (hr i hi)
    exact (htri p U q).trans_lt (by linarith)

/-- Sampling in the net balls. Local a.e. measurability on each fitting ball
suffices, with no positivity assumption on the energy budget beyond V ≥ 0. -/
theorem ADR.sample_nets (hμ : ADR δ s C μ)
    (hδ : Continuous (Function.uncurry δ))
    (htri : ∀ x y z, gauge (δ x z) ≤ gauge (δ x y) + gauge (δ y z))
    (hcent : ∀ i ∈ I, ∀ U ∈ J i, U ∈ μ.support ∩ closedBall δ p R)
    (hr : ∀ i ∈ I, (2 : ℝ) ^ (-i) ≤ R)
    (hD : ∀ i ∈ I, Below δ μ ((2 : ℝ) ^ (-i)))
    (hover : ∀ i ∈ I, ∀ q, ((J i).filter (fun U => q ∈ ball δ U ((2 : ℝ) ^ (-i)))).card ≤ N)
    (ha : ∀ i ∈ I, ∀ U ∈ J i, AEMeasurable (a i) (μ.restrict (ball δ U ((2 : ℝ) ^ (-i)))))
    (hV : 0 ≤ V)
    (henergy : (∑ i ∈ I, ∫⁻ q in ball δ p (3 * R), ENNReal.ofReal ((a i q) ^ 2) ∂μ)
      ≤ ENNReal.ofReal V) :
    ∃ y : ℤ → Point d → Point d,
      (∀ i ∈ I, ∀ U ∈ J i, y i U ∈ μ.support ∩ ball δ U ((2 : ℝ) ^ (-i))) ∧
      (∑ i ∈ I, ∑ U ∈ J i, ((2 : ℝ) ^ (-i)) ^ s * (a i (y i U)) ^ 2) ≤ C * N * V := by
  have hC := hμ.positive
  have hnet := net_ball_energy_le hδ htri (fun i hi U hU => (hcent i hi U hU).2) hr hover henergy
  choose! y hy hcost using fun i hi U hU =>
    hμ.sample_ball (hcent i hi U hU).1 (by positivity) (hD i hi) (ha i hi U hU)
  refine ⟨y, hy, ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ C * N * V)).mp
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ C * N),
    ENNReal.ofReal_mul hC.le, ENNReal.ofReal_natCast, mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hnet zero_le)
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity),
    Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), Finset.mul_sum]
  exact Finset.sum_le_sum (hcost i hi)

/-- With positive slack a sample can also be selected for arbitrary functions.
A constant lower bound on the support passes to the lower integral. -/
theorem ADR.sample_ball_add (hμ : ADR δ s C μ) (hU : U ∈ μ.support)
    (hr : 0 < r) (hD : Below δ μ r) (hm : MeasurableSet (ball δ U r))
    (a : Point d → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ μ.support ∩ ball δ U r,
      ENNReal.ofReal (r ^ s * (a y) ^ 2) ≤ ENNReal.ofReal C *
        ((∫⁻ q in ball δ U r, ENNReal.ofReal ((a q) ^ 2) ∂μ) + ENNReal.ofReal ε) := by
  have hC := hμ.positive
  let m := ENNReal.ofReal (r ^ s / C)
  let f := fun q => ENNReal.ofReal ((a q) ^ 2)
  let L := ∫⁻ q in ball δ U r, f q ∂μ
  have hmpos : 0 < m := ENNReal.ofReal_pos.mpr (by positivity)
  have hmfin : m ≠ ∞ := ENNReal.ofReal_ne_top
  have hlo : m ≤ μ (ball δ U r) := (hμ.bounds U hU r hr hD).1
  suffices ∃ y ∈ μ.support ∩ ball δ U r, m * f y ≤ L + ENNReal.ofReal ε by
    obtain ⟨y, hy, hle⟩ := this
    refine ⟨y, hy, le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hle zero_le)⟩
    unfold m f
    rw [← mul_assoc, ← ENNReal.ofReal_mul hC.le, mul_div_cancel₀ _ hC.ne',
      ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
  by_contra! h
  obtain ⟨y, hy, hsupp⟩ := Measure.nonempty_inter_support_of_pos (hmpos.trans_le hlo)
  have hL : L ≠ ∞ := ((le_add_of_nonneg_right zero_le).trans_lt (h y ⟨hsupp, hy⟩)).ne_top
  apply (ENNReal.lt_add_right hL (ENNReal.ofReal_pos.mpr hε).ne').not_ge
  apply (ENNReal.mul_le_mul_iff_right hmpos.ne' hmfin).mp
  calc
    _ ≤ μ (ball δ U r) * (L + ENNReal.ofReal ε) :=
      mul_le_mul_of_nonneg_right hlo zero_le
    _ = ∫⁻ _ in ball δ U r, L + ENNReal.ofReal ε ∂μ := by
      rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ q in ball δ U r, m * f q ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hm, ae_restrict_of_ae (Measure.support_mem_ae (μ := μ))]
        with q hq hqs
      exact (h q ⟨hqs, hq⟩).le
    _ = _ := lintegral_const_mul' m f hmfin

/-- With a positive budget no measurability of the fitting numbers is needed.
Divide one additional copy of the budget among all active centers. -/
theorem ADR.sample_nets_pos (hμ : ADR δ s C μ)
    (hδ : Continuous (Function.uncurry δ))
    (htri : ∀ x y z, gauge (δ x z) ≤ gauge (δ x y) + gauge (δ y z))
    (hcent : ∀ i ∈ I, ∀ U ∈ J i, U ∈ μ.support ∩ closedBall δ p R)
    (hr : ∀ i ∈ I, (2 : ℝ) ^ (-i) ≤ R)
    (hD : ∀ i ∈ I, Below δ μ ((2 : ℝ) ^ (-i)))
    (hover : ∀ i ∈ I, ∀ q, ((J i).filter (fun U => q ∈ ball δ U ((2 : ℝ) ^ (-i)))).card ≤ N)
    (hV : 0 < V)
    (henergy : (∑ i ∈ I, ∫⁻ q in ball δ p (3 * R), ENNReal.ofReal ((a i q) ^ 2) ∂μ)
      ≤ ENNReal.ofReal V) :
    ∃ y : ℤ → Point d → Point d,
      (∀ i ∈ I, ∀ U ∈ J i, y i U ∈ μ.support ∩ ball δ U ((2 : ℝ) ^ (-i))) ∧
      (∑ i ∈ I, ∑ U ∈ J i, ((2 : ℝ) ^ (-i)) ^ s * (a i (y i U)) ^ 2) ≤
        C * (N + 1) * V := by
  have hC := hμ.positive
  let n : ℝ := ∑ i ∈ I, ((J i).card : ℝ)
  have hn : 0 ≤ n := Finset.sum_nonneg fun _ _ => by positivity
  let ε := V / (n + 1)
  have hε : 0 < ε := by unfold ε; positivity
  have herr : (∑ i ∈ I, ∑ _U ∈ J i, ENNReal.ofReal ε) ≤ ENNReal.ofReal V := by
    have hreal : (∑ i ∈ I, ∑ _U ∈ J i, ε) ≤ V := by
      simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul]
      change n * ε ≤ V
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hε.le).trans_eq
        (mul_div_cancel₀ _ (by positivity : n + 1 ≠ 0))
    have hh := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => hε.le)] at hh
    simpa only [ENNReal.ofReal_sum_of_nonneg (fun _ _ => hε.le)] using hh
  have hnet := net_ball_energy_le hδ htri (fun i hi U hU => (hcent i hi U hU).2) hr hover henergy
  choose! y hy hcost using fun i hi U hU =>
    hμ.sample_ball_add (hcent i hi U hU).1 (by positivity) (hD i hi)
      (measurableSet_gauge_mem hδ.measurable measurableSet_Iio U) (a i) hε
  refine ⟨y, hy, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ C * (N + 1) * V),
    mul_assoc C, add_mul, one_mul, ENNReal.ofReal_mul hC.le,
    ENNReal.ofReal_add (by positivity) hV.le, ENNReal.ofReal_mul (by positivity : 0 ≤ (N : ℝ)),
    ENNReal.ofReal_natCast]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_le_add hnet herr) zero_le)
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => by positivity),
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
    ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum (hcost i hi)

end Parabolic
