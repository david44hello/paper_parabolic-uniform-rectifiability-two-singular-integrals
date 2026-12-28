-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Maximal
public import Parabolic.Triangle

@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace Parabolic
variable {d : ℕ}
attribute [local simp] gauge_neg

/-! ### Algebraic identities for parabolic difference, gauge, and heat kernels -/

/-- Forward heat kernel evaluated at the negative argument, so `backwardHeat s (par p q) = forwardHeat s (par q p)`. -/
def backwardHeat (s : ℝ) (z : Point d) : Space d :=
  forwardHeat s (-z)

theorem par_neg (p q : Point d) : -par p q = par q p := by
  simp [par]

theorem backwardHeat_par (s : ℝ) (p q : Point d) :
    backwardHeat s (par p q) = forwardHeat s (par q p) := by
  simp [backwardHeat, par_neg]

theorem gauge_nonneg (z : Point d) : 0 ≤ gauge z :=
  Real.sqrt_nonneg _

@[simp]
theorem gauge_zero : gauge (0 : Point d) = 0 := by
  simp [gauge]

theorem gauge_par_comm (p q : Point d) : gauge (par p q) = gauge (par q p) := by
  rw [← par_neg, gauge_neg]

theorem annulus_par_comm (I : Set ℝ) (p : Point d) :
    {q | gauge (par p q) ∈ I} = {q | gauge (par q p) ∈ I} := by
  ext q
  simp [gauge_par_comm]

theorem four_mul_abs_snd_le_gauge_sq (z : Point d) : 4 * |z.2| ≤ gauge z ^ 2 := by
  by_contra h
  have hlt : gauge z ^ 2 < 4 * |z.2| := lt_of_not_ge h
  have hpow : (gauge z ^ 2) ^ 2 < (4 * |z.2|) ^ 2 :=
    pow_lt_pow_left₀ hlt (sq_nonneg _) (by norm_num)
  have hrew : (4 * |z.2|) ^ 2 = 16 * z.2 ^ 2 := by
    rw [mul_pow, sq_abs]
    ring
  have hfst : 0 ≤ ‖z.1‖ ^ 4 := by positivity
  have hg4 : (gauge z ^ 2) ^ 2 = gauge z ^ 4 := by ring
  linarith [gauge_fourth z]

@[simp]
theorem heat_neg (s : ℝ) (z : Point d) : heat s (-z) = heat s z := by
  simp [heat]

@[simp]
theorem evenHeat_neg (s : ℝ) (z : Point d) : evenHeat s (-z) = -evenHeat s z := by
  simp [evenHeat, heat_neg]

/-- The time-even heat kernel splits everywhere as the forward kernel minus its reflection. -/
theorem evenHeat_eq_forwardHeat_sub (s : ℝ) (z : Point d) :
    evenHeat s z = forwardHeat s z - forwardHeat s (-z) := by
  rcases lt_trichotomy 0 z.2 with hpos | hzero | hneg
  · have hneg' : ¬ z.2 < 0 := not_lt_of_gt hpos
    simp [forwardHeat, hpos, hneg']
  · have hz : z.2 = 0 := hzero.symm
    simp [forwardHeat, evenHeat, heat, hz]
  · have h1 : ¬ 0 < z.2 := not_lt_of_gt hneg
    simp [forwardHeat, h1, hneg, evenHeat_neg]

theorem evenHeat_eq_sub_backwardHeat (s : ℝ) :
    (evenHeat s : Point d → Space d) = forwardHeat s - backwardHeat s := by
  ext z
  simp [backwardHeat, evenHeat_eq_forwardHeat_sub]

/-- On every pair `(p, q)` (and in particular on every open annulus), `evenHeat` of `p - q`
equals `forwardHeat(p - q) - forwardHeat(q - p)`. -/
theorem evenHeat_par (s : ℝ) (p q : Point d) :
    evenHeat s (par p q) = forwardHeat s (par p q) - forwardHeat s (par q p) := by
  rw [evenHeat_eq_forwardHeat_sub, par_neg]

/-! ### Continuity, measurability, and quantitative kernel size bounds -/

theorem stronglyMeasurable_evenHeat (s : ℝ) :
    StronglyMeasurable (evenHeat s : Point d → Space d) :=
  ((measurable_heat s).smul continuous_fst.measurable).stronglyMeasurable

theorem stronglyMeasurable_forwardHeat (s : ℝ) :
    StronglyMeasurable (forwardHeat s : Point d → Space d) := by
  unfold forwardHeat
  exact (Measurable.ite (isOpen_lt continuous_const continuous_snd).measurableSet
    (stronglyMeasurable_evenHeat s).measurable measurable_const).stronglyMeasurable

theorem stronglyMeasurable_backwardHeat (s : ℝ) :
    StronglyMeasurable (backwardHeat s : Point d → Space d) :=
  (stronglyMeasurable_forwardHeat s).comp_measurable continuous_neg.measurable

theorem rpow_mul_exp_neg_le {α u : ℝ} (hα : 0 < α) (hu : 0 ≤ u) :
    u ^ α * Real.exp (-u) ≤ α ^ α := by
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · rw [Real.zero_rpow hα.ne', zero_mul]
    exact Real.rpow_nonneg hα.le α
  · have h1 : u / α ≤ Real.exp (u / α) :=
      (lt_add_one (u / α)).le.trans (Real.add_one_le_exp (u / α))
    have h2 : (u / α) ^ α ≤ (Real.exp (u / α)) ^ α :=
      Real.rpow_le_rpow (by positivity) h1 hα.le
    rw [Real.div_rpow hu hα.le, ← Real.exp_mul, div_mul_cancel₀ u hα.ne'] at h2
    have hα_pos : 0 < α ^ α := Real.rpow_pos_of_pos hα α
    have h3 : u ^ α ≤ α ^ α * Real.exp u := by
      have h3' := (div_le_iff₀ hα_pos).mp h2
      linarith
    calc
      u ^ α * Real.exp (-u) ≤ α ^ α * Real.exp u * Real.exp (-u) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-u)).le
      _ = α ^ α * (Real.exp u * Real.exp (-u)) := by ring
      _ = α ^ α := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Explicit size constant for `evenHeat s` and `forwardHeat s` relative to `gauge z ^ (-s)`. -/
def heatSizeConst (s : ℝ) : ℝ :=
  max (6 ^ ((s + 1) / 2)) ((2 * (s + 1)) ^ ((s + 1) / 2) * 2 ^ s)

theorem heatSizeConst_nonneg (s : ℝ) : 0 ≤ heatSizeConst s :=
  le_trans (Real.rpow_nonneg (by norm_num) _) (le_max_left _ _)

/-- Homogeneous size bound `‖evenHeat s z‖ ≤ C_s * gauge z ^ (-s)` away from the origin. -/
theorem norm_evenHeat_le_mul_gauge_rpow {s : ℝ} (hs : 0 < s) {z : Point d}
    (hz : 0 < gauge z) :
    ‖evenHeat s z‖ ≤ heatSizeConst s * gauge z ^ (-s) := by
  have hC : 0 ≤ heatSizeConst s := heatSizeConst_nonneg s
  by_cases hz2 : z.2 = 0
  · simp only [evenHeat, heat, hz2, ↓reduceIte, zero_smul, norm_zero]
    exact mul_nonneg hC (Real.rpow_nonneg (gauge_nonneg z) _)
  · set ρ := gauge z
    set α := (s + 1) / 2
    have hα : 0 < α := by dsimp [α]; linarith
    have ht_pos : 0 < |z.2| := abs_pos.mpr hz2
    have hheat_nonneg : 0 ≤ heat s z := by
      simp only [heat, hz2, ↓reduceIte]
      exact mul_nonneg (Real.rpow_nonneg ht_pos.le _) (Real.exp_pos _).le
    have hnorm : ‖evenHeat s z‖ = heat s z * ‖z.1‖ := by
      rw [evenHeat, norm_smul, Real.norm_of_nonneg hheat_nonneg]
    have hρ4 : ρ ^ 4 = ‖z.1‖ ^ 4 + 16 * z.2 ^ 2 := gauge_fourth z
    by_cases hcase : ρ ^ 4 / 2 ≤ 16 * z.2 ^ 2
    · have ht_lb : ρ ^ 2 / 6 ≤ |z.2| := by
        have hsq : (ρ ^ 2 / 6) ^ 2 ≤ |z.2| ^ 2 := by
          rw [sq_abs]
          linarith [pow_pos hz 4]
        nlinarith [ht_pos, pow_pos hz 2]
      have hρ2_pos : 0 < ρ ^ 2 / 6 := by positivity
      have hrpow : |z.2| ^ (-α) ≤ (ρ ^ 2 / 6) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos hρ2_pos ht_lb (by linarith)
      have hexp : Real.exp (-(‖z.1‖ ^ 2) / (4 * |z.2|)) ≤ 1 := by
        apply Real.exp_le_one_iff.mpr
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
      have hrew : (ρ ^ 2 / 6) ^ (-α) * ρ = 6 ^ α * ρ ^ (-s) := by
        rw [Real.div_rpow (sq_nonneg ρ) (by norm_num),
          div_eq_mul_inv, Real.rpow_neg (x := 6) (by norm_num), inv_inv,
          ← Real.rpow_natCast ρ 2, ← Real.rpow_mul hz.le]
        have hexp_eq : ((2 : ℕ) : ℝ) * -α + 1 = -s := by dsimp [α]; ring
        calc
          ρ ^ (((2 : ℕ) : ℝ) * -α) * 6 ^ α * ρ
              = 6 ^ α * (ρ ^ (((2 : ℕ) : ℝ) * -α) * ρ) := by ring
          _ = 6 ^ α * ρ ^ (((2 : ℕ) : ℝ) * -α + 1) := by
            rw [← Real.rpow_add_one hz.ne']
          _ = 6 ^ α * ρ ^ (-s) := by rw [hexp_eq]
      rw [hnorm]
      simp only [heat, hz2, ↓reduceIte]
      have hneg_α : -(s + 1) / 2 = -α := by dsimp [α]; ring
      rw [hneg_α]
      calc
        |z.2| ^ (-α) * Real.exp (-(‖z.1‖ ^ 2) / (4 * |z.2|)) * ‖z.1‖
            ≤ (ρ ^ 2 / 6) ^ (-α) * 1 * ρ := by
          gcongr
          exact spatial_le_gauge z
        _ = 6 ^ α * ρ ^ (-s) := by simpa using hrew
        _ ≤ heatSizeConst s * ρ ^ (-s) := by
          gcongr
          exact le_max_left _ _
    · have hcase' : 16 * z.2 ^ 2 < ρ ^ 4 / 2 := lt_of_not_ge hcase
      have hx_lb : ρ / 2 ≤ ‖z.1‖ := by
        have h4 : (ρ / 2) ^ 4 < ‖z.1‖ ^ 4 := by
          have : (ρ / 2) ^ 4 = ρ ^ 4 / 16 := by ring
          linarith [pow_pos hz 4]
        by_contra hx
        have hx' : ‖z.1‖ < ρ / 2 := lt_of_not_ge hx
        have : ‖z.1‖ ^ 4 ≤ (ρ / 2) ^ 4 :=
          pow_le_pow_left₀ (norm_nonneg _) hx'.le 4
        linarith
      have hx_pos : 0 < ‖z.1‖ := lt_of_lt_of_le (by positivity) hx_lb
      set u := ‖z.1‖ ^ 2 / (4 * |z.2|)
      have hu_pos : 0 < u := by positivity
      have ht_eq : |z.2| = ‖z.1‖ ^ 2 / 4 * u⁻¹ := by
        dsimp [u]
        field_simp
      have ht_rpow : |z.2| ^ (-α) = 4 ^ α * ‖z.1‖ ^ (-s - 1) * u ^ α := by
        rw [ht_eq, Real.mul_rpow (by positivity) (inv_nonneg.mpr hu_pos.le),
          Real.inv_rpow hu_pos.le, Real.rpow_neg hu_pos.le, inv_inv,
          Real.div_rpow (sq_nonneg _) (by norm_num), div_eq_mul_inv,
          Real.rpow_neg (x := 4) (by norm_num), inv_inv,
          ← Real.rpow_natCast ‖z.1‖ 2, ← Real.rpow_mul hx_pos.le]
        have hexp_eq : ((2 : ℕ) : ℝ) * -α = -s - 1 := by dsimp [α]; ring
        rw [hexp_eq]
        ring
      have hux : u ^ α * Real.exp (-u) ≤ α ^ α :=
        rpow_mul_exp_neg_le hα hu_pos.le
      have hx_pow : ‖z.1‖ ^ (-s - 1) * ‖z.1‖ = ‖z.1‖ ^ (-s) := by
        rw [← Real.rpow_add_one hx_pos.ne']
        congr 1
        ring
      have hx_rpow_le : ‖z.1‖ ^ (-s) ≤ 2 ^ s * ρ ^ (-s) := by
        have h1 : ‖z.1‖ ^ (-s) ≤ (ρ / 2) ^ (-s) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hx_lb (by linarith)
        have h2 : (ρ / 2) ^ (-s) = 2 ^ s * ρ ^ (-s) := by
          rw [Real.div_rpow hz.le (by norm_num), div_eq_mul_inv,
            Real.rpow_neg (x := 2) (by norm_num), inv_inv, mul_comm]
        exact h1.trans_eq h2
      have h4α : 4 ^ α * α ^ α = (2 * (s + 1)) ^ α := by
        rw [← Real.mul_rpow (by norm_num) hα.le]
        congr 1
        dsimp [α]
        ring
      rw [hnorm]
      simp only [heat, hz2, ↓reduceIte]
      have hneg_α : -(s + 1) / 2 = -α := by dsimp [α]; ring
      have hexp_u : -(‖z.1‖ ^ 2) / (4 * |z.2|) = -u := by dsimp [u]; ring
      rw [hneg_α, hexp_u, ht_rpow]
      calc
        4 ^ α * ‖z.1‖ ^ (-s - 1) * u ^ α * Real.exp (-u) * ‖z.1‖
            = 4 ^ α * (u ^ α * Real.exp (-u)) * (‖z.1‖ ^ (-s - 1) * ‖z.1‖) := by ring
        _ = 4 ^ α * (u ^ α * Real.exp (-u)) * ‖z.1‖ ^ (-s) := by rw [hx_pow]
        _ ≤ 4 ^ α * α ^ α * (2 ^ s * ρ ^ (-s)) := by
          gcongr
        _ = (2 * (s + 1)) ^ α * 2 ^ s * ρ ^ (-s) := by
          rw [h4α]
          ring
        _ ≤ heatSizeConst s * ρ ^ (-s) := by
          gcongr
          exact le_max_right _ _

theorem norm_forwardHeat_le_norm_evenHeat (s : ℝ) (z : Point d) :
    ‖forwardHeat s z‖ ≤ ‖evenHeat s z‖ := by
  by_cases h : 0 < z.2 <;> simp [forwardHeat, h]

theorem norm_forwardHeat_le_mul_gauge_rpow {s : ℝ} (hs : 0 < s) {z : Point d}
    (hz : 0 < gauge z) :
    ‖forwardHeat s z‖ ≤ heatSizeConst s * gauge z ^ (-s) :=
  (norm_forwardHeat_le_norm_evenHeat s z).trans (norm_evenHeat_le_mul_gauge_rpow hs hz)

theorem norm_evenHeat_le_of_le_gauge {s a : ℝ} (hs : 0 < s) (ha : 0 < a) {z : Point d}
    (hz : a ≤ gauge z) :
    ‖evenHeat s z‖ ≤ heatSizeConst s * a ^ (-s) := by
  have hC : 0 ≤ heatSizeConst s := heatSizeConst_nonneg s
  calc
    ‖evenHeat s z‖ ≤ heatSizeConst s * gauge z ^ (-s) :=
      norm_evenHeat_le_mul_gauge_rpow hs (lt_of_lt_of_le ha hz)
    _ ≤ heatSizeConst s * a ^ (-s) :=
      mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos ha hz (neg_nonpos.mpr hs.le)) hC

theorem norm_forwardHeat_le_of_le_gauge {s a : ℝ} (hs : 0 < s) (ha : 0 < a) {z : Point d}
    (hz : a ≤ gauge z) :
    ‖forwardHeat s z‖ ≤ heatSizeConst s * a ^ (-s) :=
  (norm_forwardHeat_le_norm_evenHeat s z).trans (norm_evenHeat_le_of_le_gauge hs ha hz)

theorem norm_backwardHeat_le_of_le_gauge {s a : ℝ} (hs : 0 < s) (ha : 0 < a) {z : Point d}
    (hz : a ≤ gauge z) :
    ‖backwardHeat s z‖ ≤ heatSizeConst s * a ^ (-s) := by
  rw [backwardHeat]
  exact norm_forwardHeat_le_of_le_gauge hs ha (by simpa using hz)

/-! ### Uniform ball-measure bounds under `ADR` -/

theorem ball_subset_metric_closedBall (p : Point d) {r : ℝ} (hr : 0 ≤ r) :
    ball par p r ⊆ Metric.closedBall p (r + r ^ 2) := by
  intro q hq
  have hg : gauge (par p q) ≤ r := le_of_lt hq
  rw [Metric.mem_closedBall, dist_comm, Prod.dist_eq, max_le_iff]
  constructor
  · calc
      dist p.1 q.1 = ‖(par p q).1‖ := by simp [par, dist_eq_norm]
      _ ≤ gauge (par p q) := spatial_le_gauge _
      _ ≤ r := hg
      _ ≤ r + r ^ 2 := le_add_of_nonneg_right (sq_nonneg r)
  · have h4 : 4 * |(par p q).2| ≤ r ^ 2 :=
      (four_mul_abs_snd_le_gauge_sq _).trans (pow_le_pow_left₀ (gauge_nonneg _) hg 2)
    calc
      dist p.2 q.2 = |(par p q).2| := by simp [par, Real.dist_eq]
      _ ≤ r ^ 2 := by linarith [abs_nonneg (par p q).2]
      _ ≤ r + r ^ 2 := le_add_of_nonneg_left hr

theorem ADR.measure_ball_lt_top {μ : Measure (Point d)} {s C : ℝ} (hμ : ADR par s C μ)
    (p : Point d) (r : ℝ) : μ (ball par p r) < ⊤ := by
  have : μ.Regular := hμ.regular
  by_cases hr : 0 ≤ r
  · exact (measure_mono (ball_subset_metric_closedBall p hr)).trans_lt
      (isCompact_closedBall p (r + r ^ 2)).measure_lt_top
  · have hemp : ball par p r = ∅ := by
      ext q
      simp only [mem_empty_iff_false, iff_false]
      change ¬ gauge (par p q) < r
      exact not_lt_of_ge ((le_of_not_ge hr).trans (gauge_nonneg _))
    simp [hemp]

/-- Under `ADR`, balls of a fixed positive radius have uniformly bounded measure over all centers,
whether the support diameter is bounded or unbounded. -/
theorem ADR.exists_measure_ball_le {μ : Measure (Point d)} {s C : ℝ} (hμ : ADR par s C μ)
    {r : ℝ} (hr : 0 < r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ p : Point d, μ (ball par p r) ≤ ENNReal.ofReal K := by
  have hsupp_ae : μ (μ.support)ᶜ = 0 :=
    mem_ae_iff.mp (Measure.support_mem_ae (μ := μ))
  by_cases hB : Below par μ (4 * r)
  · have hC : 0 < C := hμ.positive
    refine ⟨C * (4 * r) ^ s, by positivity, fun p => ?_⟩
    by_cases hne : (ball par p r ∩ μ.support).Nonempty
    · obtain ⟨p₀, hp₀_ball, hp₀_supp⟩ := hne
      have hsub : ball par p r ⊆ ball par p₀ (4 * r) := by
        intro q hq
        have hp₀_lt : gauge (par p p₀) < r := hp₀_ball
        have hq_lt : gauge (par p q) < r := hq
        have heq : par p₀ q = -par p p₀ + par p q := by simp [par]
        change gauge (par p₀ q) < 4 * r
        calc
          gauge (par p₀ q) = gauge (-par p p₀ + par p q) := by rw [heq]
          _ ≤ gauge (-par p p₀) + gauge (par p q) := gauge_add_le _ _
          _ = gauge (par p p₀) + gauge (par p q) := by rw [gauge_neg]
          _ < 2 * (r + r) := by linarith
          _ = 4 * r := by ring
      exact (measure_mono hsub).trans (hμ.bounds p₀ hp₀_supp (4 * r) (by positivity) hB).2
    · have hsub : ball par p r ⊆ (μ.support)ᶜ := by
        intro q hq hq_supp
        exact hne ⟨q, hq, hq_supp⟩
      calc
        μ (ball par p r) ≤ μ (μ.support)ᶜ := measure_mono hsub
        _ = 0 := hsupp_ae
        _ ≤ ENNReal.ofReal (C * (4 * r) ^ s) := zero_le
  · obtain ⟨x₀, hx₀, _, _, _⟩ := hμ.diameter
    have hsub_supp : μ.support ⊆ ball par x₀ (4 * r + 1) := by
      intro y hy
      change gauge (par x₀ y) < 4 * r + 1
      have hle : gauge (par x₀ y) ≤ 4 * r := by
        by_contra hgt
        exact hB ⟨x₀, hx₀, y, hy, lt_of_not_ge hgt⟩
      linarith
    have hfin : μ (ball par x₀ (4 * r + 1)) < ⊤ := hμ.measure_ball_lt_top x₀ (4 * r + 1)
    refine ⟨(μ (ball par x₀ (4 * r + 1))).toReal, ENNReal.toReal_nonneg, fun p => ?_⟩
    rw [ENNReal.ofReal_toReal hfin.ne]
    calc
      μ (ball par p r) ≤ μ univ := measure_mono (subset_univ _)
      _ = μ (μ.support ∪ (μ.support)ᶜ) := by rw [union_compl_self]
      _ ≤ μ μ.support + μ (μ.support)ᶜ := measure_union_le _ _
      _ = μ μ.support := by rw [hsupp_ae, add_zero]
      _ ≤ μ (ball par x₀ (4 * r + 1)) := measure_mono hsub_supp

/-! ### Annular integrability, `L²` membership, and Fubini transposition -/

theorem measurableSet_annulus {I : Set ℝ} (hI : MeasurableSet I) (p : Point d) :
    MeasurableSet {q : Point d | gauge (par p q) ∈ I} :=
  hI.preimage (continuous_gauge.comp (continuous_const.sub continuous_id)).measurable

theorem measurableSet_annulusPair {I : Set ℝ} (hI : MeasurableSet I) :
    MeasurableSet {pq : Point d × Point d | gauge (par pq.1 pq.2) ∈ I} :=
  hI.preimage (continuous_gauge.comp (continuous_fst.sub continuous_snd)).measurable

theorem eNorm_eq_ofReal_norm {E : Type*} [NormedAddCommGroup E] (v : E) :
    ‖v‖ₑ = ENNReal.ofReal ‖v‖ := by
  change (‖v‖₊ : ℝ≥0∞) = (Real.toNNReal ‖v‖ : ℝ≥0∞)
  congr 1
  exact Real.toNNReal_coe.symm

theorem eNorm_le_ofReal_of_norm_le {E : Type*} [NormedAddCommGroup E] {v : E} {B : ℝ}
    (h : ‖v‖ ≤ B) : ‖v‖ₑ ≤ ENNReal.ofReal B := by
  rw [eNorm_eq_ofReal_norm]
  exact ENNReal.ofReal_le_ofReal h

theorem ofReal_le_eNorm_real (r : ℝ) : ENNReal.ofReal r ≤ ‖r‖ₑ := by
  rw [Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (le_abs_self r)

theorem lintegral_eNorm_mul_le_eLpNorm_two {α E₁ E₂ : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] {μ : Measure α}
    {f : α → E₁} {g : α → E₂} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    ∫⁻ x, ‖f x‖ₑ * ‖g x‖ₑ ∂μ ≤ eLpNorm f 2 μ * eLpNorm g 2 μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg,
    ENNReal.toReal_ofNat]
  have h1 : ∀ x, ((‖f x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) * ((‖g x‖ₑ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)) =
      ‖f x‖ₑ * ‖g x‖ₑ := by
    intro x
    rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
    norm_num
  simp_rw [← h1, one_div]
  exact ENNReal.lintegral_mul_norm_pow_le
    (hf.eNorm.pow_const (2 : ℝ)) (hg.eNorm.pow_const (2 : ℝ))
    (by positivity) (by positivity) (by norm_num)

theorem ennreal_mul_le_add_sq (x y : ℝ≥0∞) : x * y ≤ x ^ 2 + y ^ 2 := by
  rcases le_total x y with h | h
  · calc
      x * y ≤ y * y := by gcongr
      _ = y ^ 2 := (sq y).symm
      _ ≤ x ^ 2 + y ^ 2 := le_add_self
  · calc
      x * y ≤ x * x := by gcongr
      _ = x ^ 2 := (sq x).symm
      _ ≤ x ^ 2 + y ^ 2 := le_self_add

theorem ennreal_le_of_sq_le_sq {x y : ℝ≥0∞} (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  by_contra hnot
  have hlt : y < x := lt_of_not_ge hnot
  have hy_top : y ≠ ⊤ := ne_top_of_lt hlt
  have hx0 : x ≠ 0 := ne_zero_of_lt hlt
  by_cases hy0 : y = 0
  · subst hy0
    have hx2 : x ^ 2 ≠ 0 := by
      rw [sq]
      exact mul_ne_zero hx0 hx0
    simp [sq] at h
    exact hx0 h
  · have h1 : y * y < x * y := ENNReal.mul_lt_mul_left hy0 hy_top hlt
    have h2 : x * y ≤ x * x := by gcongr
    have h3 : y ^ 2 < x ^ 2 := by
      simpa only [sq] using lt_of_lt_of_le h1 h2
    exact not_le_of_gt h3 h

theorem eLpNorm_two_sq_eq_lintegral {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hf,
    ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
  norm_num

theorem eLpNorm_two_sq_eq_ofReal_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    eLpNorm f 2 μ ^ 2 = ENNReal.ofReal (∫ x, f x ^ 2 ∂μ) := by
  rw [eLpNorm_two_sq_eq_lintegral hf.aestronglyMeasurable,
    ofReal_integral_eq_lintegral_ofReal hf.integrable_sq
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  congr 1
  ext x
  rw [Real.eNorm_eq_ofReal_abs, sq, ← ENNReal.ofReal_mul (abs_nonneg _), abs_mul_abs_self, ← sq]

/-- Pointwise integrability on every open annulus for any strongly measurable kernel bounded on the
annulus, when `f ∈ L²(μ)` and `μ` is `ADR`. -/
theorem integrableOn_annulus_of_bdd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure (Point d)} {s C a b B : ℝ} (hμ : ADR par s C μ)
    {K : Point d → F} (hK : StronglyMeasurable K)
    (hB : ∀ z, gauge z ∈ Ioo a b → ‖K z‖ ≤ B)
    {f : Point d → ℝ} (hf : MemLp f 2 μ) (p : Point d) :
    IntegrableOn (fun q => f q • K (par p q)) {q | gauge (par p q) ∈ Ioo a b} μ := by
  let S : Set (Point d) := {q | gauge (par p q) ∈ Ioo a b}
  have hS_meas : MeasurableSet S := measurableSet_annulus measurableSet_Ioo p
  have hS_sub : S ⊆ ball par p b := fun _ hq => hq.2
  have : IsFiniteMeasure (μ.restrict S) :=
    ⟨by
      rw [Measure.restrict_apply_univ]
      exact (measure_mono hS_sub).trans_lt (hμ.measure_ball_lt_top p b)⟩
  have hf_int : Integrable f (μ.restrict S) :=
    memLp_one_iff_integrable.mp ((hf.restrict S).mono_exponent (by norm_num))
  have hK_p : AEStronglyMeasurable (fun q => K (par p q)) (μ.restrict S) :=
    (hK.comp_measurable (continuous_const.sub continuous_id).measurable).aestronglyMeasurable
  refine (hf_int.norm.const_mul B).mono' (hf_int.aestronglyMeasurable.smul hK_p) ?_
  filter_upwards [ae_restrict_mem hS_meas] with q hq
  rw [norm_smul]
  calc
    ‖f q‖ * ‖K (par p q)‖ ≤ ‖f q‖ * B :=
      mul_le_mul_of_nonneg_left (hB _ hq) (norm_nonneg _)
    _ = B * ‖f q‖ := mul_comm _ _

theorem converges_annulus_of_bdd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure (Point d)} {s C a b B : ℝ} (hμ : ADR par s C μ)
    {K : Point d → F} (hK : StronglyMeasurable K)
    (hB : ∀ z, gauge z ∈ Ioo a b → ‖K z‖ ≤ B)
    {f : Point d → ℝ} (hf : MemLp f 2 μ) :
    Converges par μ K f (Ioo a b) :=
  Filter.Eventually.of_forall (integrableOn_annulus_of_bdd hμ hK hB hf)

/-- Soft `L²` membership for any bounded strongly measurable kernel on a fixed open annulus. -/
theorem memLp_integralOn_of_bdd {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {μ : Measure (Point d)} {s C a b B : ℝ} (hμ : ADR par s C μ) (ha : 0 < a) (hab : a < b)
    {K : Point d → F} (hK : StronglyMeasurable K)
    (hB : ∀ z, gauge z ∈ Ioo a b → ‖K z‖ ≤ B)
    {f : Point d → ℝ} (hf : MemLp f 2 μ) :
    MemLp (integralOn par μ K f (Ioo a b)) 2 μ := by
  have : SigmaFinite μ := hμ.sigmaFinite
  let A : Set (Point d × Point d) := {pq | gauge (par pq.1 pq.2) ∈ Ioo a b}
  have hA : MeasurableSet A := measurableSet_annulusPair measurableSet_Ioo
  have hind_eq : ∀ p, integralOn par μ K f (Ioo a b) p =
      ∫ q, A.indicator (fun pq => f pq.2 • K (par pq.1 pq.2)) (p, q) ∂μ := by
    intro p
    let S : Set (Point d) := {q | gauge (par p q) ∈ Ioo a b}
    have hS : MeasurableSet S := measurableSet_annulus measurableSet_Ioo p
    rw [integralOn]
    change (∫ q in S, f q • K (par p q) ∂μ) = _
    rw [← integral_indicator hS]
    congr 1
  have hmeas_prod : AEStronglyMeasurable
      (A.indicator (fun pq : Point d × Point d => f pq.2 • K (par pq.1 pq.2))) (μ.prod μ) :=
    (hf.aestronglyMeasurable.comp_snd.smul
      (hK.comp_measurable
        (continuous_fst.sub continuous_snd).measurable).aestronglyMeasurable).indicator hA
  have hmeas : AEStronglyMeasurable (integralOn par μ K f (Ioo a b)) μ := by
    simpa only [← hind_eq] using hmeas_prod.integral_prod_right'
  obtain ⟨Mb, _hMb₀, hMb⟩ := hμ.exists_measure_ball_le (ha.trans hab)
  have hpt : ∀ p, ‖integralOn par μ K f (Ioo a b) p‖ₑ ^ 2 ≤
      ENNReal.ofReal B ^ 2 * ENNReal.ofReal Mb *
        ∫⁻ q, ({q | gauge (par p q) ∈ Ioo a b}).indicator (fun q => ‖f q‖ₑ ^ 2) q ∂μ := by
    intro p
    let S : Set (Point d) := {q | gauge (par p q) ∈ Ioo a b}
    have hS : MeasurableSet S := measurableSet_annulus measurableSet_Ioo p
    have hS_sub : S ⊆ ball par p b := fun _ (hq : _ ∈ S) => hq.2
    have hμS : μ S ≤ ENNReal.ofReal Mb :=
      (measure_mono hS_sub).trans (hMb p)
    have h1 : ‖integralOn par μ K f (Ioo a b) p‖ₑ ≤
        ENNReal.ofReal B * ∫⁻ q in S, ‖f q‖ₑ * ‖(1 : ℝ)‖ₑ ∂μ := by
      calc
        ‖integralOn par μ K f (Ioo a b) p‖ₑ
            ≤ ∫⁻ q in S, ‖f q • K (par p q)‖ₑ ∂μ := eNorm_integral_le_lintegral_eNorm _
        _ ≤ ∫⁻ q in S, ENNReal.ofReal B * ‖f q‖ₑ ∂μ := by
          refine setLIntegral_mono' hS fun q hq => ?_
          rw [eNorm_smul, mul_comm]
          have hK_le : ‖K (par p q)‖ₑ ≤ ENNReal.ofReal B := eNorm_le_ofReal_of_norm_le (hB _ hq)
          gcongr
        _ = ENNReal.ofReal B * ∫⁻ q in S, ‖f q‖ₑ * ‖(1 : ℝ)‖ₑ ∂μ := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          simp
    have h2 : ∫⁻ q in S, ‖f q‖ₑ * ‖(1 : ℝ)‖ₑ ∂μ ≤
        eLpNorm f 2 (μ.restrict S) * eLpNorm (fun _ : Point d => (1 : ℝ)) 2 (μ.restrict S) :=
      lintegral_eNorm_mul_le_eLpNorm_two hf.aestronglyMeasurable.restrict aestronglyMeasurable_const
    have h3 : ‖integralOn par μ K f (Ioo a b) p‖ₑ ^ 2 ≤
        ENNReal.ofReal B ^ 2 * eLpNorm f 2 (μ.restrict S) ^ 2 *
          eLpNorm (fun _ : Point d => (1 : ℝ)) 2 (μ.restrict S) ^ 2 := by
      have htot : ‖integralOn par μ K f (Ioo a b) p‖ₑ ≤
          ENNReal.ofReal B * (eLpNorm f 2 (μ.restrict S) *
            eLpNorm (fun _ : Point d => (1 : ℝ)) 2 (μ.restrict S)) :=
        h1.trans (by gcongr)
      calc
        ‖integralOn par μ K f (Ioo a b) p‖ₑ ^ 2
            ≤ (ENNReal.ofReal B * (eLpNorm f 2 (μ.restrict S) *
                eLpNorm (fun _ : Point d => (1 : ℝ)) 2 (μ.restrict S))) ^ 2 :=
          pow_le_pow_left htot 2
        _ = ENNReal.ofReal B ^ 2 * eLpNorm f 2 (μ.restrict S) ^ 2 *
              eLpNorm (fun _ : Point d => (1 : ℝ)) 2 (μ.restrict S) ^ 2 := by ring
    rw [eLpNorm_two_sq_eq_lintegral hf.aestronglyMeasurable.restrict,
      eLpNorm_two_sq_eq_lintegral aestronglyMeasurable_const] at h3
    have h_one : ∫⁻ _q in S, ‖(1 : ℝ)‖ₑ ^ 2 ∂μ = μ S := by simp
    rw [h_one, ← lintegral_indicator hS] at h3
    calc
      ‖integralOn par μ K f (Ioo a b) p‖ₑ ^ 2
          ≤ ENNReal.ofReal B ^ 2 * (∫⁻ q, S.indicator (fun q => ‖f q‖ₑ ^ 2) q ∂μ) * μ S := h3
      _ ≤ ENNReal.ofReal B ^ 2 * (∫⁻ q, S.indicator (fun q => ‖f q‖ₑ ^ 2) q ∂μ) *
            ENNReal.ofReal Mb := by gcongr
      _ = ENNReal.ofReal B ^ 2 * ENNReal.ofReal Mb *
            ∫⁻ q, S.indicator (fun q => ‖f q‖ₑ ^ 2) q ∂μ := by ring
  rw [memLp_iff]
  have hsq_lt_top : eLpNorm (integralOn par μ K f (Ioo a b)) 2 μ ^ 2 < ⊤ := by
    rw [eLpNorm_two_sq_eq_lintegral hmeas]
    have hmeas_ind : AEMeasurable
        (fun pq : Point d × Point d =>
          A.indicator (fun pq => ‖f pq.2‖ₑ ^ 2) pq) (μ.prod μ) :=
      (hf.aestronglyMeasurable.comp_snd.eNorm.pow_const 2).indicator hA
    have hL_ind : ∀ p q, ({q' | gauge (par p q') ∈ Ioo a b}).indicator
        (fun q' => ‖f q'‖ₑ ^ 2) q =
        A.indicator (fun pq => ‖f pq.2‖ₑ ^ 2) (p, q) := by
      intro p q
      let S : Set (Point d) := {q' | gauge (par p q') ∈ Ioo a b}
      change S.indicator (fun q' => ‖f q'‖ₑ ^ 2) q = _
      by_cases h : q ∈ S
      · have hpq : (p, q) ∈ A := h
        rw [indicator_of_mem hpq, indicator_of_mem h]
      · have hpq : (p, q) ∉ A := h
        rw [indicator_of_notMem hpq, indicator_of_notMem h]
    have hR_ind : ∀ q p, ({p' | gauge (par p' q) ∈ Ioo a b}).indicator
        (fun _ => ‖f q‖ₑ ^ 2) p =
        A.indicator (fun pq => ‖f pq.2‖ₑ ^ 2) (p, q) := by
      intro q p
      let S : Set (Point d) := {p' | gauge (par p' q) ∈ Ioo a b}
      change S.indicator (fun _ => ‖f q‖ₑ ^ 2) p = _
      by_cases h : p ∈ S
      · have hpq : (p, q) ∈ A := h
        rw [indicator_of_mem hpq, indicator_of_mem h]
      · have hpq : (p, q) ∉ A := h
        rw [indicator_of_notMem hpq, indicator_of_notMem h]
    have hswap : ∫⁻ p, (∫⁻ q, ({q | gauge (par p q) ∈ Ioo a b}).indicator
          (fun q => ‖f q‖ₑ ^ 2) q ∂μ) ∂μ ≤
        (∫⁻ q, ‖f q‖ₑ ^ 2 ∂μ) * ENNReal.ofReal Mb := by
      have heq1 : (∫⁻ p, (∫⁻ q, ({q | gauge (par p q) ∈ Ioo a b}).indicator
            (fun q => ‖f q‖ₑ ^ 2) q ∂μ) ∂μ) =
          ∫⁻ q, (∫⁻ p, ({p | gauge (par p q) ∈ Ioo a b}).indicator
            (fun _ => ‖f q‖ₑ ^ 2) p ∂μ) ∂μ := by
        simp_rw [hL_ind, hR_ind]
        exact lintegral_lintegral_swap hmeas_ind
      rw [heq1]
      calc
        ∫⁻ q, (∫⁻ p, ({p | gauge (par p q) ∈ Ioo a b}).indicator
            (fun _ => ‖f q‖ₑ ^ 2) p ∂μ) ∂μ
            = ∫⁻ q, ‖f q‖ₑ ^ 2 * μ {p | gauge (par q p) ∈ Ioo a b} ∂μ := by
          congr 1
          ext q
          simp_rw [gauge_par_comm _ q]
          rw [lintegral_indicator (measurableSet_annulus measurableSet_Ioo q), setLIntegral_const]
        _ ≤ ∫⁻ q, ‖f q‖ₑ ^ 2 * ENNReal.ofReal Mb ∂μ := by
          refine lintegral_mono fun q => ?_
          have hsub : {p | gauge (par q p) ∈ Ioo a b} ⊆ ball par q b :=
            fun _ (hp : _ ∈ Ioo a b) => hp.2
          have hμq : μ {p | gauge (par q p) ∈ Ioo a b} ≤ ENNReal.ofReal Mb :=
            (measure_mono hsub).trans (hMb q)
          gcongr
        _ = (∫⁻ q, ‖f q‖ₑ ^ 2 ∂μ) * ENNReal.ofReal Mb :=
          lintegral_mul_const'' _ (hf.aestronglyMeasurable.eNorm.pow_const 2)
    calc
      ∫⁻ p, ‖integralOn par μ K f (Ioo a b) p‖ₑ ^ 2 ∂μ
          ≤ ∫⁻ p, ENNReal.ofReal B ^ 2 * ENNReal.ofReal Mb *
              (∫⁻ q, ({q | gauge (par p q) ∈ Ioo a b}).indicator
                (fun q => ‖f q‖ₑ ^ 2) q ∂μ) ∂μ :=
        lintegral_mono hpt
      _ = ENNReal.ofReal B ^ 2 * ENNReal.ofReal Mb *
            ∫⁻ p, (∫⁻ q, ({q | gauge (par p q) ∈ Ioo a b}).indicator
              (fun q => ‖f q‖ₑ ^ 2) q ∂μ) ∂μ :=
        lintegral_const_mul'' _ (by
          simp_rw [hL_ind]
          exact hmeas_ind.lintegral_prod_right')
      _ ≤ ENNReal.ofReal B ^ 2 * ENNReal.ofReal Mb *
            ((∫⁻ q, ‖f q‖ₑ ^ 2 ∂μ) * ENNReal.ofReal Mb) := by
        gcongr
      _ < ⊤ := by
        rw [← eLpNorm_two_sq_eq_lintegral hf.aestronglyMeasurable]
        have hf_fin : eLpNorm f 2 μ ^ 2 < ⊤ := ENNReal.pow_lt_top hf.eLpNorm_lt_top
        exact ENNReal.mul_lt_top
          (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top) ENNReal.ofReal_lt_top)
          (ENNReal.mul_lt_top hf_fin ENNReal.ofReal_lt_top)
  by_contra htop
  rw [not_lt, top_le_iff, inhmgELpNorm_eq_eLpNorm (by norm_num)] at htop
  rw [htop] at hsq_lt_top
  simp [sq] at hsq_lt_top

/-- Joint product integrability on `μ.prod μ` for any bounded measurable scalar kernel on an open
annulus against two `L²(μ)` functions. -/
theorem integrable_annulus_prod_of_memLp {μ : Measure (Point d)} {s C a b B : ℝ}
    (hμ : ADR par s C μ) (ha : 0 < a) (hab : a < b)
    {φ : Point d → ℝ} (hφ : Measurable φ)
    (hB : ∀ z, gauge z ∈ Ioo a b → |φ z| ≤ B)
    {f g : Point d → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable
      ({pq : Point d × Point d | gauge (par pq.1 pq.2) ∈ Ioo a b}.indicator
        (fun pq => g pq.1 * (f pq.2 * φ (par pq.2 pq.1))))
      (μ.prod μ) := by
  have : SigmaFinite μ := hμ.sigmaFinite
  let A : Set (Point d × Point d) := {pq | gauge (par pq.1 pq.2) ∈ Ioo a b}
  have hA : MeasurableSet A := measurableSet_annulusPair measurableSet_Ioo
  have hmeas : AEStronglyMeasurable
      (A.indicator (fun pq : Point d × Point d => g pq.1 * (f pq.2 * φ (par pq.2 pq.1))))
      (μ.prod μ) :=
    (hg.aestronglyMeasurable.comp_fst.mul
      (hf.aestronglyMeasurable.comp_snd.mul
        (hφ.comp
          (continuous_snd.sub continuous_fst).measurable).aestronglyMeasurable)).indicator hA
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  obtain ⟨Mb, _hMb₀, hMb⟩ := hμ.exists_measure_ball_le (ha.trans hab)
  have hbound : ∀ pq : Point d × Point d,
      ‖A.indicator (fun pq => g pq.1 * (f pq.2 * φ (par pq.2 pq.1))) pq‖ₑ ≤
        ENNReal.ofReal B * A.indicator (fun pq => ‖g pq.1‖ₑ ^ 2) pq +
          ENNReal.ofReal B * A.indicator (fun pq => ‖f pq.2‖ₑ ^ 2) pq := by
    intro pq
    by_cases hpq : pq ∈ A
    · have hpq12 : gauge (par pq.1 pq.2) ∈ Ioo a b := hpq
      have hpq' : gauge (par pq.2 pq.1) ∈ Ioo a b := by
        rwa [gauge_par_comm] at hpq12
      rw [indicator_of_mem hpq, indicator_of_mem hpq, indicator_of_mem hpq, eNorm_mul, eNorm_mul]
      have hφ_le : ‖φ (par pq.2 pq.1)‖ₑ ≤ ENNReal.ofReal B :=
        eNorm_le_ofReal_of_norm_le (by simpa [Real.norm_eq_abs] using hB _ hpq')
      have hxy := ennreal_mul_le_add_sq ‖g pq.1‖ₑ ‖f pq.2‖ₑ
      calc
        ‖g pq.1‖ₑ * (‖f pq.2‖ₑ * ‖φ (par pq.2 pq.1)‖ₑ)
            ≤ ‖g pq.1‖ₑ * (‖f pq.2‖ₑ * ENNReal.ofReal B) := by gcongr
        _ = ENNReal.ofReal B * (‖g pq.1‖ₑ * ‖f pq.2‖ₑ) := by ring
        _ ≤ ENNReal.ofReal B * (‖g pq.1‖ₑ ^ 2 + ‖f pq.2‖ₑ ^ 2) := by gcongr
        _ = ENNReal.ofReal B * ‖g pq.1‖ₑ ^ 2 + ENNReal.ofReal B * ‖f pq.2‖ₑ ^ 2 :=
          mul_add _ _ _
    · simp [indicator_of_notMem hpq]
  have hmeas_g : AEMeasurable
      (fun pq : Point d × Point d => A.indicator (fun pq => ‖g pq.1‖ₑ ^ 2) pq) (μ.prod μ) :=
    (hg.aestronglyMeasurable.comp_fst.eNorm.pow_const 2).indicator hA
  have hmeas_f : AEMeasurable
      (fun pq : Point d × Point d => A.indicator (fun pq => ‖f pq.2‖ₑ ^ 2) pq) (μ.prod μ) :=
    (hf.aestronglyMeasurable.comp_snd.eNorm.pow_const 2).indicator hA
  have hg_int : ∫⁻ pq, A.indicator (fun pq => ‖g pq.1‖ₑ ^ 2) pq ∂μ.prod μ ≤
      eLpNorm g 2 μ ^ 2 * ENNReal.ofReal Mb := by
    rw [lintegral_prod _ hmeas_g, eLpNorm_two_sq_eq_lintegral hg.aestronglyMeasurable,
      ← lintegral_mul_const'' _ (hg.aestronglyMeasurable.eNorm.pow_const 2)]
    refine lintegral_mono fun p => ?_
    let S : Set (Point d) := {q | gauge (par p q) ∈ Ioo a b}
    have heq : (fun q => A.indicator (fun pq : Point d × Point d => ‖g pq.1‖ₑ ^ 2) (p, q)) =
        S.indicator (fun _ => ‖g p‖ₑ ^ 2) := by
      ext q
      by_cases h : q ∈ S
      · have hpq : (p, q) ∈ A := h
        rw [indicator_of_mem hpq, indicator_of_mem h]
      · have hpq : (p, q) ∉ A := h
        rw [indicator_of_notMem hpq, indicator_of_notMem h]
    rw [heq, lintegral_indicator (measurableSet_annulus measurableSet_Ioo p), setLIntegral_const]
    have hμS : μ S ≤ ENNReal.ofReal Mb :=
      (measure_mono (fun _ (hq : _ ∈ S) => hq.2)).trans (hMb p)
    gcongr
  have hf_int : ∫⁻ pq, A.indicator (fun pq => ‖f pq.2‖ₑ ^ 2) pq ∂μ.prod μ ≤
      eLpNorm f 2 μ ^ 2 * ENNReal.ofReal Mb := by
    rw [lintegral_prod_symm _ hmeas_f, eLpNorm_two_sq_eq_lintegral hf.aestronglyMeasurable,
      ← lintegral_mul_const'' _ (hf.aestronglyMeasurable.eNorm.pow_const 2)]
    refine lintegral_mono fun q => ?_
    let S : Set (Point d) := {p | gauge (par q p) ∈ Ioo a b}
    have heq : (fun p => A.indicator (fun pq : Point d × Point d => ‖f pq.2‖ₑ ^ 2) (p, q)) =
        S.indicator (fun _ => ‖f q‖ₑ ^ 2) := by
      ext p
      by_cases h : p ∈ S
      · have h_mem : gauge (par q p) ∈ Ioo a b := h
        have hpq : (p, q) ∈ A := by
          change gauge (par p q) ∈ Ioo a b
          rwa [gauge_par_comm]
        rw [indicator_of_mem hpq, indicator_of_mem h]
      · have h_nmem : gauge (par q p) ∉ Ioo a b := h
        have hpq : (p, q) ∉ A := by
          change gauge (par p q) ∉ Ioo a b
          rwa [gauge_par_comm]
        rw [indicator_of_notMem hpq, indicator_of_notMem h]
    rw [heq, lintegral_indicator (measurableSet_annulus measurableSet_Ioo q), setLIntegral_const]
    have hμS : μ S ≤ ENNReal.ofReal Mb :=
      (measure_mono (fun _ (hp : _ ∈ S) => hp.2)).trans (hMb q)
    gcongr
  calc
    ∫⁻ pq, ‖A.indicator (fun pq => g pq.1 * (f pq.2 * φ (par pq.2 pq.1))) pq‖ₑ ∂μ.prod μ
        ≤ ∫⁻ pq, (ENNReal.ofReal B * A.indicator (fun pq => ‖g pq.1‖ₑ ^ 2) pq +
            ENNReal.ofReal B * A.indicator (fun pq => ‖f pq.2‖ₑ ^ 2) pq) ∂μ.prod μ :=
      lintegral_mono hbound
    _ = ENNReal.ofReal B * (∫⁻ pq, A.indicator (fun pq => ‖g pq.1‖ₑ ^ 2) pq ∂μ.prod μ) +
          ENNReal.ofReal B * (∫⁻ pq, A.indicator (fun pq => ‖f pq.2‖ₑ ^ 2) pq ∂μ.prod μ) := by
      rw [lintegral_add_left' (hmeas_g.const_mul _),
        lintegral_const_mul'' _ hmeas_g, lintegral_const_mul'' _ hmeas_f]
    _ ≤ ENNReal.ofReal B * (eLpNorm g 2 μ ^ 2 * ENNReal.ofReal Mb) +
          ENNReal.ofReal B * (eLpNorm f 2 μ ^ 2 * ENNReal.ofReal Mb) := by
      gcongr
    _ < ⊤ := by
      refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
      · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top (ENNReal.pow_lt_top hg.eLpNorm_lt_top) ENNReal.ofReal_lt_top)
      · exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
          (ENNReal.mul_lt_top (ENNReal.pow_lt_top hf.eLpNorm_lt_top) ENNReal.ofReal_lt_top)

/-- Componentwise scalar transposition of `backwardHeat` against `forwardHeat` on any open annulus
via Fubini's theorem for `f, g ∈ L²(μ)`. -/
theorem integral_mul_integralOn_backwardHeat_coord
    {μ : Measure (Point d)} {s C a b : ℝ}
    (hs : 0 < s) (hμ : ADR par s C μ) (ha : 0 < a) (hab : a < b)
    {f g : Point d → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (i : Fin d) :
    ∫ p, g p * (integralOn par μ (backwardHeat s) f (Ioo a b) p i) ∂μ =
      ∫ q, f q * (integralOn par μ (forwardHeat s) g (Ioo a b) q i) ∂μ := by
  have : SigmaFinite μ := hμ.sigmaFinite
  let B := heatSizeConst s * a ^ (-s)
  let φ : Point d → ℝ := fun z => forwardHeat s z i
  have hφ_meas : Measurable φ :=
    (EuclideanSpace.proj i).continuous.measurable.comp (stronglyMeasurable_forwardHeat s).measurable
  have hφ_bdd : ∀ z, gauge z ∈ Ioo a b → |φ z| ≤ B := by
    intro z hz
    calc
      |forwardHeat s z i| ≤ ‖forwardHeat s z‖ := PiLp.norm_apply_le (forwardHeat s z) i
      _ ≤ B := norm_forwardHeat_le_of_le_gauge hs ha hz.1.le
  let A : Set (Point d × Point d) := {pq | gauge (par pq.1 pq.2) ∈ Ioo a b}
  have hΦ_int : Integrable
      (A.indicator (fun pq : Point d × Point d => g pq.1 * (f pq.2 * φ (par pq.2 pq.1))))
      (μ.prod μ) :=
    integrable_annulus_prod_of_memLp hμ ha hab hφ_meas hφ_bdd hf hg
  have hswap := integral_integral_swap (f := fun p q =>
    A.indicator (fun pq : Point d × Point d => g pq.1 * (f pq.2 * φ (par pq.2 pq.1))) (p, q)) hΦ_int
  have hL : ∀ p, (∫ q, A.indicator
        (fun pq : Point d × Point d => g pq.1 * (f pq.2 * φ (par pq.2 pq.1))) (p, q) ∂μ) =
      g p * (integralOn par μ (backwardHeat s) f (Ioo a b) p i) := by
    intro p
    let S : Set (Point d) := {q | gauge (par p q) ∈ Ioo a b}
    have hS : MeasurableSet S := measurableSet_annulus measurableSet_Ioo p
    have hind : (fun q => A.indicator
          (fun pq : Point d × Point d => g pq.1 * (f pq.2 * φ (par pq.2 pq.1))) (p, q)) =
        S.indicator (fun q => g p * (f q * φ (par q p))) := by
      ext q
      by_cases h : q ∈ S
      · have hpq : (p, q) ∈ A := h
        rw [indicator_of_mem hpq, indicator_of_mem h]
      · have hpq : (p, q) ∉ A := h
        rw [indicator_of_notMem hpq, indicator_of_notMem h]
    have hint_bwd : IntegrableOn (fun q => f q • backwardHeat s (par p q)) S μ :=
      integrableOn_annulus_of_bdd hμ (stronglyMeasurable_backwardHeat s)
        (fun _ hz => norm_backwardHeat_le_of_le_gauge hs ha hz.1.le) hf p
    have hproj := (EuclideanSpace.proj i : StrongDual ℝ (Space d)).integral_comp_comm hint_bwd
    rw [hind, integral_indicator hS, integral_const_mul]
    congr 1
    change (∫ q in S, f q * φ (par q p) ∂μ) =
      (EuclideanSpace.proj i : StrongDual ℝ (Space d)) (∫ q in S, f q • backwardHeat s (par p q) ∂μ)
    rw [← hproj]
    congr 1
    ext q
    simp [φ, backwardHeat_par]
  have hR : ∀ q, (∫ p, A.indicator
        (fun pq : Point d × Point d => g pq.1 * (f pq.2 * φ (par pq.2 pq.1))) (p, q) ∂μ) =
      f q * (integralOn par μ (forwardHeat s) g (Ioo a b) q i) := by
    intro q
    let S : Set (Point d) := {p | gauge (par q p) ∈ Ioo a b}
    have hS : MeasurableSet S := measurableSet_annulus measurableSet_Ioo q
    have hind : (fun p => A.indicator
          (fun pq : Point d × Point d => g pq.1 * (f pq.2 * φ (par pq.2 pq.1))) (p, q)) =
        S.indicator (fun p => f q * (g p * φ (par q p))) := by
      ext p
      by_cases h : p ∈ S
      · have hpq : (p, q) ∈ A := by
          change gauge (par p q) ∈ Ioo a b
          have h' : gauge (par q p) ∈ Ioo a b := h
          rwa [gauge_par_comm]
        rw [indicator_of_mem hpq, indicator_of_mem h]
        ring
      · have hpq : (p, q) ∉ A := by
          change gauge (par p q) ∉ Ioo a b
          have h' : gauge (par q p) ∉ Ioo a b := h
          rwa [gauge_par_comm]
        rw [indicator_of_notMem hpq, indicator_of_notMem h]
    have hint_fwd : IntegrableOn (fun p => g p • forwardHeat s (par q p)) S μ :=
      integrableOn_annulus_of_bdd hμ (stronglyMeasurable_forwardHeat s)
        (fun _ hz => norm_forwardHeat_le_of_le_gauge hs ha hz.1.le) hg q
    have hproj := (EuclideanSpace.proj i : StrongDual ℝ (Space d)).integral_comp_comm hint_fwd
    rw [hind, integral_indicator hS, integral_const_mul]
    exact congrArg (f q * ·) hproj
  simpa only [hL, hR] using hswap

/-- Quantitative bounded bilinear inequality for each coordinate of `backwardHeat` on `L²(μ)`
(including in particular compactly supported bounded or finitely supported tests). -/
theorem eNorm_integral_mul_integralOn_backwardHeat_coord_le
    {μ : Measure (Point d)} {s C M a b : ℝ}
    (hs : 0 < s) (hμ : ADR par s C μ) (ha : 0 < a) (hab : a < b)
    (hfwd : Annular par μ (forwardHeat s) M)
    {f g : Point d → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (i : Fin d) :
    ‖∫ p, g p * (integralOn par μ (backwardHeat s) f (Ioo a b) p i) ∂μ‖ₑ ≤
      ENNReal.ofReal M * eLpNorm f 2 μ * eLpNorm g 2 μ := by
  rw [integral_mul_integralOn_backwardHeat_coord hs hμ ha hab hf hg i]
  obtain ⟨_, hTg_mem, hTg_bound⟩ := hfwd a b ha hab g hg
  calc
    ‖∫ q, f q * (integralOn par μ (forwardHeat s) g (Ioo a b) q i) ∂μ‖ₑ
        ≤ ∫⁻ q, ‖f q * (integralOn par μ (forwardHeat s) g (Ioo a b) q i)‖ₑ ∂μ :=
      eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ q, ‖f q‖ₑ * ‖integralOn par μ (forwardHeat s) g (Ioo a b) q‖ₑ ∂μ := by
      refine lintegral_mono fun q => ?_
      rw [eNorm_mul]
      have hcoord_le :
          ‖integralOn par μ (forwardHeat s) g (Ioo a b) q i‖ₑ ≤
            ‖integralOn par μ (forwardHeat s) g (Ioo a b) q‖ₑ := by
        rw [eNorm_eq_ofReal_norm, eNorm_eq_ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le _ i)
      gcongr
    _ ≤ eLpNorm f 2 μ * eLpNorm (integralOn par μ (forwardHeat s) g (Ioo a b)) 2 μ :=
      lintegral_eNorm_mul_le_eLpNorm_two hf.aestronglyMeasurable hTg_mem.aestronglyMeasurable
    _ ≤ eLpNorm f 2 μ * (ENNReal.ofReal M * eLpNorm g 2 μ) := by
      gcongr
    _ = ENNReal.ofReal M * eLpNorm f 2 μ * eLpNorm g 2 μ := by ring

/-- Quantitative bounded bilinear inequality for each coordinate of `backwardHeat` on `L²(μ)`,
stated with real absolute values and `L²` norms. -/
theorem abs_integral_mul_integralOn_backwardHeat_coord_le
    {μ : Measure (Point d)} {s C M a b : ℝ}
    (hs : 0 < s) (hμ : ADR par s C μ) (hM : 0 ≤ M) (ha : 0 < a) (hab : a < b)
    (hfwd : Annular par μ (forwardHeat s) M)
    {f g : Point d → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (i : Fin d) :
    |∫ p, g p * (integralOn par μ (backwardHeat s) f (Ioo a b) p i) ∂μ| ≤
      M * (eLpNorm f 2 μ).toReal * (eLpNorm g 2 μ).toReal := by
  have h := eNorm_integral_mul_integralOn_backwardHeat_coord_le hs hμ ha hab hfwd hf hg i
  rw [Real.eNorm_eq_ofReal_abs,
    ← ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne,
    ← ENNReal.ofReal_toReal hg.eLpNorm_lt_top.ne,
    ← ENNReal.ofReal_mul hM,
    ← ENNReal.ofReal_mul (mul_nonneg hM ENNReal.toReal_nonneg)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

/-! ### Deduction of `Annular` for `backwardHeat` and `evenHeat` -/

/-- Pointwise decomposition of `integralOn` for `evenHeat s` on every open annulus. -/
theorem integralOn_evenHeat_eq_sub {μ : Measure (Point d)} {s C a b : ℝ}
    (hs : 0 < s) (hμ : ADR par s C μ) (ha : 0 < a) (_hab : a < b)
    {f : Point d → ℝ} (hf : MemLp f 2 μ) (p : Point d) :
    integralOn par μ (evenHeat s) f (Ioo a b) p =
      integralOn par μ (forwardHeat s) f (Ioo a b) p -
        integralOn par μ (backwardHeat s) f (Ioo a b) p := by
  have hint_fwd : IntegrableOn (fun q => f q • forwardHeat s (par p q))
      {q | gauge (par p q) ∈ Ioo a b} μ :=
    integrableOn_annulus_of_bdd hμ (stronglyMeasurable_forwardHeat s)
      (fun _ hz => norm_forwardHeat_le_of_le_gauge hs ha hz.1.le) hf p
  have hint_bwd : IntegrableOn (fun q => f q • backwardHeat s (par p q))
      {q | gauge (par p q) ∈ Ioo a b} μ :=
    integrableOn_annulus_of_bdd hμ (stronglyMeasurable_backwardHeat s)
      (fun _ hz => norm_backwardHeat_le_of_le_gauge hs ha hz.1.le) hf p
  simp only [integralOn]
  rw [← integral_sub hint_fwd hint_bwd]
  congr 1
  ext q
  rw [evenHeat_par, ← backwardHeat_par s p q, smul_sub]

/-- Subtraction of two `Annular` kernels with nonnegative constants is `Annular` with the sum of
constants. -/
theorem annular_sub {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {δ : Diff d} {μ : Measure (Point d)} {K₁ K₂ : Point d → F} {M₁ M₂ : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂)
    (h₁ : Annular δ μ K₁ M₁) (h₂ : Annular δ μ K₂ M₂) :
    Annular δ μ (K₁ - K₂) (M₁ + M₂) := by
  intro a b ha hab f hf
  obtain ⟨hc₁, hm₁, hb₁⟩ := h₁ a b ha hab f hf
  obtain ⟨hc₂, hm₂, hb₂⟩ := h₂ a b ha hab f hf
  have hconv : Converges δ μ (K₁ - K₂) f (Ioo a b) := by
    filter_upwards [hc₁, hc₂] with p hp₁ hp₂
    convert hp₁.sub hp₂ using 1
    ext q
    simp [smul_sub]
  have h_eq : (integralOn δ μ K₁ f (Ioo a b) - integralOn δ μ K₂ f (Ioo a b)) =ᵐ[μ]
      integralOn δ μ (K₁ - K₂) f (Ioo a b) := by
    filter_upwards [hc₁, hc₂] with p hp₁ hp₂
    simp only [Pi.sub_apply, integralOn, smul_sub]
    exact (integral_sub hp₁ hp₂).symm
  refine ⟨hconv, (hm₁.sub hm₂).ae_eq h_eq, ?_⟩
  rw [← eLpNorm_congr_ae h_eq]
  calc
    eLpNorm (integralOn δ μ K₁ f (Ioo a b) - integralOn δ μ K₂ f (Ioo a b)) 2 μ
        ≤ eLpNorm (integralOn δ μ K₁ f (Ioo a b)) 2 μ +
            eLpNorm (integralOn δ μ K₂ f (Ioo a b)) 2 μ :=
      eLpNorm_sub_le (by norm_num)
    _ ≤ ENNReal.ofReal M₁ * eLpNorm f 2 μ + ENNReal.ofReal M₂ * eLpNorm f 2 μ :=
      add_le_add hb₁ hb₂
    _ = (ENNReal.ofReal M₁ + ENNReal.ofReal M₂) * eLpNorm f 2 μ := (add_mul _ _ _).symm
    _ = ENNReal.ofReal (M₁ + M₂) * eLpNorm f 2 μ := by rw [ENNReal.ofReal_add hM₁ hM₂]

/-- Annular `L²` boundedness of `forwardHeat s` with constant `M` implies annular `L²` boundedness
of the reflected kernel `backwardHeat s` with constant `√d * M`. -/
theorem annular_backwardHeat_of_forwardHeat {μ : Measure (Point d)} {s C M : ℝ}
    (hs : 0 < s) (hμ : ADR par s C μ) (_hM : 0 ≤ M)
    (hfwd : Annular par μ (forwardHeat s) M) :
    Annular par μ (backwardHeat s) (Real.sqrt d * M) := by
  intro a b ha hab f hf
  have hconv : Converges par μ (backwardHeat s) f (Ioo a b) :=
    converges_annulus_of_bdd hμ (stronglyMeasurable_backwardHeat s)
      (fun _ hz => norm_backwardHeat_le_of_le_gauge hs ha hz.1.le) hf
  have hmem : MemLp (integralOn par μ (backwardHeat s) f (Ioo a b)) 2 μ :=
    memLp_integralOn_of_bdd hμ ha hab (stronglyMeasurable_backwardHeat s)
      (fun _ hz => norm_backwardHeat_le_of_le_gauge hs ha hz.1.le) hf
  refine ⟨hconv, hmem, ?_⟩
  let Tf := integralOn par μ (backwardHeat s) f (Ioo a b)
  have hcoord : ∀ i : Fin d,
      eLpNorm (fun p => Tf p i) 2 μ ≤ ENNReal.ofReal M * eLpNorm f 2 μ := by
    intro i
    let gi : Point d → ℝ := fun p => Tf p i
    have hgi_mem : MemLp gi 2 μ :=
      (EuclideanSpace.proj i : StrongDual ℝ (Space d)).comp_memLp' hmem
    have hsq : eLpNorm gi 2 μ ^ 2 ≤
        ENNReal.ofReal M * eLpNorm f 2 μ * eLpNorm gi 2 μ := by
      rw [eLpNorm_two_sq_eq_ofReal_integral hgi_mem]
      have hpair := eNorm_integral_mul_integralOn_backwardHeat_coord_le
        hs hμ ha hab hfwd hf hgi_mem i
      have hrew : (∫ p, gi p ^ 2 ∂μ) = ∫ p, gi p * (Tf p i) ∂μ := by
        congr 1; ext p; ring
      rw [hrew]
      exact (ofReal_le_eNorm_real _).trans hpair
    change eLpNorm gi 2 μ ≤ ENNReal.ofReal M * eLpNorm f 2 μ
    by_cases h0 : eLpNorm gi 2 μ = 0
    · rw [h0]
      exact zero_le
    · exact (ENNReal.mul_le_mul_iff_left h0 hgi_mem.eLpNorm_lt_top.ne).mp (by simpa [sq] using hsq)
  apply ennreal_le_of_sq_le_sq
  rw [eLpNorm_two_sq_eq_lintegral hmem.aestronglyMeasurable]
  have hpt_norm : ∀ p, ‖Tf p‖ₑ ^ 2 = ∑ i : Fin d, ‖Tf p i‖ₑ ^ 2 := by
    intro p
    have h1 : ‖Tf p‖ₑ ^ 2 = ENNReal.ofReal (‖Tf p‖ ^ 2) := by
      rw [eNorm_eq_ofReal_norm, sq, ← ENNReal.ofReal_mul (norm_nonneg _), ← sq]
    rw [h1, EuclideanSpace.real_norm_sq_eq,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    congr 1
    ext i
    rw [Real.eNorm_eq_ofReal_abs, sq (ENNReal.ofReal _),
      ← ENNReal.ofReal_mul (abs_nonneg _), abs_mul_abs_self, ← sq]
  change (∫⁻ p, ‖Tf p‖ₑ ^ 2 ∂μ) ≤ _
  simp_rw [hpt_norm]
  have hmeas_i : ∀ i : Fin d, AEMeasurable (fun p => ‖Tf p i‖ₑ ^ 2) μ := by
    intro i
    have hgi : MemLp (fun p => Tf p i) 2 μ :=
      (EuclideanSpace.proj i : StrongDual ℝ (Space d)).comp_memLp' hmem
    exact hgi.aestronglyMeasurable.eNorm.pow_const 2
  have hsum_eq : (∫⁻ p, ∑ i : Fin d, ‖Tf p i‖ₑ ^ 2 ∂μ) =
      ∑ i : Fin d, ∫⁻ p, ‖Tf p i‖ₑ ^ 2 ∂μ := by
    classical
    have haux : ∀ s : Finset (Fin d),
        (∫⁻ p, ∑ i ∈ s, ‖Tf p i‖ₑ ^ 2 ∂μ) = ∑ i ∈ s, ∫⁻ p, ‖Tf p i‖ₑ ^ 2 ∂μ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i₀ s hi₀ ih =>
        simp_rw [Finset.sum_insert hi₀]
        rw [lintegral_add_left' (hmeas_i i₀), ih]
    exact haux Finset.univ
  rw [hsum_eq]
  calc
    ∑ i : Fin d, ∫⁻ p, ‖Tf p i‖ₑ ^ 2 ∂μ
        = ∑ i : Fin d, eLpNorm (fun p => Tf p i) 2 μ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have hgi : MemLp (fun p => Tf p i) 2 μ :=
        (EuclideanSpace.proj i : StrongDual ℝ (Space d)).comp_memLp' hmem
      exact (eLpNorm_two_sq_eq_lintegral hgi.aestronglyMeasurable).symm
    _ ≤ ∑ _i : Fin d, (ENNReal.ofReal M * eLpNorm f 2 μ) ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left (hcoord i) 2
    _ = (d : ℝ≥0∞) * (ENNReal.ofReal M * eLpNorm f 2 μ) ^ 2 := by simp
    _ = (ENNReal.ofReal (Real.sqrt d * M) * eLpNorm f 2 μ) ^ 2 := by
      have hd : (d : ℝ≥0∞) = ENNReal.ofReal (Real.sqrt d) ^ 2 := by
        rw [sq, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← sq,
          Real.sq_sqrt (Nat.cast_nonneg d), ENNReal.ofReal_natCast]
      rw [hd, ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
      ring

/-- Annular `L²` boundedness of `forwardHeat s` with constant `M ≥ 0` implies annular `L²`
boundedness of `evenHeat s` with constant `(1 + √d) * M`, for any `s > 0`. -/
theorem annular_evenHeat_of_forwardHeat' {μ : Measure (Point d)} {s C M : ℝ}
    (hs₀ : 0 < s) (hμ : ADR par s C μ) (hM : 0 ≤ M)
    (hfwd : Annular par μ (forwardHeat s) M) :
    Annular par μ (evenHeat s) ((1 + Real.sqrt d) * M) := by
  have hbwd : Annular par μ (backwardHeat s) (Real.sqrt d * M) :=
    annular_backwardHeat_of_forwardHeat hs₀ hμ hM hfwd
  have hsub := annular_sub hM (mul_nonneg (Real.sqrt_nonneg _) hM) hfwd hbwd
  rw [← evenHeat_eq_sub_backwardHeat s] at hsub
  convert hsub using 1
  ring

/-- Theorem 1.1 (time symmetrization): for an `s`-ADR measure with `0 < s < d + 2` and `M > 0`,
uniform `L²` boundedness of the open-annulus truncations of `forwardHeat s` with constant `M`
implies uniform `L²` boundedness of the open-annulus truncations of `evenHeat s` with explicit
constant `(1 + √d) * M`, depending only on `d` and `M`. -/
theorem annular_evenHeat_of_forwardHeat {μ : Measure (Point d)} {s C M : ℝ}
    (hs₀ : 0 < s) (_hs : s < d + 2) (hμ : ADR par s C μ) (hM : 0 < M)
    (hfwd : Annular par μ (forwardHeat s) M) :
    Annular par μ (evenHeat s) ((1 + Real.sqrt d) * M) :=
  annular_evenHeat_of_forwardHeat' hs₀ hμ hM.le hfwd

/-- Quantitative bounded bilinear inequality for the vector-valued open-annulus operator of
`evenHeat s` paired against any `G ∈ L²(μ; Space d)`. -/
theorem eNorm_integral_inner_integralOn_evenHeat_le
    {μ : Measure (Point d)} {s C M a b : ℝ}
    (hs₀ : 0 < s) (hμ : ADR par s C μ) (hM : 0 ≤ M) (ha : 0 < a) (hab : a < b)
    (hfwd : Annular par μ (forwardHeat s) M)
    {f : Point d → ℝ} {G : Point d → Space d}
    (hf : MemLp f 2 μ) (hG : MemLp G 2 μ) :
    ‖∫ p, inner ℝ (G p) (integralOn par μ (evenHeat s) f (Ioo a b) p) ∂μ‖ₑ ≤
      ENNReal.ofReal ((1 + Real.sqrt d) * M) * eLpNorm f 2 μ * eLpNorm G 2 μ := by
  have heven := annular_evenHeat_of_forwardHeat' hs₀ hμ hM hfwd
  obtain ⟨_, hTf_mem, hTf_bound⟩ := heven a b ha hab f hf
  calc
    ‖∫ p, inner ℝ (G p) (integralOn par μ (evenHeat s) f (Ioo a b) p) ∂μ‖ₑ
        ≤ ∫⁻ p, ‖inner ℝ (G p) (integralOn par μ (evenHeat s) f (Ioo a b) p)‖ₑ ∂μ :=
      eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ p, ‖G p‖ₑ * ‖integralOn par μ (evenHeat s) f (Ioo a b) p‖ₑ ∂μ := by
      refine lintegral_mono fun p => ?_
      rw [eNorm_eq_ofReal_norm, eNorm_eq_ofReal_norm, eNorm_eq_ofReal_norm,
        ← ENNReal.ofReal_mul (norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm _ _)
    _ ≤ eLpNorm G 2 μ * eLpNorm (integralOn par μ (evenHeat s) f (Ioo a b)) 2 μ :=
      lintegral_eNorm_mul_le_eLpNorm_two hG.aestronglyMeasurable hTf_mem.aestronglyMeasurable
    _ ≤ eLpNorm G 2 μ * (ENNReal.ofReal ((1 + Real.sqrt d) * M) * eLpNorm f 2 μ) := by
      gcongr
    _ = ENNReal.ofReal ((1 + Real.sqrt d) * M) * eLpNorm f 2 μ * eLpNorm G 2 μ := by ring

theorem evenHeat_constant_pos (d : ℕ) {M : ℝ} (hM : 0 < M) :
    0 < (1 + Real.sqrt d) * M := by
  have : 0 ≤ Real.sqrt d := Real.sqrt_nonneg _
  positivity

end Parabolic
