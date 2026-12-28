-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Contact
public import Parabolic.ScalarPiece
public import Parabolic.AnnularScale

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section
namespace Parabolic
variable {d : ℕ} {s C a b r M : ℝ} {μ ν : Measure (Point d)}
  {x y : Point d} {e : Space d}

def window (a b : ℝ) (q : Point d) : ℝ :=
  χ (gauge q / a) * χ (3 - 2 * gauge q / b)

theorem window_range (a b : ℝ) (q : Point d) : window a b q ∈ Icc (0:ℝ) 1 :=
  ⟨mul_nonneg (χ_nonneg _) (χ_nonneg _),
    (mul_le_of_le_one_left (χ_nonneg _) (χ_le_one _)).trans (χ_le_one _)⟩

theorem window_small (ha : 0 < a) (b : ℝ) (h : gauge x ≤ a) : window a b x = 0 := by
  rw [window,χ_eq_zero ((div_le_one ha).mpr h),zero_mul]

theorem window_large (a : ℝ) (hb : 0 < b) (h : b ≤ gauge x) : window a b x = 0 := by
  have ht : 2 ≤ 2*gauge x / b := (le_div_iff₀ hb).mpr (by linarith)
  rw [window,χ_eq_zero (by linarith : 3 - 2*gauge x / b ≤ 1),mul_zero]

theorem window_middle (ha : 0 < a) (hb : 0 < b) (hl : 2*a ≤ gauge x)
    (hu : 2*gauge x ≤ b) : window a b x = 1 := by
  have ht := (div_le_one hb).mpr hu
  rw [window,χ_eq_one ((le_div_iff₀ ha).mpr hl),
    χ_eq_one (by linarith : 2 ≤ 3 - 2*gauge x / b),mul_one]

def heatTest (s a b : ℝ) (e : Space d) (q : Point d) : ℝ :=
  window a b q * inner ℝ e (evenHeat s q)

theorem heatTest_continuous (hs : 0 < s) (ha : 0 < a) (b : ℝ) (e : Space d) :
    Continuous (heatTest s a b e) := by
  obtain ⟨F,hF⟩ := EvenLimit.heat_extension (d := d) hs a ha
  have he : heatTest s a b e = fun q => window a b q * inner ℝ e (F q) := by
    funext q
    rcases le_or_gt (gauge q) a with h | h
    · simp [heatTest,window_small ha b h]
    · rw [heatTest,hF q h]
  rw [he]
  have hχ := contDiff_χ.continuous
  have hw : Continuous (window a b : Point d → ℝ) :=
    (hχ.comp (continuous_gauge.div_const _)).mul (hχ.comp
      (continuous_const.sub ((continuous_const.mul continuous_gauge).div_const _)))
  exact hw.mul (continuous_const.inner F.continuous)

theorem heatTest_compact (s a : ℝ) (hb : 0 < b) (e : Space d) :
    HasCompactSupport (heatTest s a b e) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall_par 0 b)
  intro q hq
  change gauge (par 0 q) ≤ b
  rw [par,zero_sub,gauge_neg]
  exact le_of_not_gt fun h => hq (by simp [heatTest,window_large a hb h.le])

/-- A bound on continuous annular tests centered at the indicated point. -/
def HeatControlAt (μ : Measure (Point d)) (s M : ℝ) (p : Point d) : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → ∀ e : Space d,
    |∫ q, heatTest s a b e (par q p) ∂μ| ≤ M * ‖e‖

def HeatControl (μ : Measure (Point d)) (s M : ℝ) : Prop :=
  ∀ p ∈ μ.support, HeatControlAt μ s M p

theorem window_scale (a b : ℝ) (hr : 0 < r) (q : Point d) :
    window a b (scale r⁻¹ q) = window (r*a) (r*b) q := by
  unfold window
  rw [gauge_scale (inv_pos.mpr hr)]
  simp only [div_eq_mul_inv,mul_inv_rev]
  congr 2 <;> ring

theorem heatTest_normalize (hs : 0 < s) (ha : 0 < a) (b : ℝ) (e : Space d)
    (μ : Measure (Point d)) (hr : 0 < r) (p x : Point d) :
    (∫ q, heatTest s a b e (par q (normalizeMap par p r x)) ∂normalizeMeasure par s μ p r) =
      ∫ q, heatTest s (r*a) (r*b) e (par q x) ∂μ := by
  have hc : Continuous (fun q => heatTest s a b e (par q (normalizeMap par p r x))) :=
    (heatTest_continuous hs ha b e).comp (continuous_id.sub continuous_const)
  rw [par_homogeneous.integral_normalizeMeasure hr s μ p hc, ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun q => ?_
  have he : par (normalizeMap par p r q) (normalizeMap par p r x) = scale r⁻¹ (par q x) := by
    rw [normalizeMap,normalizeMap,par_homogeneous.dilate,par_homogeneous.translate]
  dsimp only
  rw [he,heatTest,window_scale _ _ hr,evenHeat_scale _ (inv_pos.mpr hr),
    real_inner_smul_right,Real.inv_rpow hr.le,heatTest]
  have hpos : 0 < r^(-s) := by positivity
  field_simp

theorem HeatControl.normalize (h : HeatControl μ s M) (hs : 0 < s) (hr : 0 < r)
    (p : Point d) : HeatControl (normalizeMeasure par s μ p r) s M := by
  intro z hz a b ha hab e
  rw [par_homogeneous.support_normalizeMeasure par_invertibleTranslations hr] at hz
  obtain ⟨x,hx,rfl⟩ := hz
  rw [heatTest_normalize hs ha b e μ hr]
  exact h x hx _ _ (mul_pos hr ha) (mul_lt_mul_of_pos_left hab hr) e

theorem HeatControl.weak_limit {ρ : ℕ → Measure (Point d)} (hs : 0 < s)
    (hρ : ∀ j, ADR par s C (ρ j)) (hν : ν.Regular) (hw : Inputs.WeakOn ρ ν univ)
    (hh : ∀ j, HeatControl (ρ j) s M) :
    HeatControl ν s M := by
  intro p hp a b ha hab e
  obtain ⟨x,hx,ht⟩ := weakOn_support_approx_global hρ hν hw p hp
  have hlim := hw.tendsto_moving_test par_homogeneous par_invertibleTranslations zero_lt_one
    ht (fun j => (hρ j).regular) (mass_compact_uniform hs hρ)
    (heatTest_continuous hs ha b e) (heatTest_compact s a (ha.trans hab) e) (subset_univ _)
  have he (p q : Point d) : normalizeMap par p 1 q = par q p := by simp [normalizeMap,scale]
  simp only [he] at hlim
  exact le_of_tendsto hlim.abs (Eventually.of_forall fun j => hh j _ (hx j) a b ha hab e)

end Parabolic
