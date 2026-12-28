-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.InnerError
public import Parabolic.BulkPair

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d : ℕ} {s G F L h a b : ℝ} {μ : Measure (Point d)} {v g : Point d → ℝ}

namespace OuterWindow

private theorem outer_continuous (b : ℝ) : Continuous (outerFactor b : Point d → ℝ) :=
  contDiff_χ.continuous.comp
    (continuous_const.sub ((continuous_const.mul continuous_gauge).div_const b))

/-- The part of the outer factor removed by the inner cutoff. -/
def weight (a b : ℝ) (z : Point d × Point d) : ℝ :=
  outerFactor b (par z.1 z.2) - window a b (par z.1 z.2)

theorem weight_measurable (a b : ℝ) : Measurable (weight (d := d) a b) :=
  ((outer_continuous b).sub (continuous_window a b)).measurable.comp measurable_uncurry_par

theorem weight_bound (a b : ℝ) (p q : Point d) : |weight a b (p,q)| ≤ 1 := by
  have ho : outerFactor b (par p q) ∈ Icc (0:ℝ) 1 := ⟨χ_nonneg _, χ_le_one _⟩
  have hw := window_range a b (par p q)
  change |outerFactor b (par p q) - window a b (par p q)| ≤ 1
  exact abs_le.mpr ⟨by linarith [ho.1, hw.2], by linarith [ho.2, hw.1]⟩

theorem weight_zero (ha : 0 < a) (b : ℝ) (p q : Point d)
    (hpq : 2*a ≤ gauge (par p q)) : weight a b (p,q) = 0 := by
  change outerFactor b (par p q) - window a b (par p q) = 0
  rw [window, χ_eq_one ((le_div_iff₀ ha).mpr hpq), one_mul, outerFactor, sub_self]

/-- The restriction radius 2b contains the whole window pairing. Both
integrals are absolutely convergent before subtracting their multipliers. -/
theorem sub_le_lintegral (hs : 0 < s) (hG : 0 < G) (hμ : μ.Regular)
    (hgrowth : ∀ x r, 0 < r → μ (ball par x r) ≤ ENNReal.ofReal (G * r^s))
    (hv : Continuous v) (hg : Continuous g) (hF : 0 < F) (hL : 0 < L)
    (hlv : ∀ p q, |v p - v q| ≤ F * gauge (par p q))
    (hlg : ∀ p q, |g p - g q| ≤ L * gauge (par p q))
    (hsupp : Function.support g ⊆ ball par 0 h) (hb : 0 < b) (hhb : h < b) (ha : 0 < a) :
    ENNReal.ofReal |outerPair μ s g v b - windowPair μ s g v a b| ≤
      ∫⁻ z, ENNReal.ofReal (|weight a b z * (v z.1 - v z.2) * (g z.1 - g z.2) *
        heat s (par z.1 z.2)|) ∂μ.prod μ := by
  let ρ := μ.restrict (ball par 0 (2*b))
  let K := fun z : Point d × Point d =>
    (v z.1 - v z.2) * (g z.1 - g z.2) * heat s (par z.1 z.2)
  let O := fun z : Point d × Point d => K z * outerFactor b (par z.1 z.2)
  let W := Function.uncurry (windowPairIntegrand s g v a b)
  let J := fun z : Point d × Point d =>
    weight a b z * (v z.1 - v z.2) * (g z.1 - g z.2) * heat s (par z.1 z.2)
  have hK : Integrable K (ρ.prod ρ) :=
    heat_pair_integrable hs hG hμ hgrowth (by positivity : 0 < 2*b) hv hg hF hL hlv hlg
  have hO : Integrable O (ρ.prod ρ) := by
    refine hK.mul_bdd (c := 1)
      ((outer_continuous b).comp continuous_uncurry_par).aestronglyMeasurable ?_
    refine Eventually.of_forall fun z => ?_
    change ‖outerFactor b (par z.1 z.2)‖ ≤ 1
    rw [outerFactor, Real.norm_of_nonneg (χ_nonneg _)]
    exact χ_le_one _
  obtain ⟨hW, hw⟩ := windowPair_symm_restrict s hμ hv hg ha hb hsupp
    (by linarith : h+b < 2*b)
  have he : outerPair μ s g v b - windowPair μ s g v a b = (∫ z, J z ∂ρ.prod ρ) / 2 := by
    rw [hw]
    change (∫ z, O z ∂ρ.prod ρ) / 2 - (∫ z, W z ∂ρ.prod ρ) / 2 = _
    rw [← sub_div, ← integral_sub hO hW]
    apply congrArg (fun x : ℝ => x / 2)
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [O, K, J, Function.uncurry, windowPairIntegrand, weight]
    ring
  rw [he, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine (ENNReal.ofReal_le_ofReal (half_le_self (abs_nonneg _))).trans ?_
  rw [← Real.eNorm_eq_ofReal_abs]
  refine (eNorm_integral_le_lintegral_eNorm J).trans ?_
  unfold ρ
  rw [Measure.prod_restrict]
  simp_rw [Real.eNorm_eq_ofReal_abs]
  exact setLIntegral_le_lintegral _ _

end OuterWindow

/-- The error in passing from the outer pairing to a two-sided window
depends only on the inner scale and the energy in the enlarged support ball. -/
theorem outer_window (d : ℕ) (hs : 0 < s) (hG : 0 < G) :
    ∃ D : ℝ, 0 < D ∧ ∀ μ : Measure (Point d), μ.Regular →
      (∀ x r, 0 < r → μ (ball par x r) ≤ ENNReal.ofReal (G * r^s)) →
      ∀ v g : Point d → ℝ, Continuous v → Continuous g →
      ∀ F L : ℝ, 0 < F → 0 < L →
      (∀ p q, |v p - v q| ≤ F * gauge (par p q)) →
      (∀ p q, |g p - g q| ≤ L * gauge (par p q)) →
      ∀ h : ℝ, 1 ≤ h → Function.support g ⊆ ball par 0 h →
      ∀ b : ℝ, h < b → ∀ a : ℝ, 0 < a → a ≤ 1/2 →
      ∀ E : ℝ, 0 < E → heatEnergy μ s (ball par 0 (h+1)) v ≤ ENNReal.ofReal E →
      |outerPair μ s g v b - windowPair μ s g v a b| ≤
        Real.sqrt (D * L^2 * a * (h+1)^s * E) := by
  obtain ⟨D, hD, herr⟩ := inner_error d hs hG
  refine ⟨D, hD, ?_⟩
  intro μ hμ hgrowth v g hv hg F L hF hL hlv hlg h hh hsupp b hhb a ha ha' E hE he
  have hb : 0 < b := by linarith
  have hle := OuterWindow.sub_le_lintegral hs hG hμ hgrowth hv hg hF hL hlv hlg hsupp hb hhb ha
  have hi := herr μ hμ hgrowth v g hv hg L hL hlg h hh hsupp a ha ha' (OuterWindow.weight a b)
    (OuterWindow.weight_measurable a b) (OuterWindow.weight_bound a b) (OuterWindow.weight_zero ha b)
  have hp : 0 < h+1 := by linarith
  have hsq := (pow_le_pow_left hle 2).trans
    (hi.trans (mul_le_mul_of_nonneg_left he zero_le))
  rw [← ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)] at hsq
  exact Real.le_sqrt_of_sq_le ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsq)

end Parabolic
