-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeightNear

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d : ℕ} {s G h a : ℝ} {μ : Measure (Point d)} {f g : Point d → ℝ}
  {m : Point d × Point d → ℝ}

namespace InnerError

/-- One endpoint belongs to the support ball when the test values differ.
The strict distance cutoff then puts both endpoints in the enlarged ball. -/
theorem endpoints (hsupp : Function.support g ⊆ ball par 0 h) (ha : a ≤ 1/2)
    {p q : Point d} (hpq : gauge (par p q) < 2*a) (hneq : g p ≠ g q) :
    p ∈ ball par 0 (h+1) ∧ q ∈ ball par 0 (h+1) := by
  have move (x y : Point d) (hx : x ∈ ball par 0 h) (hxy : gauge (par x y) < 2*a) :
      y ∈ ball par 0 (h+1) := by
    exact (par_triangle 0 x y).trans_lt (by
      linarith only [show gauge (par 0 x) < h from hx, hxy, ha])
  have sub : ball par (0 : Point d) h ⊆ ball par 0 (h+1) :=
    fun x hx => (show gauge (par 0 x) < h from hx).trans (lt_add_one h)
  by_cases hp : p ∈ ball par 0 h
  · exact ⟨sub hp, move p q hp hpq⟩
  have hp0 : g p = 0 := Function.notMem_support.mp fun he => hp (hsupp he)
  have hq : q ∈ ball par 0 h := hsupp (show g q ≠ 0 from fun he => hneq (hp0.trans he.symm))
  exact ⟨move q p hq (by rwa [gauge_par_comm]), sub hq⟩

/-- Remove the bounded multiplier after restricting to the actual
near-diagonal region. No symmetry of the multiplier is required. -/
theorem restrict_le [SFinite μ] (s : ℝ) (hf : Measurable f) (hg : Measurable g)
    (hsupp : Function.support g ⊆ ball par 0 h) (ha : a ≤ 1/2)
    (hm : Measurable m) (hb : ∀ p q, |m (p,q)| ≤ 1)
    (hz : ∀ p q, 2*a ≤ gauge (par p q) → m (p,q) = 0) :
    (∫⁻ z, ENNReal.ofReal (|m z * (f z.1 - f z.2) * (g z.1 - g z.2) *
      heat s (par z.1 z.2)|) ∂μ.prod μ) ≤
    ∫⁻ p in ball par 0 (h+1), ∫⁻ q in ball par 0 (h+1) ∩ ball par p (2*a),
      ENNReal.ofReal (|(f p - f q) * (g p - g q)| * heat s (par p q)) ∂μ ∂μ := by
  let U := ball par (0 : Point d) (h+1)
  let H := fun z : Point d × Point d => ENNReal.ofReal
    (|m z * (f z.1 - f z.2) * (g z.1 - g z.2) * heat s (par z.1 z.2)|)
  have hU : MeasurableSet U := measurableSet_annulus measurableSet_Iio _
  have hH : Measurable H :=
    (((hm.mul ((hf.comp measurable_fst).sub (hf.comp measurable_snd))).mul
      ((hg.comp measurable_fst).sub (hg.comp measurable_snd))).mul
      ((measurable_heat s).comp measurable_uncurry_par)).abs.ennreal_ofReal
  have hmem (p q : Point d) (hn : H (p,q) ≠ 0) : p ∈ U ∧ q ∈ U ∩ ball par p (2*a) := by
    have hpq : gauge (par p q) < 2*a := by
      by_contra! he
      exact hn (by simp [H, hz p q he])
    have hneq : g p ≠ g q := by
      intro he
      exact hn (by simp [H, he])
    obtain ⟨hp, hq⟩ := endpoints hsupp ha hpq hneq
    exact ⟨hp, hq, hpq⟩
  rw [lintegral_prod H hH.aemeasurable, ← lintegral_indicator hU]
  refine lintegral_mono fun p => ?_
  by_cases hp : p ∈ U
  · have hV : MeasurableSet (U ∩ ball par p (2*a)) :=
      hU.inter (measurableSet_annulus measurableSet_Iio _)
    rw [indicator_of_mem hp, ← lintegral_indicator hV]
    refine lintegral_mono fun q => ?_
    by_cases hn : H (p,q) = 0
    · rw [hn]; exact zero_le
    rw [indicator_of_mem (hmem p q hn).2]
    have hh : 0 ≤ heat s (par p q) := by unfold heat; split <;> positivity
    apply ENNReal.ofReal_le_ofReal
    change |m (p,q) * (f p - f q) * (g p - g q) * heat s (par p q)| ≤ _
    rw [mul_assoc (m (p,q)), abs_mul, abs_of_nonneg hh, abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) (hb p q)) hh
  · rw [indicator_of_notMem hp]
    have he (q : Point d) : H (p,q) = 0 := by_contra fun hn => hp (hmem p q hn).1
    simp only [he, lintegral_zero, le_refl]

end InnerError

/-- Inner truncation error in the global heat pairing, controlled by
the energy of f on the ball enlarged by one unit. -/
theorem inner_error (d : ℕ) (hs : 0 < s) (hG : 0 < G) :
    ∃ D : ℝ, 0 < D ∧ ∀ μ : Measure (Point d), μ.Regular →
      (∀ x r, 0 < r → μ (ball par x r) ≤ ENNReal.ofReal (G * r^s)) →
      ∀ f g : Point d → ℝ, Continuous f → Continuous g →
      ∀ L : ℝ, 0 < L → (∀ p q, |g p - g q| ≤ L * gauge (par p q)) →
      ∀ h : ℝ, 1 ≤ h → Function.support g ⊆ ball par 0 h →
      ∀ a : ℝ, 0 < a → a ≤ 1/2 → ∀ m : Point d × Point d → ℝ, Measurable m →
      (∀ p q, |m (p,q)| ≤ 1) → (∀ p q, 2*a ≤ gauge (par p q) → m (p,q) = 0) →
      (∫⁻ z, ENNReal.ofReal (|m z * (f z.1 - f z.2) * (g z.1 - g z.2) *
        heat s (par z.1 z.2)|) ∂μ.prod μ)^2 ≤
        ENNReal.ofReal (D * L^2 * a * (h+1)^s) * heatEnergy μ s (ball par 0 (h+1)) f := by
  obtain ⟨C, hC, hnear⟩ := height_near (d := d) hs hG
  refine ⟨2*C, by positivity, ?_⟩
  intro μ hμ hgrowth f g hf hg L hL hlip h hh hsupp a ha ha' m hm hb hz
  have hle := InnerError.restrict_le (μ := μ) s hf.measurable hg.measurable hsupp ha' hm hb hz
  have h := hnear μ hμ hgrowth g L hL hlip (2*a) (h+1) (by positivity) (by linarith)
    f hf.measurable
  rw [show 2*C * L^2 * a = C * L^2 * (2*a) by ring]
  exact (pow_le_pow_left hle 2).trans h

end Parabolic
