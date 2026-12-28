-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Geometry
public import Parabolic.Shells

@[expose] public section
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Parabolic
variable {d : ℕ}

theorem measurable_radius (p : Point d) :
    Measurable (fun q => gauge (par p q)) := by
  unfold gauge par
  fun_prop

theorem measurable_ball (p : Point d) (r : ℝ) : MeasurableSet (ball par p r) :=
  measurableSet_lt (measurable_radius p) measurable_const

theorem Below.mono {δ : Diff d} {μ : Measure (Point d)} {r R : ℝ}
    (h : Below δ μ R) (hr : r ≤ R) : Below δ μ r := by
  obtain ⟨x,hx,y,hy,hxy⟩ := h
  exact ⟨x,hx,y,hy,hr.trans_lt hxy⟩

theorem ADR.real_bounds {μ : Measure (Point d)} {δ : Diff d} {s C : ℝ} (hμ : ADR δ s C μ)
    {p : Point d} (hp : p ∈ μ.support) {r : ℝ} (hr : 0 < r) (hD : Below δ μ r) :
    μ (ball δ p r) ≠ ∞ ∧ r ^ s / C ≤ μ.real (ball δ p r) ∧
      μ.real (ball δ p r) ≤ C * r ^ s := by
  obtain ⟨hl,hu⟩ := hμ.bounds p hp r hr hD
  have hC := hμ.positive
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hu
  refine ⟨hfin, ?_, ?_⟩
  · simpa [ENNReal.toReal_ofReal (show 0 ≤ r ^ s / C by positivity), measureReal_def]
      using ENNReal.toReal_mono hfin hl
  · simpa [ENNReal.toReal_ofReal (show 0 ≤ C * r ^ s by positivity), measureReal_def]
      using ENNReal.toReal_mono ENNReal.ofReal_ne_top hu

theorem scalar_lower {z : Point d} {a s : ℝ}
    (ha : 0 < a) (hz : a < gauge z) (ht : 16*s*z.2^2 ≤ a^4) :
    gauge z ^ (-s) / 2 ≤ scalar s z := by
  have hg := ha.trans hz
  have h4 := ht.trans (pow_le_pow_left₀ ha.le hz.le 4)
  have hfrac : 8*s*z.2^2 / gauge z ^ 4 ≤ 1/2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  unfold scalar
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hg.le _)

/-- A direct test on a ball with small time oscillation. The center of evaluation
lies in its inner part, so each of the n shells lies inside the test ball. -/
theorem scalar_test_lower {μ : Measure (Point d)} {s C τ R a : ℝ} (hC : 0 < C)
    (hs : 0 < s) (hτ : 0 < τ) (hlt : τ < 1) (hcost : C * τ ^ s ≤ 1/(2*C))
    (hR : 0 < R) (n : ℕ) (ha : 0 < a) (ha' : a < τ^n * (R/2))
    {p : Point d} {B : Set (Point d)}
    (hbounds : ∀ r : ℝ, 0 < r → r ≤ R/2 → μ (ball par p r) ≠ ∞ ∧
      r ^ s / C ≤ μ.real (ball par p r) ∧ μ.real (ball par p r) ≤ C * r ^ s)
    (hsub : ∀ᵐ q ∂μ, q ∈ ball par p (R/2) → q ∈ B)
    (hsmall : ∀ q ∈ μ.support ∩ B, 16*s*(p.2-q.2)^2 ≤ a^4)
    (hint : IntegrableOn (fun q => B.indicator (fun _ => (1 : ℝ)) q • scalar s (par p q))
      {q | gauge (par p q) ∈ Ioo a R} μ) :
    (n : ℝ) / (4*C) ≤ integralOn par μ (scalar s) (B.indicator (fun _ => 1)) (Ioo a R) p := by
  let ρ : Point d → ℝ := fun q => gauge (par p q)
  let S := shell ρ (τ^n*(R/2)) (R/2)
  let A := {q | ρ q ∈ Ioo a R}
  have sub : S ⊆ A := fun _ h => ⟨ha'.trans_le h.1, h.2.trans (by linarith)⟩
  have hρ : Measurable ρ := measurable_radius p
  refine le_trans ?_ (setIntegral_mono_set hint ?_ (Filter.Eventually.of_forall sub))
  · apply shell_sum_lower hρ hs hC hτ hlt hcost (by positivity : 0 < R/2)
      hbounds n (hint.mono_set sub)
    filter_upwards [Measure.support_mem_ae (μ := μ), hsub] with q hq hqB
    intro hx
    have hb := hqB hx.2
    rw [indicator_of_mem hb, one_smul]
    exact scalar_lower ha (sub hx).1 (hsmall q ⟨hq,hb⟩)
  · apply (ae_restrict_iff' (measurableSet_Ioo.preimage hρ)).mpr
    filter_upwards [Measure.support_mem_ae (μ := μ)] with q hq
    intro hx
    change 0 ≤ B.indicator (fun _ => (1 : ℝ)) q • scalar s (par p q)
    by_cases hb : q ∈ B
    · rw [indicator_of_mem hb, one_smul]
      have hpos : 0 < ρ q := ha.trans hx.1
      exact (show 0 ≤ ρ q ^ (-s) / 2 by positivity).trans
        (scalar_lower ha hx.1 (hsmall q ⟨hq,hb⟩))
    · simp [indicator_of_notMem hb]
end Parabolic
