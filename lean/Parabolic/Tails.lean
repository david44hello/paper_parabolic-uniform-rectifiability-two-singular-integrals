-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Inputs.Published
public import Parabolic.Sharp
public import Parabolic.WBP
public import Parabolic.VectorMax

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Parabolic
variable {d : ℕ} {δ : Diff d} {μ : Measure (Point d)}
  {K : Point d → ℝ} {s A B a : ℝ}

/-- Every lower truncation has an absolutely convergent integral.
The estimate is valid for every positive growth exponent s. -/
theorem Inputs.StandardKernel.tail_converges (h : Inputs.StandardKernel δ s B K)
    (hδ : Homogeneous δ) (hs : 0 < s) (hA : 0 < A) (hB : 0 < B)
    (hg : ∀ p r, 0 < r → μ (ball δ p r) ≤ ENNReal.ofReal (A*r^s))
    (ha : 0 < a) {f : Point d → ℝ} (hf : MemLp f 2 μ) :
    Converges δ μ K f (Ioi a) := by
  refine Eventually.of_forall fun p => ?_
  let ρ := fun q => gauge (δ p q)
  let U := {q | a < ρ q}
  let g := U.indicator (fun q => K (δ p q))
  have hm : Measurable ρ :=
    measurable_gauge.comp (hδ.continuous.measurable.comp measurable_prodMk_left)
  have hu : MeasurableSet U := measurableSet_lt measurable_const hm
  have hmg : Measurable g := (h.1.comp
    (hδ.continuous.measurable.comp measurable_prodMk_left)).indicator hu
  have hb : MemLp g 2 μ := by
    apply (memLp_two_iff_integrable_sq hmg.aestronglyMeasurable).mpr
    refine ⟨(hmg.pow_const 2).aestronglyMeasurable,hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    refine exterior_square hs ha hA hB hm (hg p) ?_ ?_
    · intro x hx
      have hx' : x ∈ U := by_contra fun hn => hx (indicator_of_notMem hn _)
      exact le_of_lt hx'
    intro x hx
    have hpos := ha.trans_le hx
    by_cases hxu : x ∈ U
    · rw [show g x = K (δ p x) from indicator_of_mem hxu _, ← Real.norm_eq_abs]
      exact (h.2 p x p hpos (by
        rw [hδ.diag, show gauge (0 : Point d) = 0 by simp [gauge]]
        exact (half_pos hpos).le)).1
    rw [show g x = 0 from indicator_of_notMem hxu _,abs_zero]
    positivity
  have hi : Integrable (fun q => f q * g q) μ := hf.integrable_mul hb
  change IntegrableOn (fun q => f q • K (δ p q)) U μ
  refine hi.integrableOn.congr_fun ?_ hu
  intro q hq
  simp [g,hq]

end Parabolic
