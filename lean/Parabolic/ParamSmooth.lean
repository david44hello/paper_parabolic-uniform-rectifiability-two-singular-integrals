-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib
public import Parabolic.Definitions

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Parabolic

/-- Finite-order differentiation on a parameter neighborhood. At each
successor step the compact interval supplies a local bound for the partial
derivative. The target changes to the space of continuous linear maps. -/
private theorem contDiffOn_interval_param {E G : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {U : Set E} (hU : IsOpen U) (n : ℕ) {f : E → ℝ → G}
    (hf : ContDiffOn ℝ n (Function.uncurry f) (U ×ˢ uIcc (0 : ℝ) 1)) :
    ContDiffOn ℝ n (fun y => ∫ t in (0 : ℝ)..1, f y t) U := by
  induction n generalizing G with
  | zero =>
    exact ContDiffOn.parametric_intervalIntegral (f := f) (n := 0) hU hf
  | succ n ih =>
    rw [Nat.cast_succ] at hf ⊢
    let D := fun (y : E) (t : ℝ) => fderiv ℝ (fun z => f z t) y
    have hD : ContDiffOn ℝ n (Function.uncurry D) (U ×ˢ uIcc (0 : ℝ) 1) :=
      hf.fderiv_left hU
    have hder (y : E) (hy : y ∈ U) :
        HasFDerivAt (fun z => ∫ t in (0 : ℝ)..1, f z t)
          (∫ t in (0 : ℝ)..1, D y t) y :=
      intervalIntegral.hasFDerivAt_integral_of_contDiffOn (f := f) (hU.mem_nhds hy)
        (hf.of_le (le_add_of_nonneg_left (by simp)))
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun y hy => (hder y hy).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (ih hD).congr fun y hy => (hder y hy).fderiv

/-- A compact interval of smooth points over x suffices. The parameter
neighborhood may shrink as the requested order of differentiability grows. -/
theorem contDiff_interval_param {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E × ℝ → ℝ} {x : E}
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, ContDiffAt ℝ ∞ F (x,t)) :
    ContDiffAt ℝ ∞ (fun y => ∫ t in (0:ℝ)..1, F (y,t)) x := by
  apply contDiffAt_infty.mpr
  intro n
  let W := {z : E × ℝ | ContDiffAt ℝ n F z}
  have hW : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro z hz
    exact (show ContDiffAt ℝ n F z from hz).eventually (by simp)
  have hsub : {x} ×ˢ Icc (0:ℝ) 1 ⊆ W := by
    rintro ⟨y,t⟩ ⟨hy,ht⟩
    change y = x at hy
    subst y
    exact contDiffAt_infty.mp (h t ht) n
  obtain ⟨U,V,hU,_,hx,hV,hUV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc hW hsub
  have hF : ContDiffOn ℝ n F (U ×ˢ uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    intro z hz
    have hw : ContDiffAt ℝ n F z := hUV ⟨hz.1,hV hz.2⟩
    exact hw.contDiffWithinAt
  exact (contDiffOn_interval_param (f := fun y t => F (y,t)) hU n hF).contDiffAt
    (hU.mem_nhds (hx (mem_singleton x)))

end Parabolic
