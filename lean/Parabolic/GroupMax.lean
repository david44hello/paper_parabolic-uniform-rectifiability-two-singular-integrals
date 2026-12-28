-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Upgrade
public import Parabolic.CZKernel

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic
variable {n k : ℕ} {s C B : ℝ} {μ : Measure (Point (n+n))}

/-- Both argument estimates descend to real components without loss. -/
theorem horizontal_standard (h : GroupKernelBounds n s (horizontal s) B) (i : Fin (n+n)) :
    Inputs.StandardKernel (groupDiff n) s B (fun z => horizontal s z i) := by
  refine ⟨(PiLp.continuous_apply 2 _ i).measurable.comp (measurable_horizontal s), ?_⟩
  intro x y z hxy hnear
  obtain ⟨h₁,h₂,h₃⟩ := h x y z hxy hnear
  refine ⟨(PiLp.norm_apply_le _ i).trans h₁, ?_, ?_⟩
  · exact (PiLp.norm_apply_le (_ - _) i).trans h₂
  · exact (PiLp.norm_apply_le (_ - _) i).trans h₃

/-- Simultaneous annular bounds give both maximal bounds in the group. -/
theorem group_maximal (hl : Inputs.HLYY11i (groupDiff n)) (hn : 0 < n)
    (hs : 0 < s) (hμ : ADR (groupDiff n) s C μ)
    (hK : Bounded (groupDiff n) μ (horizontal s)) (hQ : Bounded (groupDiff n) μ (scalar s)) :
    ∃ M : ℝ, 0 < M ∧ MaxBound (groupDiff n) μ (horizontal s) M ∧
      MaxBound (groupDiff n) μ (scalar s) M := by
  obtain ⟨N,hN⟩ := group_metricData n
  obtain ⟨B,hB,hq,hk⟩ := scalar_horizontal_group_kernel_bounds n s
  obtain ⟨M₁,hM₁,h₁⟩ := hK
  obtain ⟨M₂,hM₂,h₂⟩ := hQ
  obtain ⟨L,hL,h⟩ := vector_max_of_annular (group_homogeneous n) hN hl hs
    hμ hB hM₁ (show 0 < n+n by omega) (measurable_horizontal s) (horizontal_standard hk) h₁
  obtain ⟨L',_,h'⟩ := max_of_annular (group_homogeneous n) hN hl hs hμ hB hM₂
    ⟨measurable_scalar s,hq⟩ h₂
  exact ⟨max L L',hL.trans_le (le_max_left _ _),
    h.mono (le_max_left _ _), h'.mono (le_max_right _ _)⟩

/-- The entire operator-to-geometry direction of Corollary 7.1, including
the maximal conclusion under its two annular hypotheses. -/
theorem group_from_operators (hc : Inputs.CaoReverse) (hj : Inputs.ProductLimit (groupDiff n))
    (hl : Inputs.HLYY11i (groupDiff n)) (hn : 0 < n) (hk : k < n+n)
    (μ : Measure (Point (n+n))) (C : ℝ) :
    let δ := groupDiff n
    let s := (k:ℝ)+2
    ADR δ s C μ → Bounded δ μ (horizontal s) → Bounded δ μ (scalar s) →
      StrongLemma δ μ s k ∧
      ∃ M : ℝ, 0 < M ∧ MaxBound δ μ (horizontal s) M ∧ MaxBound δ μ (scalar s) M := by
  intro δ s hμ hK hQ
  exact ⟨group_reverse hc hj hn hk μ C hμ hK (fun _ => hQ),
    group_maximal hl hn (by unfold s; linarith [Nat.cast_nonneg (α := ℝ) k]) hμ hK hQ⟩

/-- With the named outside results, the group corollary reduces exactly to
the scalar annular estimate under the geometric hypothesis. -/
theorem group_iff_scalar_estimate (hf : Inputs.CaoForward) (hc : Inputs.CaoReverse)
    (hj : ∀ n, 0 < n → Inputs.ProductLimit (groupDiff n))
    (hl : ∀ n, 0 < n → Inputs.HLYY11i (groupDiff n)) :
    GroupTarget ↔ ∀ (n k : ℕ), 0 < n → k < n+n →
      let δ := groupDiff n
      let s := (k:ℝ)+2
      ∀ (μ : Measure (Point (n+n))) (C : ℝ), ADR δ s C μ →
        StrongLemma δ μ s k → Bounded δ μ (scalar s) := by
  constructor
  · intro h n k hn hk δ s μ C hμ hS
    exact ((h n k hn hk μ C hμ).1.mp hS).2
  intro h n k hn hk δ s μ C hμ
  have hK := hf n k hn hk μ C hμ
  have hQ := h n k hn hk μ C hμ
  exact ⟨⟨fun hS => ⟨hK hS,hQ hS⟩,
    fun hpair => group_reverse hc (hj n hn) hn hk μ C hμ hpair.1 (fun _ => hpair.2)⟩,
    fun hS => group_maximal (hl n hn) hn (by unfold s; linarith [Nat.cast_nonneg (α := ℝ) k])
      hμ (hK hS) (hQ hS)⟩

end Parabolic
