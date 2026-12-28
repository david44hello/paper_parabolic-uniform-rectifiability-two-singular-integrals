-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.MetricData
public import Parabolic.WOT
public import Parabolic.VectorMax
public import Parabolic.Tails

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic
variable {d m N : ℕ} {δ : Diff d} {s C B M : ℝ} {μ : Measure (Point d)}

/-- The annular bound gives the operator and its off-diagonal identity.
The cited corollary supplies just the norm inequality. -/
theorem max_of_annular (hδ : Homogeneous δ) (hm : Inputs.MetricData δ N)
    (hc : Inputs.HLYY11i δ) (hs : 0 < s) (hμ : ADR δ s C μ) (hB : 0 < B) (hM : 0 < M)
    {K : Point d → ℝ} (hK : Inputs.StandardKernel δ s B K)
    (hann : Annular δ μ K M) :
    ∃ L : ℝ, 0 < L ∧ MaxBound δ μ K L := by
  have hp := hs
  obtain ⟨A,hA,hgrowth⟩ := hδ.growth_all hm.symm hm.triangle hp.le hμ.positive
  obtain ⟨T,hT,hpair⟩ := hann.associated_operator hM
  have hg := hgrowth μ hμ
  have := hμ.sigmaFinite
  obtain ⟨L,hL,hn⟩ := hc N hm s A B M hp hA hB hM μ hμ.regular
    (hδ.null_singletons hp hg) hg K hK T hT hpair
  refine ⟨L,hL,?_⟩
  intro f hf
  have ht (a : ℝ) (ha : 0 < a) := hK.tail_converges hδ hs hA hB hg ha hf
  have hmeas := aestronglyMeasurable_maximal hδ.continuous.measurable
    hK.1.stronglyMeasurable hf.aestronglyMeasurable ht
  have hbound := hn f hf ht hmeas
  exact ⟨ht,(memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr (hbound.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)),hbound⟩

theorem MaxBound.mono {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K : Point d → F} {M L : ℝ} (h : MaxBound δ μ K M) (hle : M ≤ L) :
    MaxBound δ μ K L := by
  intro f hf
  obtain ⟨hi,hm,hn⟩ := h f hf
  exact ⟨hi,hm,hn.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hle) zero_le)⟩


theorem vector_max_of_annular (hδ : Homogeneous δ) (hm : Inputs.MetricData δ N)
    (hc : Inputs.HLYY11i δ) (hs : 0 < s) (hμ : ADR δ s C μ) (hB : 0 < B) (hM : 0 < M)
    (hd : 0 < m) {K : Point d → Space m} (hK : Measurable K)
    (hk : ∀ i, Inputs.StandardKernel δ s B (fun z => K z i))
    (hann : Annular δ μ K M) :
    ∃ L : ℝ, 0 < L ∧ MaxBound δ μ K L := by
  choose L hL h using fun i => max_of_annular hδ hm hc hs hμ hB hM (hk i) (hann.coord i)
  have := hμ.sigmaFinite
  have hpos : 0 < 1 + ∑ i, L i := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ => (hL i).le)
  refine ⟨m * (1 + ∑ i, L i),by positivity,MaxBound.of_coord hδ.continuous.measurable hK ?_⟩
  intro i
  exact (h i).mono ((Finset.single_le_sum (f := L) (fun j _ => (hL j).le)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))

end Parabolic
