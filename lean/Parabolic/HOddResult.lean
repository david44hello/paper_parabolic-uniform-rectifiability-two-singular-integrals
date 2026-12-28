-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HOddInterval
public import Parabolic.HOddAntiSum
public import Parabolic.HOddSymmetricSum
public import Parabolic.SquareMax

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

namespace Odd.Heis
variable {n : ℕ}

/-- A common annular bound and standard kernel constant give one maximal
bound for the entire ADR family, before choosing a measure or a kernel. -/
theorem max_of_annular_uniform {s C B M : ℝ} (hu : Inputs.HLYYGroup n)
    (hC : 0 < C) (hs : 0 < s) (hB : 0 < B) (hM : 0 < M) :
    ∃ L : ℝ, 0 < L ∧ ∀ μ : Measure (Point (n+n)), ADR (groupDiff n) s C μ →
      ∀ K : Point (n+n) → ℝ, Inputs.StandardKernel (groupDiff n) s B K →
      Annular (groupDiff n) μ K M → MaxBound (groupDiff n) μ K L := by
  obtain ⟨N, hN⟩ := group_metricData n
  obtain ⟨A, hA, hgrowth⟩ := (group_homogeneous n).growth_all hN.symm hN.triangle hs.le hC
  obtain ⟨L, hL, hn⟩ := hu N hN s A B M hs hA hB hM
  refine ⟨L, hL, ?_⟩
  intro μ hμ K hK hann f hf
  have := hμ.sigmaFinite
  have hg := hgrowth μ hμ
  obtain ⟨T, hT, hpair⟩ := hann.associated_operator hM
  have ht (a : ℝ) (ha : 0 < a) := hK.tail_converges (group_homogeneous n) hs hA hB hg ha hf
  have hmeas := aestronglyMeasurable_maximal hN.continuous.measurable
    hK.1.stronglyMeasurable hf.aestronglyMeasurable ht
  have hbound := hn μ hμ.regular ((group_homogeneous n).null_singletons hs hg) hg K hK
    T hT hpair f hf ht hmeas
  exact ⟨ht, (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr (hbound.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)), hbound⟩

/-- For the odd class the standard kernel bound is already uniform. -/
theorem odd_max_of_annular {s C M : ℝ} (hu : Inputs.HLYYGroup n)
    (hC : 0 < C) (hs : 0 < s) (B : ℕ → ℝ) (hM : 0 < M) :
    ∃ L : ℝ, 0 < L ∧ ∀ μ : Measure (Point (n+n)), ADR (groupDiff n) s C μ →
      ∀ K : Point (n+n) → ℝ, OddClass s B K → Annular (groupDiff n) μ K M → MaxBound (groupDiff n) μ K L := by
  obtain ⟨A, hA, hstd⟩ := standardKernel n s B
  obtain ⟨L, hL, h⟩ := max_of_annular_uniform hu hC hs hA hM
  exact ⟨L, hL, fun μ hμ K hK => h μ hμ K (hstd K hK)⟩

end Odd.Heis

/-- Theorem 3.1 for all smooth horizontally odd profiles on the group,
uniform at fixed kernel seminorm bounds, regularity and square bound. -/
theorem uniform_group_odd {n k : ℕ} {C M : ℝ}
    (ha : Inputs.AH123On n univ) (hb : Inputs.AH123AntiOn n univ)
    (hc : Inputs.CaoFits n k) (hu : Inputs.HLYYGroup n)
    (hk : k < n+n) (hC : 0 < C) (hM : 0 < M) (B : ℕ → ℝ) :
    let s := (k:ℝ)+2
    ∃ L : ℝ, 0 < L ∧ ∀ μ : Measure (Point (n+n)), ADR (groupDiff n) s C μ →
      Square (groupDiff n) μ s k M → ∀ K : Point (n+n) → ℝ, OddClass s B K →
        MaxBound (groupDiff n) μ K L := by
  intro s
  have hs : 0 < s := by unfold s; positivity
  have hI : Odd.Heis.IntervalBounds n k s C M :=
    Odd.Heis.interval_of_local ha hb hc hk rfl hC hM
      (fun N _ _ _ hA hB hP => Odd.Heis.anti_l1 n k N rfl hA hB hC hP)
      (fun N _ _ _ hA hB hP => Odd.Heis.symmetric_l1 n k N rfl hA hB hC hP)
  obtain ⟨T,hT,hann⟩ := hI.annular (Odd.Heis.standardKernel n s) hs hC B
  obtain ⟨L,hL,hmax⟩ := Odd.Heis.odd_max_of_annular hu hC hs B hT
  exact ⟨L,hL,fun μ hμ hsq K hK => hmax μ hμ K hK (hann μ hμ hsq K hK)⟩

end Parabolic
