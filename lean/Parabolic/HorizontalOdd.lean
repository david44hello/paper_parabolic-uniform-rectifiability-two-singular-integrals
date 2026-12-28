-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HOddResult
public import Parabolic.OddHeat
public import Parabolic.CZKernel
public import Parabolic.CutPrimitive
public import Parabolic.Upgrade

@[expose] public section
open MeasureTheory Set
open scoped ContDiff
noncomputable section
namespace Parabolic

/-- All real coordinates of the horizontal kernel belong to a common odd class. -/
theorem exists_horizontal_oddClass (n : ℕ) (s : ℝ) :
    ∃ B : ℕ → ℝ, (∀ j, 0 < B j) ∧ ∀ i : Fin (n+n),
      OddClass s B (fun z : Point (n+n) => horizontal s z i) := by
  let J : Space (n+n) →ₗ[ℝ] Space (n+n) :=
    { toFun := rotate
      map_add' := by
        intro x y
        apply sub_eq_iff_eq_add.mp
        rw [← rotate_sub, add_sub_cancel_right]
      map_smul' := rotate_smul }
  have hneg (x : Space (n+n)) : rotate (-x) = -rotate x := J.map_neg x
  have hj : ContDiff ℝ ∞ (rotate (n := n)) := J.toContinuousLinearMap.contDiff
  refine oddClass_coordinates_of_homogeneous (K := horizontal (n := n) s) ?_ ?_
    (fun _ hr => horizontal_scale s hr)
  · intro x t
    simp only [horizontal, gauge, norm_neg, hneg, smul_add, smul_neg, neg_add]
  · have hnum : ContDiff ℝ ∞ (fun z : Point (n+n) =>
        ‖z.1‖ ^ 2 • z.1 + (4 * z.2) • rotate z.1) :=
      ((contDiff_fst.norm_sq ℝ).smul contDiff_fst).add
        ((contDiff_const.mul contDiff_snd).smul (hj.comp contDiff_fst))
    intro z hz
    have hp := (gauge_nonneg z).lt_of_ne (Ne.symm (mt (gauge_eq_zero_iff z).mp hz))
    have hg := CutPrimitive.smooth_gauge hp
    exact (((hg.rpow_const_of_ne hp.ne').inv (Real.rpow_pos_of_pos hp (s + 3)).ne').smul
      hnum.contDiffAt).contDiffWithinAt

/-- The group odd-kernel estimate gives both horizontal bounds with a
single constant independent of the ADR measure. -/
theorem horizontal_from_odd {n k : ℕ} {C M : ℝ}
    (ha : Inputs.AH123On n univ) (hb : Inputs.AH123AntiOn n univ)
    (hc : Inputs.CaoFits n k) (hu : Inputs.HLYYGroup n)
    (hk : k < n+n) (hC : 0 < C) (hM : 0 < M) :
    let s := (k : ℝ) + 2
    ∃ P : ℝ, 0 < P ∧ ∀ μ : Measure (Point (n+n)), ADR (groupDiff n) s C μ →
      Square (groupDiff n) μ s k M →
      Annular (groupDiff n) μ (horizontal s) P ∧ MaxBound (groupDiff n) μ (horizontal s) P := by
  intro s
  obtain ⟨B, _, hcoord⟩ := exists_horizontal_oddClass n s
  obtain ⟨L, hL, hbound⟩ := uniform_group_odd ha hb hc hu hk hC hM B
  let T := ((n+n : ℕ) : ℝ) * L
  have hn : 0 < n+n := (Nat.zero_le k).trans_lt hk
  have hT : 0 < T := by unfold T; positivity
  refine ⟨2 * T, by positivity, ?_⟩
  intro μ hμ hsq
  have := hμ.sigmaFinite
  have hv : MaxBound (groupDiff n) μ (horizontal s) T :=
    MaxBound.of_coord (measurable_uncurry_groupDiff n) (measurable_horizontal s)
      (fun i => hbound μ hμ hsq _ (hcoord i))
  exact ⟨max_to_annular (measurable_uncurry_groupDiff n) (measurable_horizontal s) hv,
    hv.mono (by linarith)⟩

end Parabolic
