-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeatLift
public import Parabolic.OddAntiderivative
public import Parabolic.AnnularCombine
public import Parabolic.MomentThree
public import Parabolic.MomentOther

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

open scoped ContDiff
variable {d k : ℕ} {s C M : ℝ}

namespace Meridian

/-- The nonresonant moment formula divides by 3-s. At s=3 the two
leading coefficients at positive infinite time are 1 and 1/16. -/
def oddCoefficient (k : ℕ) (s : ℝ) : ℝ := if s = 3 then 16 else coefficient k s

theorem first_moment (k : ℕ) (i : Fin d) :
    let s := (k:ℝ)+2
    let c := oddCoefficient k s
    ∃ T : Point d → ℝ, (∀ z, z ≠ 0 → ContDiffAt ℝ ∞ T z) ∧
      (∀ a : ℝ, 0 < a → ∀ z, T (scale a z) = a ^ (4 - s) * T z) ∧
      (∀ z, T (-z) = T z) ∧
      ∀ x t, (x,t) ≠ (0 : Point d) → HasDerivAt (fun u => T (x,u))
        (t * remainderB s c i (x,t)) t := by
  intro s c
  by_cases he : s = 3
  · have h : c = 16 := ite_eq_left he
    rw [h,he]
    simpa only [remainderB,oddPart,PiLp.sub_apply,PiLp.smul_apply,smul_eq_mul] using moment_three i
  obtain ⟨F,hF,hFs,_,hpos,hd⟩ := even_primitive k i
  have h : c = coefficient k s := ite_eq_right he
  rw [h]
  exact moment_other he i _ F hF hFs hpos hd

theorem odd_remainder_group {S : Set (Measure (Point (d+d)))}
    (hc : Inputs.Cao43_44On d k S) (ha : Inputs.AH123On d S) (hb : Inputs.AH123AntiOn d S)
    (hk : k < d) (hC : 0 < C) (hM : 0 < M) (i : Fin (d+d)) :
    let s := (k:ℝ)+2
    ∃ P : ℝ, 0 < P ∧ ∀ μ ∈ S, ADR (groupDiff d) s C μ →
      Square (groupDiff d) μ s k M →
        Annular (groupDiff d) μ (remainderB s (oddCoefficient k s) i) P := by
  intro s
  let c := oddCoefficient k s
  obtain ⟨F,hF,hFs,hFo,hdF⟩ := odd_antiderivative k c i
  obtain ⟨T,hT,hTs,hTe,hdT⟩ := first_moment k i
  have hK (z) (hz : z ≠ 0) := (smooth_remainders s c i z hz).2
  have hKs (r) (hr : 0 < r) (z) := (scale_remainders s c i hr z).2
  obtain ⟨J,G,hJ,hz,he,hpar,hG,hdG,hH⟩ := exists_cut_moment hK hF hT hKs hFs hTs hFo hTe hdF hdT
  exact fiber_annular hc ha hb (by omega) (by omega) rfl hC hM
    (fun z hz => (hK z hz).contDiffWithinAt) hKs (measurable_remainders s c i).2 hJ hz he
    (Or.inl hpar) hG hdG hH

end Meridian
open Meridian

/-- The heat converse in all codimensions. Only the horizontal transform
and plane fits from Cao and the two parities of the metric testing theorem
are supplied. The constants are chosen before the measure. -/
theorem square_to_heat (hr : Inputs.CaoForwardOn d k (range (lifted (d := d))))
    (hc : Inputs.Cao43_44On d k (range (lifted (d := d))))
    (ha : Inputs.AH123On d (range (lifted (d := d))))
    (hb : Inputs.AH123AntiOn d (range (lifted (d := d))))
    (hk : k < d) (hC : 0 < C) (hM : 0 < M) :
    let s := (k:ℝ)+2
    ∃ N : ℝ, 0 < N ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      Square par μ s k M → Annular par μ (forwardHeat s) N ∧ Annular par μ (evenHeat s) N := by
  intro s
  let a := coefficient k s
  let b := oddCoefficient k s
  obtain ⟨P,hP,hp⟩ := square_to_cao_components hr hk hC hM
  obtain ⟨A,hA,h₁⟩ := even_remainder hc ha hb hk hC hM
  obtain ⟨B,hB,h₂⟩ := lift_uniform (s := s) hk _ _ (lift_remainderB s b)
    (odd_remainder_group hc ha hb hk hC hM)
  let L := max A B
  have hL : 0 < L := hA.trans_le (le_max_left _ _)
  have hd : 0 < d := by omega
  let U := (d:ℝ) * ((L + |a| * P + (L + |b| * P))/2)
  let V := (d:ℝ) * (L + |a| * P)
  refine ⟨max U V, lt_max_of_lt_left (by unfold U; positivity),?_⟩
  intro μ hμ hS
  have he := h₁ μ hμ hS
  have ho := h₂ μ hμ hS
  obtain ⟨hf,hg⟩ := annular_of_remainders (a := a) (b := b) hP.le hL.le (hp μ hμ hS)
    (fun i => ⟨(he i).increase (le_max_left _ _), (ho i).increase (le_max_right _ _)⟩)
  exact ⟨hf.increase (le_max_left _ _),hg.increase (le_max_right _ _)⟩

end Parabolic
