-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.EvenPrimitive
public import Parabolic.CutMoment
public import Parabolic.FiberBound
public import Parabolic.Necessity

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

open scoped ContDiff
namespace Meridian
variable {d k : ℕ} {s C M : ℝ}

def remainderA (s c : ℝ) (i : Fin d) (z : Point d) :=
  evenHeat s z i - c * caoA s z i

def remainderB (s c : ℝ) (i : Fin d) (z : Point d) :=
  (2 * forwardHeat s z i - evenHeat s z i) - c * caoB s z i

theorem smooth_remainders (s c : ℝ) (i : Fin d) (z : Point d) (hz : z ≠ 0) :
    ContDiffAt ℝ ∞ (remainderA s c i) z ∧ ContDiffAt ℝ ∞ (remainderB s c i) z := by
  have hp : 0 < gauge z := (gauge_nonneg z).lt_of_ne (Ne.symm (mt (gauge_eq_zero_iff z).mp hz))
  have hg := (CutPrimitive.smooth_gauge hp).rpow_const_of_ne (p := s+3) hp.ne'
  have hn := (Real.rpow_pos_of_pos hp (s+3)).ne'
  have hA : ContDiffAt ℝ ∞ (caoA s) z :=
    ((contDiffAt_fst.norm_sq ℝ).div hg hn).smul contDiffAt_fst
  have hB : ContDiffAt ℝ ∞ (caoB s) z :=
    ((contDiffAt_const.mul contDiffAt_snd).div hg hn).smul contDiffAt_fst
  let p := (EuclideanSpace.proj i : StrongDual ℝ (Space d))
  have h₁ := p.contDiff.contDiffAt.comp z (contDiffAt_evenHeat s hz)
  have h₂ := p.contDiff.contDiffAt.comp z (contDiffAt_forwardHeat s hz)
  exact ⟨h₁.sub (contDiffAt_const.mul (p.contDiff.contDiffAt.comp z hA)),
    ((contDiffAt_const.mul h₂).sub h₁).sub
      (contDiffAt_const.mul (p.contDiff.contDiffAt.comp z hB))⟩

theorem measurable_remainders (s c : ℝ) (i : Fin d) :
    Measurable (remainderA s c i) ∧ Measurable (remainderB s c i) := by
  have hA : Measurable (caoA s : Point d → Space d) :=
    (((measurable_fst.norm.pow_const 2).div (measurable_gauge.pow_const (s+3))).stronglyMeasurable.smul
      measurable_fst.stronglyMeasurable).measurable
  have hB : Measurable (caoB s : Point d → Space d) :=
    (((measurable_const.mul measurable_snd).div (measurable_gauge.pow_const (s+3))).stronglyMeasurable.smul
      measurable_fst.stronglyMeasurable).measurable
  have hp := (EuclideanSpace.proj i : StrongDual ℝ (Space d)).continuous.measurable
  have h₁ := hp.comp (measurable_evenHeat s)
  exact ⟨h₁.sub (measurable_const.mul (hp.comp hA)),
    ((measurable_const.mul (hp.comp (measurable_forwardHeat s))).sub h₁).sub
      (measurable_const.mul (hp.comp hB))⟩

theorem cao_scale (s : ℝ) (i : Fin d) {r : ℝ} (hr : 0 < r) (z : Point d) :
    caoA s (scale r z) i = r^(-s) * caoA s z i ∧
    caoB s (scale r z) i = r^(-s) * caoB s z i := by
  have hp : r ^ (s + 3) = r ^ s * r ^ 3 := by
    simpa using Real.rpow_add_natCast hr.ne' s 3
  unfold caoA caoB
  rw [gauge_scale hr, Real.mul_rpow hr.le (gauge_nonneg z), hp, Real.rpow_neg hr.le]
  simp only [scale, norm_smul, Real.norm_of_nonneg hr.le, PiLp.smul_apply,
    smul_eq_mul, div_eq_mul_inv, mul_inv]
  constructor <;> field_simp

theorem scale_remainders (s c : ℝ) (i : Fin d) {r : ℝ} (hr : 0 < r) (z : Point d) :
    remainderA s c i (scale r z) = r ^ (-s) * remainderA s c i z ∧
    remainderB s c i (scale r z) = r ^ (-s) * remainderB s c i z := by
  simp only [remainderA, remainderB, forwardHeat_scale s hr, evenHeat_scale s hr,
    (cao_scale s i hr z).1, (cao_scale s i hr z).2, PiLp.smul_apply, smul_eq_mul]
  constructor <;> ring

theorem even_remainder_group {S : Set (Measure (Point (d+d)))}
    (hc : Inputs.Cao43_44On d k S) (ha : Inputs.AH123On d S) (hb : Inputs.AH123AntiOn d S)
    (hk : k < d) (hC : 0 < C) (hM : 0 < M) (i : Fin (d+d)) :
    let s := (k:ℝ)+2
    ∃ P : ℝ, 0 < P ∧ ∀ μ ∈ S, ADR (groupDiff d) s C μ →
      Square (groupDiff d) μ s k M →
        Annular (groupDiff d) μ (remainderA s (coefficient k s) i) P := by
  intro s
  let c := coefficient k s
  obtain ⟨F,hF,hFs,hodd,hpos,hd⟩ := even_primitive k i
  have hK (z) (hz : z ≠ 0) := (smooth_remainders s c i z hz).1
  have hKs (r) (hr : 0 < r) (z) := (scale_remainders s c i hr z).1
  obtain ⟨J,G,hJ,hz,he,hpar,hG,hdG,hH⟩ := exists_cut_primitive hK hF hKs hFs hodd hpos hd
  exact fiber_annular hc ha hb (by omega) (by omega) rfl hC hM
    (fun z hz => (hK z hz).contDiffWithinAt) hKs (measurable_remainders s c i).1 hJ hz he
    (Or.inr hpar) hG hdG hH

end Meridian

end Parabolic
