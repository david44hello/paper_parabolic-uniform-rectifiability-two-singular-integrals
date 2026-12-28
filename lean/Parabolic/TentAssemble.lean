-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.TentWindow
public import Parabolic.TentMass
public import Parabolic.TentTelescoping

@[expose] public section
open MeasureTheory Filter
noncomputable section
namespace Parabolic.TimeTent

/-- All indices that can charge a given time lie in one interval of 13 integers. -/
private theorem near_index {w r t : ℝ} {j : ℤ} (hw : 0 < w) (hl : r ^ 2 / 2 ≤ w)
    (ht : |t - (j : ℝ) * w| < 3 * r ^ 2) :
    j ∈ Finset.Icc (⌊t / w⌋ - 6) (⌊t / w⌋ + 6) := by
  obtain ⟨ha, hb⟩ := abs_lt.mp ht
  have h₁ : ⌊t / w⌋ ≤ j + 6 := by
    apply Int.floor_le_iff.mpr
    push_cast
    apply (div_lt_iff₀ hw).mpr
    linarith
  have h₂ : j - 6 ≤ ⌊t / w⌋ := by
    apply Int.le_floor.mpr
    push_cast
    apply (le_div_iff₀ hw).mpr
    linarith
  rw [Finset.mem_Icc]
  omega

private theorem thirteen_hasSum (i : ℤ) (a : ℝ) :
    HasSum (fun j : ℤ => if j ∈ Finset.Icc (i - 6) (i + 6) then a else 0) (13 * a) := by
  let I := Finset.Icc (i - 6) (i + 6)
  have hcard : I.card = 13 := by unfold I; rw [Int.card_Icc]; omega
  have hs : HasSum (fun j : ℤ => if j ∈ I then a else 0)
      (∑ j ∈ I, if j ∈ I then a else 0) := by
    exact hasSum_sum_of_ne_finset_zero fun j hj => ite_eq_right hj
  have he : (∑ j ∈ I, if j ∈ I then a else 0) = 13 * a := by
    calc
      _ = ∑ _j ∈ I, a := Finset.sum_congr rfl fun _ hj => ite_eq_left hj
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, hcard]; norm_num
  rw [he] at hs
  exact hs

/-- Sum the window estimates over all integer indices. A single term of the
finite family contributes to at most 13 windows. -/
theorem tent_assemble {α : Type*} {ν : Measure ℝ} [IsFiniteMeasure ν] {w r A : ℝ}
    (hw : 0 < w) (_hr : 0 < r) (hl : r ^ 2 / 2 ≤ w) (_hu : w ≤ r ^ 2)
    (hν : ∀ᵐ t ∂ν, |t| ≤ 4) (J : Finset α) (t e : α → ℝ)
    (he : ∀ u ∈ J, 0 ≤ e u) (hA : 0 ≤ A)
    (h : ∀ j : ℤ, (mass ν w j - mass ν w (j + 1)) ^ 2 ≤
      A * (∑ u ∈ J, if |t u - (j : ℝ) * w| < 3 * r ^ 2 then e u else 0) *
        W (mass ν w) j) :
    energy ν w ≤ 100000 * (13 * A * (∑ u ∈ J, e u)) := by
  let m := mass ν w
  have hm : ∀ j, 0 ≤ m j := mass_nonneg ν hw
  have hW (j : ℤ) : 0 ≤ W m j := Finset.sum_nonneg fun i _ => hm i
  let I (u : α) := Finset.Icc (⌊t u / w⌋ - 6) (⌊t u / w⌋ + 6)
  let B (u : α) (j : ℤ) := if j ∈ I u then e u else 0
  have hB (u : α) (hu : u ∈ J) (j : ℤ) : 0 ≤ B u j := by
    unfold B
    split
    · exact he u hu
    · exact le_rfl
  have hsum : HasSum (fun j => A * ∑ u ∈ J, B u j) (13 * A * (∑ u ∈ J, e u)) := by
    have hs := hasSum_sum (s := J) (f := B) (a := fun u => 13 * e u)
      (fun u _ => thirteen_hasSum ⌊t u / w⌋ (e u))
    rw [← Finset.mul_sum] at hs
    rw [mul_comm 13 A, mul_assoc]
    exact hs.mul_left A
  let F (j : ℤ) := (m j - m (j + 1)) ^ 2 / W m j
  have hF (j : ℤ) : 0 ≤ F j := div_nonneg (sq_nonneg _) (hW j)
  have hle (j : ℤ) : F j ≤ A * ∑ u ∈ J, B u j := by
    unfold F
    rcases (hW j).eq_or_lt with hz | hp
    · rw [← hz, div_zero]
      exact mul_nonneg hA (Finset.sum_nonneg fun u hu => hB u hu j)
    apply (div_le_iff₀ hp).mpr
    refine (h j).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) hA) hp.le)
    intro u hu
    split
    · rename_i ht
      have hmem : j ∈ I u := near_index hw hl ht
      simp [B, hmem]
    · exact hB u hu j
  have hfs := Summable.of_nonneg_of_le hF hle hsum.summable
  refine (cost_le_window m hm (mass_support_finite ν hw hν)).trans ?_
  exact mul_le_mul_of_nonneg_left
    ((hfs.tsum_le_tsum hle hsum.summable).trans_eq hsum.tsum_eq) (by norm_num)

end Parabolic.TimeTent
