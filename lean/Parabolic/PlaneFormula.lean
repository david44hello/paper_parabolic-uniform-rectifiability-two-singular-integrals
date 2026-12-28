-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.PlaneBounds

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Parabolic

theorem primitive_derivative (t γ c : ℝ) (ht : t ≠ 0) :
    HasDerivAt (fun u => u * |u| ^ (-γ) * c) (c * (1 - γ) * |t| ^ (-γ)) t := by
  have hsign : ∃ r : ℝ, HasDerivAt (|·|) r t ∧ t * r = |t| := by
    rcases lt_or_gt_of_ne ht with h|h
    · exact ⟨-1, hasDerivAt_abs_neg h, by rw [abs_of_neg h]; ring⟩
    · exact ⟨1, hasDerivAt_abs_pos h, by rw [abs_of_pos h,mul_one]⟩
  obtain ⟨r,hr,htr⟩ := hsign
  have hx := abs_pos.mpr ht
  have hp : HasDerivAt (fun u : ℝ => u ^ (-γ)) ((-γ) * |t| ^ (-γ-1)) |t| :=
    Real.hasDerivAt_rpow_const (Or.inl hx.ne')
  have hd := ((hasDerivAt_id' t).mul (hp.comp t hr)).mul_const c
  have he : (1 * |t| ^ (-γ) + t * ((-γ) * |t| ^ (-γ-1) * r)) * c =
      c * (1 - γ) * |t| ^ (-γ) := by
    rw [Real.rpow_sub hx, Real.rpow_one]
    field_simp
    rw [← htr]
    ring
  rw [← he]
  exact hd

/-- Scalar product obstruction, exact spatial integral from Lemma 4.2. -/
theorem scalar_plane_formula {j : ℕ} {s t : ℝ} (hs : (j : ℝ) < s) (ht : t ≠ 0) :
    (∫ x : Space j, scalar s (x,t)) =
      (∫ x : Space j, gauge (x,(1:ℝ)) ^ (-s)) * (1 - (s - (j:ℝ))/2) *
        |t| ^ (-(s - (j:ℝ))/2) := by
  let c := ∫ x : Space j, gauge (x,(1:ℝ)) ^ (-s)
  have h := primitive_derivative t ((s - (j:ℝ))/2) c ht
  rw [show -(s - (j:ℝ))/2 = -((s - (j:ℝ))/2) by ring]
  apply (plane_hasDerivAt hs ht).2.unique
  apply h.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds ht] with u hu
  rw [primitive_plane_scaling s u hu, show ((j:ℝ)-s)/2 = -((s - (j:ℝ))/2) by ring]

theorem scalar_plane_pos {j : ℕ} {s t : ℝ} (hs : (j : ℝ) < s)
    (hupper : s < (j : ℝ) + 2) (ht : t ≠ 0) :
    0 < ∫ x : Space j, scalar s (x,t) := by
  rw [scalar_plane_formula hs ht]
  exact mul_pos (mul_pos (plane_constant_pos hs) (by linarith))
    (Real.rpow_pos_of_pos (abs_pos.mpr ht) _)

end Parabolic
