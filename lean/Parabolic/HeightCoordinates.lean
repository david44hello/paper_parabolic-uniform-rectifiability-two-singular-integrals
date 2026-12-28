-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeightComponentBound

@[expose] public section
open scoped RealInnerProductSpace
noncomputable section
namespace Parabolic

variable {d : ℕ}

/-- Every coordinate of the projected unit direction has absolute value at most one. -/
theorem height_coord_le_one (V : Submodule ℝ (Space d)) {e : Space d}
    (he : ‖e‖ = 1) (i : Fin d) :
    |(Vᗮ.starProjection e) i| ≤ 1 :=
  (PiLp.norm_apply_le (Vᗮ.starProjection e) i).trans
    ((Vᗮ.norm_starProjection_apply_le e).trans_eq he)

/-- The squared coefficients have sum at most one, independently of dimension. -/
theorem height_coord_sum_sq_le_one (V : Submodule ℝ (Space d)) {e : Space d}
    (he : ‖e‖ = 1) :
    ∑ i : Fin d, ((Vᗮ.starProjection e) i)^2 ≤ 1 := by
  rw [← EuclideanSpace.real_norm_sq_eq]
  exact pow_le_one₀ (norm_nonneg _) ((Vᗮ.norm_starProjection_apply_le e).trans_eq he)

/-- Self-adjointness moves the projection onto the direction. Subtracting
two heights cancels the offset, leaving the spatial heat kernel pairing. -/
theorem height_coord_evenHeat (V : Submodule ℝ (Space d)) (e : Space d)
    (s : ℝ) {δ : ℝ} (hδ : 0 < δ) (a : Space d) (p q : Point d) :
    (∑ i : Fin d, (Vᗮ.starProjection e) i * evenHeat s (par p q) i) =
      δ * (heightComponent δ a V e p - heightComponent δ a V e q) * heat s (par p q) := by
  have hdiff : δ * (heightComponent δ a V e p - heightComponent δ a V e q) =
      inner ℝ e (Vᗮ.starProjection (par p q).1) := by
    rw [heightComponent, heightComponent, ← sub_div, mul_div_cancel₀ _ hδ.ne',
      ← inner_sub_right, ← map_sub, show p.1 - a - (q.1 - a) = p.1 - q.1 by abel]
    rfl
  calc
    _ = inner ℝ (Vᗮ.starProjection e) (evenHeat s (par p q)) := by
      simp only [PiLp.inner_apply, Real.inner_apply]
    _ = _ := by
      rw [evenHeat, real_inner_smul_right, Vᗮ.inner_starProjection_left_eq_right, hdiff, mul_comm]

/-- Cauchy–Schwarz for the same coefficients against an arbitrary real family. -/
theorem height_coord_cauchy (V : Submodule ℝ (Space d)) {e : Space d}
    (he : ‖e‖ = 1) (z : Fin d → ℝ) :
    |∑ i : Fin d, (Vᗮ.starProjection e) i * z i|^2 ≤ ∑ i : Fin d, (z i)^2 := by
  rw [sq_abs]
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (Vᗮ.starProjection e) z).trans
    (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (height_coord_sum_sq_le_one V he))

end Parabolic
