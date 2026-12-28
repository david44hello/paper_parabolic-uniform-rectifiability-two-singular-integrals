-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Definitions

@[expose] public section
noncomputable section
namespace Parabolic.Odd

/-- The time direction is indexed by none and the spatial directions by some. -/
def unitCoord (d : ℕ) : Option (Fin d) → Point d := fun i =>
  match i with
  | none => (0, 1)
  | some j => (EuclideanSpace.single j 1, 0)

variable {d n : ℕ}

private def coord (x : Point d) : Option (Fin d) → ℝ
  | none => x.2
  | some j => x.1 j

private theorem norm_coord_le (x : Point d) (i : Option (Fin d)) :
    ‖coord x i‖ ≤ ‖x‖ := by
  rw [Prod.norm_def]
  cases i with
  | none => exact le_max_right _ _
  | some j => exact (PiLp.norm_apply_le x.1 j).trans (le_max_left _ _)

private theorem coord_expansion (x : Point d) :
    ∑ i : Option (Fin d), coord x i • unitCoord d i = x := by
  apply Prod.ext
  · rw [Prod.fst_sum]
    ext j
    rw [WithLp.ofLp_sum, Finset.sum_apply, Fintype.sum_option]
    simp [coord, unitCoord, EuclideanSpace.single, PiLp.smul_apply, mul_ite]
  · rw [Prod.snd_sum, Fintype.sum_option]
    simp [coord, unitCoord]

/-- Expand in each argument and bound each of the (d+1)^n coordinate
terms. This includes the single empty tuple when n = 0. -/
theorem coord_norm_bound
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin n => Point d) ℝ)
    (B : ℝ) (hB : 0 ≤ B)
    (hT : ∀ i : Fin n → Option (Fin d), |T (fun j => unitCoord d (i j))| ≤ B) :
    ‖T‖ ≤ ((d : ℝ) + 1) ^ n * B := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun x => ?_
  have he := T.map_sum (α := fun _ => Option (Fin d))
    (fun j i => coord (x j) i • unitCoord d i)
  simp_rw [coord_expansion] at he
  rw [he]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin n → Option (Fin d), (∏ j, ‖x j‖) * B := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [T.map_smul_univ (fun j => coord (x j) (i j)) (fun j => unitCoord d (i j)),
        norm_smul, norm_prod]
      exact mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun j _ => norm_coord_le (x j) (i j))) (by rw [Real.norm_eq_abs]; exact hT i)
        (norm_nonneg _) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
        Fintype.card_option, Fintype.card_fin, Fintype.card_fin,
        Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      ring

theorem coord_norm (d n : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ T : ContinuousMultilinearMap ℝ (fun _ : Fin n => Point d) ℝ,
      ∀ B : ℝ, 0 ≤ B →
      (∀ i : Fin n → Option (Fin d), |T (fun j => unitCoord d (i j))| ≤ B) →
      ‖T‖ ≤ D * B :=
  ⟨((d : ℝ) + 1) ^ n, by positivity, coord_norm_bound⟩

/-- A parabolic dilation weights a time derivative by r² and a spatial
derivative by r. -/
def coordScale (r : ℝ) : Option (Fin d) → ℝ
  | none => r ^ 2
  | some _ => r

theorem scale_unitCoord (r : ℝ) (i : Option (Fin d)) :
    scale r (unitCoord d i) = coordScale r i • unitCoord d i := by
  cases i <;> simp [scale, unitCoord, coordScale, Prod.smul_mk]

theorem apply_scale_unitCoord
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin n => Point d) ℝ)
    (r : ℝ) (i : Fin n → Option (Fin d)) :
    T (fun j => scale r (unitCoord d (i j))) =
      (∏ j, coordScale r (i j)) * T (fun j => unitCoord d (i j)) := by
  simp_rw [scale_unitCoord]
  rw [T.map_smul_univ (fun j => coordScale r (i j)) (fun j => unitCoord d (i j)),
    smul_eq_mul]

/-- Coordinate form of the iterated chain rule, with an arbitrary
constant multiplier. Only smoothness at the scaled point is used. -/
theorem iteratedFDeriv_mul_scale_unitCoord {K : Point d → ℝ}
    (c r : ℝ) (x : Point d) (i : Fin n → Option (Fin d))
    (hK : ContDiffAt ℝ n K (scale r x)) :
    iteratedFDeriv ℝ n (fun y => c * K (scale r y)) x (fun j => unitCoord d (i j)) =
      c * (∏ j, coordScale r (i j)) *
        iteratedFDeriv ℝ n K (scale r x) (fun j => unitCoord d (i j)) := by
  let S : Point d →L[ℝ] Point d :=
    (r • ContinuousLinearMap.fst ℝ (Space d) ℝ).prod
      ((r ^ 2) • ContinuousLinearMap.snd ℝ (Space d) ℝ)
  have hk : ContDiffAt ℝ n K (S x) := hK
  obtain ⟨U, ho, hx, hu⟩ := hk.contDiffOn' le_rfl (by simp)
  have hU : ContDiffOn ℝ n K U := by simpa using hu
  have ho' : IsOpen (S ⁻¹' U) := ho.preimage S.continuous
  have he := S.iteratedFDerivWithin_comp_right hU ho.uniqueDiffOn ho'.uniqueDiffOn hx
    (i := n) le_rfl
  rw [iteratedFDerivWithin_of_isOpen n ho' (show x ∈ S ⁻¹' U from hx),
    iteratedFDerivWithin_of_isOpen n ho hx] at he
  change iteratedFDeriv ℝ n (c • (K ∘ S)) x (fun j => unitCoord d (i j)) = _
  rw [iteratedFDeriv_const_smul_apply (hk.comp x S.contDiff.contDiffAt), he,
    smul_apply, smul_eq_mul,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, mul_assoc]
  exact congrArg (c * ·) (apply_scale_unitCoord (iteratedFDeriv ℝ n K (scale r x)) r i)

end Parabolic.Odd
