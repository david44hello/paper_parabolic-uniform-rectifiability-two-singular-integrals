-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.FitMean

@[expose] public section
open scoped RealInnerProductSpace
noncomputable section
namespace Parabolic

variable {d k : ℕ}

/-- Slice V by the functional given by the normal component of y relative
to U. The same slice works for every affine offset and every test point. -/
theorem slice_plane_linear (V U : Submodule ℝ (Space d)) (y : Space d)
    (hy : y ∈ V) (hy1 : ‖y‖ = 1) (hD : 0 < ‖Uᗮ.starProjection y‖) :
    ∃ W : Submodule ℝ (Space d), W ≤ V ∧
      Module.finrank ℝ W + 1 = Module.finrank ℝ V ∧
      ∀ (a : Space d) (q : Point d),
        ‖Uᗮ.starProjection y‖ * spatialDistance a W q ≤
          2 * spatialDistance a V q + spatialDistance a U q := by
  let w := Uᗮ.starProjection y
  have hw : 0 < ‖w‖ := hD
  have hw₁ : ‖w‖ ≤ 1 := (Uᗮ.norm_starProjection_apply_le y).trans_eq hy1
  have horth : ∀ u ∈ U, inner ℝ w u = 0 :=
    (U.mem_orthogonal' w).mp (Uᗮ.starProjection_apply_mem y)
  have hwy : inner ℝ w y = ‖w‖ ^ 2 := by
    calc
      _ = inner ℝ w (y - U.starProjection y) := by
        rw [inner_sub_right, horth _ (U.starProjection_apply_mem y), sub_zero]
      _ = _ := by
        rw [← Submodule.starProjection_orthogonal_val]
        exact real_inner_self_eq_norm_sq w
  let L : Module.Dual ℝ V := (innerSL ℝ w).toLinearMap.comp V.subtype
  have hL : L ≠ 0 := by
    intro h
    have hz : inner ℝ w y = 0 := LinearMap.congr_fun h (⟨y, hy⟩ : V)
    exact (sq_pos_of_pos hw).ne' (hwy.symm.trans hz)
  let W := (LinearMap.ker L).map V.subtype
  refine ⟨W, ?_, ?_, ?_⟩
  · rintro _ ⟨v, _, rfl⟩
    exact v.property
  · unfold W
    rw [Submodule.finrank_map_subtype_eq]
    exact Module.Dual.finrank_ker_add_one_of_ne_zero hL
  intro a q
  let z := q.1 - a
  let v := V.starProjection z
  let u := U.starProjection z
  let t := inner ℝ w v / ‖w‖ ^ 2
  have ht : t * ‖w‖ ^ 2 = inner ℝ w v := div_mul_cancel₀ _ (sq_pos_of_pos hw).ne'
  have hmem : v - t • y ∈ W := by
    have hv : v - t • y ∈ V := V.sub_mem (V.starProjection_apply_mem z) (V.smul_mem t hy)
    refine ⟨⟨v - t • y, hv⟩, ?_, rfl⟩
    change inner ℝ w (v - t • y) = 0
    rw [inner_sub_right, real_inner_smul_right, hwy, ht, sub_self]
  have hshift : ‖w‖ * |t| ≤ dist v u := by
    apply (mul_le_mul_iff_right₀ hw).mp
    calc
      _ = |t * ‖w‖ ^ 2| := by rw [abs_mul, abs_of_nonneg (sq_nonneg ‖w‖)]; ring
      _ = |inner ℝ w (v - u)| := by
        rw [ht, inner_sub_right, horth u (U.starProjection_apply_mem z), sub_zero]
      _ ≤ _ := by rw [dist_eq_norm]; exact abs_real_inner_le_norm w (v - u)
  have hclose : spatialDistance a W q ≤ dist z v + |t| := by
    calc
      _ ≤ dist z (v - t • y) := Metric.infDist_le_dist_of_mem hmem
      _ ≤ dist z v + dist v (v - t • y) := dist_triangle _ _ _
      _ = _ := by rw [dist_eq_norm v, sub_sub_cancel, norm_smul, Real.norm_eq_abs, hy1, mul_one]
  have hV : spatialDistance a V q = dist z v := (V.dist_starProjection_eq_infDist z).symm
  have hU : spatialDistance a U q = dist z u := (U.dist_starProjection_eq_infDist z).symm
  rw [hV, hU]
  refine (mul_le_mul_of_nonneg_left hclose hw.le).trans ?_
  rw [mul_add]
  have htri := dist_triangle v z u
  rw [dist_comm v z] at htri
  linarith only [hshift, htri, mul_le_of_le_one_left (dist_nonneg (x := z) (y := v)) hw₁]

/-- Squared distance to a single (k-1)-plane is controlled by the two
original squared distances, with loss inverse quadratic in the separation. -/
theorem slice_plane (V U : Submodule ℝ (Space d)) (hV : Module.finrank ℝ V = k)
    (y : Space d) (hy : y ∈ V) (hy1 : ‖y‖ = 1) (hD : 0 < ‖Uᗮ.starProjection y‖) :
    ∃ W : Submodule ℝ (Space d), Module.finrank ℝ W = k - 1 ∧
      ∀ (a : Space d) (q : Point d),
        ‖Uᗮ.starProjection y‖ ^ 2 * spatialDistance a W q ^ 2 ≤
          8 * (spatialDistance a V q ^ 2 + spatialDistance a U q ^ 2) := by
  obtain ⟨W, _, hdim, hle⟩ := slice_plane_linear V U y hy hy1 hD
  rw [hV] at hdim
  refine ⟨W, by omega, ?_⟩
  intro a q
  have hW : 0 ≤ spatialDistance a W q := Metric.infDist_nonneg
  rw [← mul_pow]
  refine (pow_le_pow_left₀ (mul_nonneg hD.le hW) (hle a q) 2).trans ?_
  nlinarith only [sq_nonneg (2 * spatialDistance a V q - spatialDistance a U q),
    sq_nonneg (spatialDistance a U q)]

end Parabolic
