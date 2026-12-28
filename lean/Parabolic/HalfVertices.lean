-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Simplex
public import Parabolic.FitMean

@[expose] public section
open MeasureTheory Set
open scoped RealInnerProductSpace
noncomputable section
namespace Parabolic

variable {d m k : ℕ}

/-- The projection onto a smaller plane has a nonzero kernel on the range of L. -/
private theorem range_unit_normal (L : Space m →ₗᵢ[ℝ] Space d)
    (V : Submodule ℝ (Space d)) (hdim : Module.finrank ℝ V < m) :
    ∃ u ∈ LinearMap.range L.toLinearMap, u ∈ Vᗮ ∧ ‖u‖ = 1 := by
  let P : Space m →ₗ[ℝ] V := V.orthogonalProjectionOnto.toLinearMap.comp L.toLinearMap
  have hker : LinearMap.ker P ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa [Space] using hdim)
  obtain ⟨v, hv, hv₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have ho : L v ∈ Vᗮ := V.orthogonalProjectionOnto_eq_zero_iff.mp (LinearMap.mem_ker.mp hv)
  have hp : 0 < ‖L v‖ := by rw [L.norm_map]; exact norm_pos_iff.mpr hv₀
  refine ⟨‖L v‖⁻¹ • L v, (LinearMap.range L.toLinearMap).smul_mem _ ⟨v, rfl⟩,
    Vᗮ.smul_mem _ ho, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hp).le, inv_mul_cancel₀ hp.ne']

/-- In a full spatial slice, either the center or a quarter-radius step
normal to the comparison plane has height at least one eighth of the radius. -/
theorem vertex_of_spatial_slice (L : Space m →ₗᵢ[ℝ] Space d) {E : Set (Point d)}
    {p : Point d} (hp : p ∈ E)
    (hslice : ∀ u ∈ LinearMap.range L.toLinearMap, (p.1 + u, p.2) ∈ E)
    {r : ℝ} (hr : 0 < r) (a : Space d) (V : Submodule ℝ (Space d))
    (hdim : Module.finrank ℝ V < m) :
    ∃ q ∈ E, q ∈ ball par p (r / 2) ∧ (1 / 8 : ℝ) * r ≤ spatialDistance a V q := by
  by_cases hfar : (1 / 8 : ℝ) * r ≤ spatialDistance a V p
  · refine ⟨p, hp, ?_, hfar⟩
    simpa [ball, par] using half_pos hr
  obtain ⟨u, hu, ho, hnorm⟩ := range_unit_normal L V hdim
  let q : Point d := (p.1 + (r / 4) • u, p.2)
  have hq : q ∈ E := hslice _ ((LinearMap.range L.toLinearMap).smul_mem _ hu)
  have hstep : q.1 - p.1 = (r / 4) • u := add_sub_cancel_left _ _
  have hlen : ‖(r / 4) • u‖ = r / 4 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ r / 4), hnorm, mul_one]
  have hball : q ∈ ball par p (r / 2) := by
    change gauge (par p q) < r / 2
    rw [gauge_par_comm]
    change gauge (q.1 - p.1, p.2 - p.2) < r / 2
    rw [hstep, sub_self, gauge_time_zero, hlen]
    linarith
  have hsep : r / 4 ≤ spatialDistance a V q + spatialDistance a V p := by
    rw [spatialDistance_eq_norm_starProjection, spatialDistance_eq_norm_starProjection]
    have h := norm_sub_le (Vᗮ.starProjection (q.1 - a)) (Vᗮ.starProjection (p.1 - a))
    rw [← map_sub, sub_sub_sub_cancel_right, hstep, map_smul,
      Vᗮ.starProjection_eq_self_iff.mpr ho, hlen] at h
    exact h
  exact ⟨q, hq, hball, by linarith⟩

theorem non_square_half (L : Space (k + 1) →ₗᵢ[ℝ] Space d) (T : Set ℝ)
    (μ : Measure (Point d)) {C : ℝ} (hμ : ADR par ((k : ℝ) + 2) C μ)
    (hD : ∀ R : ℝ, Below par μ R)
    (hsupp : μ.support = {p | p.1 ∈ LinearMap.range L.toLinearMap ∧ p.2 ∈ T}) :
    ∀ M : ℝ, ¬ Square par μ ((k : ℝ) + 2) k M := by
  refine not_square_of_vertices hμ (by norm_num : (0 : ℝ) < 1 / 8) zero_lt_one (hD 1) ?_
  intro p hp r hr _ a V hV
  refine vertex_of_spatial_slice L hp ?_ hr a V (by omega)
  intro u hu
  rw [hsupp] at hp ⊢
  exact ⟨(LinearMap.range L.toLinearMap).add_mem hp.1 hu, hp.2⟩

end Parabolic
