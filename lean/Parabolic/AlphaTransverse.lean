-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.AlphaSlope
public import Parabolic.AlphaNormal
public import Parabolic.AlphaContact
public import Parabolic.EmbedBeta

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

open scoped RealInnerProductSpace
namespace Alpha

variable {d k : ℕ} {s C L : ℝ}

/-- The orthogonal coordinates along the first block and the normal part. -/
def block (d : ℕ) := (LinearMap.adjoint (firstBlock d).toLinearMap).toContinuousLinearMap

def normal (d : ℕ) : Space (d+d) →L[ℝ] Space (d+d) :=
  ContinuousLinearMap.id ℝ _ - (firstBlock d).toContinuousLinearMap.comp (block d)

theorem block_left (x : Space d) : block d (firstBlock d x) = x :=
  linearIsometry_adjoint_apply _ _

theorem block_bound (d : ℕ) : ‖block d‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  exact norm_adjoint_linearIsometry_le _ _

theorem normal_eq (z : Space (d+d)) :
    normal d z = z - firstBlock d (block d z) := rfl

theorem normal_zero (x : Space d) : normal d (firstBlock d x) = 0 := by
  rw [normal_eq, block_left, sub_self]

theorem normal_bound (d : ℕ) : ‖normal d‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => ?_
  have he : inner ℝ z (firstBlock d (block d z)) = ‖block d z‖^2 := by
    rw [← real_inner_self_eq_norm_sq]
    exact (LinearMap.adjoint_inner_left (firstBlock d).toLinearMap (block d z) z).symm
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [normal_eq, norm_sub_sq_real, he, (firstBlock d).norm_map]
  linarith only [sq_nonneg ‖block d z‖]

theorem projection_inverse {U : Space k →ₗᵢ[ℝ] Space (d+d)}
    (h : ‖(normal d).comp U.toContinuousLinearMap‖ ≤ 1/2) (x : Space k) :
    ‖x‖ ≤ 2 * ‖block d (U x)‖ := by
  have h₁ : ‖normal d (U x)‖ ≤ 1/2 * ‖x‖ :=
    ((normal d).comp U.toContinuousLinearMap).le_of_opNorm_le h x
  have h₂ := norm_sub_norm_le (U x) (firstBlock d (block d (U x)))
  rw [normal_eq] at h₁
  rw [U.norm_map, (firstBlock d).norm_map] at h₂
  linarith

/-- If the ambient error is sufficiently small, projection is injective
on the horizontal plane. The weighted normal displacement remains linear
in the ambient error. -/
theorem transverse (d k : ℕ) (hs : 0 < s) (hC : 0 < C) (hL : 1 ≤ L) :
    ∃ b D : ℝ, 0 < b ∧ 0 < D ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      0 ∈ μ.support → Below par μ 1 →
      ∀ (a : Space (d+d)) (U : Space k →ₗᵢ[ℝ] Space (d+d)) (c ε : ℝ),
      0 ≤ c → 0 ≤ ε → ε < b → AmbientFlat (lifted μ) a U c (10 * L) ε →
      (∃ v, ‖a + U v‖ < 1) ∧ (∀ x, ‖x‖ ≤ 2 * ‖block d (U x)‖) ∧
      c * (∫ z : Point k in {z | gauge (a + U z.1, z.2) ≤ 5 * L},
        ‖normal d (a + U z.1)‖) ≤ D * ε := by
  obtain ⟨b,hb,hc⟩ := alpha_contact k d hs hC
  obtain ⟨D,hD,hn⟩ := normal_distance_test d k L hL
  obtain ⟨A,hA,hsl⟩ := normal_slope k d
  refine ⟨min b (b/(2*A*D)),D,by positivity,hD,?_⟩
  intro μ hμ h0 h1 a U c ε hc' hε he h
  have : μ.Regular := hμ.regular
  obtain ⟨he₁,he₂⟩ := lt_min_iff.mp he
  obtain ⟨hbc,v,hv⟩ := hc μ hμ h0 h1 L hL a U c hc' ε hε he₁ h
  have hi := hn μ (normal d) (normal_bound _) normal_zero a U c ε hc' hε h
  refine ⟨⟨v,hv⟩,projection_inverse ?_,hi⟩
  have hh := (le_add_of_nonneg_left (norm_nonneg _)).trans (hsl L hL a U (normal d) v hv)
  have hl := mul_le_mul_of_nonneg_left hh hc'
  have hu := mul_le_mul_of_nonneg_left hi hA.le
  have hlt := (lt_div_iff₀ (by positivity : 0 < 2*A*D)).mp he₂
  apply le_of_mul_le_mul_left _ (hb.trans_le hbc)
  linarith only [hl,hu,hlt,hbc]

end Alpha

end Parabolic
