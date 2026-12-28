-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.TentUniform
public import Parabolic.PairTail

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d : ℕ} {s C : ℝ} {ν : Measure (Point d)}
  {μ : ℕ → Measure (Point d)} {g : Point d → ℝ}

/-- A fixed test at zero supplies a correction for the moving means.
The radius one bound is needed only eventually. -/
theorem correction_coefficients (hC : 0 < C) (hμ : ∀ j, ADR par s C (μ j))
    (hz : ∀ j, 0 ∈ (μ j).support) (hd : ∀ᶠ j in atTop, Below par (μ j) 1)
    (hw : Inputs.WeakOn μ ν univ) (hg : Continuous g) (hc : HasCompactSupport g)
    (hzero : (∫ p, g p ∂ν) = 0) :
    ∃ t : ℕ → ℝ, Tendsto t atTop (𝓝 0) ∧
      ∀ᶠ j in atTop, |t j| ≤ 1 ∧
        (∫ p, g p - t j * vertexTent 0 1 p ∂μ j) = 0 := by
  let η := vertexTent (0 : Point d) 1
  have hη : Continuous η := continuous_vertexTent _ _
  have hηc : HasCompactSupport η := vertexTent_compact_two
    (show (0 : Point d) ∈ closedBall par 0 1 from by
      change gauge (par 0 (0 : Point d)) ≤ 1; simp [par]) le_rfl
  have h₁ := hw g hg hc (subset_univ _)
  rw [hzero] at h₁
  have h₂ := hw η hη hηc (subset_univ _)
  have hpos : 0 < ∫ p, η p ∂ν := by
    refine lt_of_lt_of_le (by positivity : 0 < ((1:ℝ)/2)^(s+1)/C) (ge_of_tendsto h₂ ?_)
    exact hd.mono fun j hj => integral_vertexTent_lower (hμ j) (hz j) zero_lt_one hj
  let t := fun j => (∫ p, g p ∂μ j) / ∫ p, η p ∂μ j
  have ht : Tendsto t atTop (𝓝 0) := by
    have h := h₁.div h₂ hpos.ne'
    rw [zero_div] at h
    exact h
  refine ⟨t,ht,?_⟩
  filter_upwards [ht.abs.eventually_lt_const (by simp : |(0:ℝ)| < 1),
    h₂.eventually_const_lt hpos] with j hj hj'
  have := (hμ j).regular
  refine ⟨hj.le,?_⟩
  change (∫ p, g p - t j * η p ∂μ j) = 0
  rw [integral_sub (hg.integrable_of_hasCompactSupport hc)
    ((hη.integrable_of_hasCompactSupport hηc).const_mul _), integral_const_mul]
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ hj'.ne').symm

/-- Uniform support, Lipschitz and supremum bounds for the corrected tests. -/
theorem corrected_test_bounds (hg : Continuous g) (hc : HasCompactSupport g)
    {L : ℝ} (_hL : 0 < L) (hl : ∀ p q, |g p-g q| ≤ L * gauge (par p q)) :
    ∃ H B : ℝ, 1 ≤ H ∧ 0 < B ∧ ∀ t : ℝ, |t| ≤ 1 →
      let f := fun p => g p - t * vertexTent 0 1 p
      Continuous f ∧ Function.support f ⊆ ball par 0 H ∧ (∀ p, |f p| ≤ B) ∧
        ∀ p q, |f p-f q| ≤ (L+1) * gauge (par p q) := by
  have hk : IsCompact (tsupport g) := hc
  obtain ⟨r,hr,hsub⟩ := PairTail.exists_ball hk.isBounded 0
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨r+1,|B|+1,le_add_of_nonneg_left hr.le,by positivity,?_⟩
  intro t ht f
  refine ⟨hg.sub (continuous_const.mul (continuous_vertexTent _ _)),?_,?_,?_⟩
  · intro p hp
    by_contra hn
    have hz : g p = 0 := Function.notMem_support.mp (fun h => hn
      ((show gauge (par 0 p) < r from hsub (subset_tsupport _ h)).trans (lt_add_one r)))
    have hge : r+1 ≤ gauge (par 0 p) := le_of_not_gt hn
    have he : vertexTent 0 1 p = 0 := max_eq_right (by linarith)
    exact hp (by simp only [f,hz,he,mul_zero,sub_zero])
  · intro p
    have hu : |g p| ≤ |B| := by
      by_cases hp : g p = 0
      · simp [hp]
      rw [← Real.norm_eq_abs]
      exact (hB _ (subset_tsupport _ hp)).trans (le_abs_self _)
    refine (abs_sub _ _).trans (add_le_add hu ?_)
    rw [abs_mul,abs_of_nonneg (show 0 ≤ vertexTent 0 1 p from le_max_right _ _)]
    exact (mul_le_of_le_one_left (le_max_right _ _) ht).trans
      (max_le (sub_le_self _ (gauge_nonneg _)) zero_le_one)
  · intro p q
    unfold f
    rw [sub_sub_sub_comm,← mul_sub,add_mul,one_mul]
    refine (abs_sub _ _).trans (add_le_add (hl _ _) ?_)
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans (vertexTent_lipschitz _ _ _ _)

end Parabolic
