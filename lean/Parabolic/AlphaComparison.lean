-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.AlphaTransverse
public import Parabolic.AlphaTransport
public import Parabolic.IntrinsicScaleBack
public import Parabolic.GroupScale
public import Parabolic.PlaneAlpha
public import Parabolic.MetricData

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d k : ℕ} {s C L : ℝ}

/-- Small ambient errors give intrinsic fits. The extension evaluates the
same test on the subgroup, and the plane pullback translates time on each
fiber. Its integral error uses the normal distance test with its density. -/
theorem small_ambient_plane (d k : ℕ) (hs : 0 < s) (hC : 0 < C) (hL : 1 ≤ L) :
    ∃ b A : ℝ, 0 < b ∧ 0 < A ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      0 ∈ μ.support → Below par μ 1 →
      ∀ ε : ℝ, 0 ≤ ε → ε < b →
      ∀ (a : Space (d+d)) (U : Space k →ₗᵢ[ℝ] Space (d+d)) (c : ℝ),
      0 ≤ c → AmbientFlat (lifted μ) a U c (10 * L) ε →
      PlaneComparison μ k s 0 1 L (A * ε) := by
  obtain ⟨b,D,hb,hD,ht⟩ := Alpha.transverse d k hs hC hL
  refine ⟨b,10 + 10*D,hb,by positivity,?_⟩
  intro μ hμ h0 h1 ε hε he a U c hc h
  obtain ⟨⟨v,hv⟩,hU,hn⟩ := ht μ hμ h0 h1 a U c ε hc hε he h
  obtain ⟨P,J,hJ,htr⟩ := alpha_transport _ Alpha.block_left (Alpha.block_bound d)
    L hL a U v hv hU
  refine ⟨Alpha.block d a, P, c * J, mul_nonneg hc hJ.le, ?_⟩
  intro f hf _ hsub B hB hflip
  rw [one_mul] at hsub
  obtain ⟨g,hg,hk,hgsub,hlip,heq,herr⟩ := htr f hf hsub B hB hflip
  have hmain := h g hg hk hgsub (10*B) (by positivity) hlip
  rw [lifted, (subgroup_isometry d).isClosedEmbedding.measurableEmbedding.integral_map] at hmain
  simp only [heq] at hmain
  let I := ∫ z : Point k, g (a + U z.1, z.2)
  let K := ∫ z : Point k, f (Alpha.block d a + P z.1,z.2)
  let E := ∫ z : Point k in {z | gauge (a + U z.1, z.2) ≤ 5 * L},
    ‖Alpha.normal d (a + U z.1)‖
  have hi : |c*I - c*J*K| ≤ 10*B*(D*ε) := by
    rw [mul_assoc c J K, ← mul_sub, abs_mul, abs_of_nonneg hc]
    refine (mul_le_mul_of_nonneg_left (show |I-J*K| ≤ 10*B*E from herr) hc).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hn (by positivity)
  rw [Real.one_rpow, one_mul]
  exact (abs_sub_le _ (c*I) _).trans ((add_le_add hmain hi).trans_eq (by ring))

/-- Linear comparison in Lemma 2.1, including the truncation of the
ambient error at one. The lattice and its ratio play no role here. -/
theorem alpha_comparison (hk : k < d) (hs : s = (k : ℝ)+2) (hC : 0 < C)
    (L : ℝ) (hL : 1 ≤ L) :
    ∃ D : ℝ, 0 < D ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      ∀ p ∈ μ.support, ∀ r : ℝ, 0 < r → Below par μ r →
      alphaError μ k s p r L ≤ ENNReal.ofReal D *
        min 1 (groupAlpha (lifted μ) k s (subgroup d p) r (10*L)) := by
  subst s
  let s := (k:ℝ)+2
  have hs : 0 < s := by unfold s; positivity
  obtain ⟨b,A,hb,hA,hsmall⟩ := small_ambient_plane d k hs hC hL
  obtain ⟨G,hG,hgrowth⟩ := (par_homogeneous (d := d)).growth_all gauge_par_comm par_triangle hs.le hC
  obtain ⟨W,hW,hlarge⟩ := alphaError_uniform hk.le s hG (zero_lt_one.trans_le hL)
  let D := max W (max A (W/b))
  have hD : 0 < D := hW.trans_le (le_max_left _ _)
  refine ⟨D,hD,?_⟩
  intro μ hμ p hp r hr hd
  have hbound := hlarge μ (hgrowth μ hμ) p r hr
  rw [mul_min_of_nonneg _ _ (by positivity),mul_one]
  refine le_min (hbound.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (ambientAlpha_le_groupAlpha μ k p hr (10*L) (rfl : s = (k:ℝ)+2)) zero_le)
  unfold ambientAlpha
  simp_rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr hD).ne' ENNReal.ofReal_ne_top]
  refine le_iInf fun ε => le_iInf fun hε => le_iInf fun hcomp => ?_
  rw [← ENNReal.ofReal_mul hD.le]
  by_cases he : ε < b
  · obtain ⟨a,U,c,hc,h⟩ := hcomp
    have h1 : Below par (normalizeMeasure par s μ p r) 1 := by
      rw [par_homogeneous.below_normalizeMeasure_iff hr, mul_one]
      exact hd
    have hfit := hsmall _ (hμ.normalize par_homogeneous p hr)
      (par_homogeneous.zero_mem_support_normalizeMeasure hr s hp) h1 ε hε he a U c hc h
    exact ((PlaneComparison.scale_back hr hfit).alphaError_le (mul_nonneg hA.le hε)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        ((le_max_left _ _).trans (le_max_right _ _)) hε))
  have hh : W / b ≤ D := (le_max_right _ _).trans (le_max_right _ _)
  exact hbound.trans (ENNReal.ofReal_le_ofReal (((div_le_iff₀ hb).mp hh).trans
    (mul_le_mul_of_nonneg_left (le_of_not_gt he) hD.le)))

end Parabolic
