-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeatTest
public import Parabolic.HeatSmooth

@[expose] public section
open Set Filter
open scoped Topology
noncomputable section
namespace Parabolic

variable {d : ℕ} {a b h : ℝ} {g : Point d → ℝ}

theorem continuous_window (a b : ℝ) : Continuous (window a b : Point d → ℝ) := by
  have hχ := contDiff_χ.continuous
  exact (hχ.comp (continuous_gauge.div_const _)).mul (hχ.comp
    (continuous_const.sub ((continuous_const.mul continuous_gauge).div_const _)))

/-- The inner cutoff removes the only possible singularity of the heat kernel. -/
theorem continuous_window_heat (s : ℝ) (ha : 0 < a) (b : ℝ) :
    Continuous (fun z : Point d => window a b z * heat s z) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst z
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    have h0 : gauge (0 : Point d) < a := by rwa [gauge_zero]
    filter_upwards [(continuous_gauge.tendsto 0).eventually_lt_const h0] with y hy
    exact (show window a b y * heat s y = 0 by rw [window_small ha b hy.le, zero_mul]).symm
  · exact (continuous_window a b).continuousAt.mul (contDiffAt_heat s hz).continuousAt

theorem window_heat_neg (s a b : ℝ) (z : Point d) :
    window a b (-z) * heat s (-z) = window a b z * heat s z := by
  simp only [window, gauge_neg, heat_neg]

theorem window_heat_symm (s a b : ℝ) (p q : Point d) :
    window a b (par p q) * heat s (par p q) =
      window a b (par q p) * heat s (par q p) := by
  rw [← par_neg p q, window_heat_neg]

/-- Swapping the two points changes only the sign of the test difference. -/
theorem window_heat_test_swap (s a b : ℝ) (g : Point d → ℝ) (p q : Point d) :
    (g p - g q) * (window a b (par p q) * heat s (par p q)) =
      -((g q - g p) * (window a b (par q p) * heat s (par q p))) := by
  rw [window_heat_symm s a b p q, ← neg_mul, neg_sub]

theorem continuous_window_heat_test (s : ℝ) (ha : 0 < a) (b : ℝ) (hg : Continuous g) :
    Continuous (fun z : Point d × Point d =>
      (g z.1 - g z.2) * (window a b (par z.1 z.2) * heat s (par z.1 z.2))) :=
  ((hg.comp continuous_fst).sub (hg.comp continuous_snd)).mul
    ((continuous_window_heat s ha b).comp continuous_uncurry_par)

/-- Both endpoints of a nonzero test belong to the enlarged ball. Closure
then gives the same localization for the topological support. -/
theorem tsupport_window_heat_test (s a : ℝ) (hb : 0 < b)
    (hs : Function.support g ⊆ ball par 0 h) :
    tsupport (fun z : Point d × Point d =>
      (g z.1 - g z.2) * (window a b (par z.1 z.2) * heat s (par z.1 z.2))) ⊆
      closedBall par 0 (h+b) ×ˢ closedBall par 0 (h+b) := by
  have hK := isCompact_closedBall_par (0 : Point d) (h+b)
  refine closure_minimal ?_ (hK.prod hK).isClosed
  rintro ⟨p,q⟩ hpq
  change (g p - g q) * (window a b (par p q) * heat s (par p q)) ≠ 0 at hpq
  have hdist : gauge (par p q) < b := by
    by_contra! hfar
    exact hpq (by rw [window_large a hb hfar, zero_mul, mul_zero])
  have step (u v : Point d) (hu : g u ≠ 0) (huv : gauge (par u v) < b) :
      u ∈ closedBall par 0 (h+b) ∧ v ∈ closedBall par 0 (h+b) := by
    have h0 : gauge (par 0 u) < h := hs hu
    exact ⟨h0.le.trans (le_add_of_nonneg_right hb.le),
      (par_triangle 0 u v).trans (add_le_add h0.le huv.le)⟩
  by_cases hp : g p = 0
  · have hq : g q ≠ 0 := fun hq => hpq (by rw [hp, hq, sub_self, zero_mul])
    exact (step q p hq (by rwa [gauge_par_comm q p])).symm
  · exact step p q hp hdist

theorem hasCompactSupport_window_heat_test (s a : ℝ) (hb : 0 < b) (hc : HasCompactSupport g) :
    HasCompactSupport (fun z : Point d × Point d =>
      (g z.1 - g z.2) * (window a b (par z.1 z.2) * heat s (par z.1 z.2))) := by
  have hd : Continuous (fun p : Point d => gauge (par 0 p)) :=
    continuous_gauge.comp (continuous_const.sub continuous_id)
  obtain ⟨R,hR⟩ := (show IsCompact (tsupport g) from hc).bddAbove_image hd.continuousOn
  have hs : Function.support g ⊆ ball par 0 (R+1) := by
    intro p hp
    have hle : gauge (par 0 p) ≤ R := hR (mem_image_of_mem _ (subset_tsupport g hp))
    exact hle.trans_lt (lt_add_one R)
  have hK := isCompact_closedBall_par (0 : Point d) (R+1+b)
  exact (hK.prod hK).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_window_heat_test s a hb hs)

end Parabolic
