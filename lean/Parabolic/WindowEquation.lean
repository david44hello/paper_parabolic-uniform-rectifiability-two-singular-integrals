-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.WindowFar
public import Parabolic.WindowNear
public import Parabolic.WindowPlane
public import Parabolic.WindowPair
public import Parabolic.PairTail
public import Parabolic.PlaneRigidity

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

open scoped ContDiff
variable {k : ℕ} {ψ v : Point k → ℝ} {s C : ℝ}

/-- A mean-zero test has an integrable decay envelope independent of
both window endpoints, as long as the inner one is at most one. -/
theorem windowOp_decay (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hz : (∫ p, ψ p) = 0) :
    ∃ D : ℝ, 0 < D ∧ ∀ a b : ℝ, 0 < a → 0 < b → a ≤ 1 →
      ∀ p, |windowOp a b ψ p| ≤ D * (1+gauge p)^(-(k:ℝ)-4) := by
  obtain ⟨r,hr,hsub⟩ := PairTail.exists_ball (show IsCompact (tsupport ψ) from hc).isBounded 0
  let h := r+1
  have hh : 1 ≤ h := le_add_of_nonneg_left hr.le
  have hs : Function.support ψ ⊆ ball par 0 h := fun p hp =>
    (show gauge (par 0 p) < r from hsub (subset_tsupport _ hp)).trans (lt_add_one r)
  obtain ⟨A,hA,hfar⟩ := window_heat_far hψ.continuous hc hz hh hs
  obtain ⟨B,hB,hnear⟩ := window_near hψ hc
  have hp : 0 < 1+4*h := by linarith
  let t := (1+4*h)^(-(k:ℝ)-4)
  have ht : 0 < t := Real.rpow_pos_of_pos hp _
  refine ⟨max A (B/t),lt_max_of_lt_left hA,?_⟩
  intro a b ha hb ha1 p
  have hp' : 0 < 1 + gauge p := add_pos_of_pos_of_nonneg one_pos (gauge_nonneg _)
  rcases le_total (4*h) (gauge p) with hge|hle
  · exact (hfar a b ha hb ha1 p hge).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hp'.le _))
  rw [windowOp_eq_second_difference ha hb hψ.continuous]
  refine ((hnear p).2.2.1 a b).2.trans ?_
  have hlo : t ≤ (1+gauge p)^(-(k:ℝ)-4) :=
    Real.rpow_le_rpow_of_nonpos hp' (by linarith) (by linarith [(Nat.cast_nonneg (α := ℝ) k)])
  exact ((div_mul_cancel₀ B ht.ne').symm.le.trans
    (mul_le_mul (le_max_right _ _) hlo ht.le (by positivity)))

theorem tendsto_windowOp (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (p : Point k) :
    Tendsto (fun n : ℕ => windowOp (1/((n:ℝ)+1)) ((n:ℝ)+1) ψ p) atTop
      (𝓝 (∫ w, realHeatDifference ψ p w)) := by
  obtain ⟨_,_,h⟩ := window_near hψ hc
  refine ((h p).2.2.2).congr' (Eventually.of_forall fun n => ?_)
  exact (windowOp_eq_second_difference (by positivity) (by positivity) hψ.continuous p).symm

/-- The weighted integrability needed for the pairing follows from the
growth of the plane L² norm. -/
theorem height_plane_integrable (hs : s = (k:ℝ)+2) (hC : 0 < C)
    (hm : Measurable v)
    (hg : ∀ R : ℝ, 1 ≤ R → MemLp v 2 (volume.restrict (ball par 0 R)) ∧
      eLpNorm v 2 (volume.restrict (ball par 0 R)) ≤ ENNReal.ofReal (C*R^(s/2+1+3/4))) :
    Integrable (fun p => |v p| * (1+gauge p)^(-(k:ℝ)-4)) volume := by
  rw [show -(k:ℝ)-4 = -s-2 by rw [hs]; ring]
  apply weighted_height_integrable hs (sq_pos_of_pos hC) (by norm_num : (0:ℝ)<3/4)
    (by norm_num) hm
  intro R hR
  obtain ⟨hf,hf'⟩ := hg R hR
  have hr := (zero_le_one.trans hR)
  have h := pow_le_pow_left₀ zero_le hf' 2
  rw [eLpNorm_two_sq_eq_ofReal_integral hf,
    ofReal_integral_eq_lintegral_ofReal hf.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _),
    ← ENNReal.ofReal_pow (by positivity),mul_pow,← Real.rpow_mul_natCast hr,
    show (s/2+1+3/4) * ((2:ℕ):ℝ) = s+2+2*(3/4) by push_cast; ring] at h
  exact h

/-- Remove the two radial cutoffs inside the limiting pairing. This avoids
an appeal to convergence of double integrals with a singular diagonal. -/
theorem tendsto_plane_windowPair (hs : s = (k:ℝ)+2) (hC : 0 < C)
    (hm : Measurable v)
    (hg : ∀ R : ℝ, 1 ≤ R → MemLp v 2 (volume.restrict (ball par 0 R)) ∧
      eLpNorm v 2 (volume.restrict (ball par 0 R)) ≤ ENNReal.ofReal (C*R^(s/2+1+3/4)))
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (hz : (∫ p, ψ p) = 0) :
    Tendsto (fun n : ℕ => windowPair volume s ψ v (1/((n:ℝ)+1)) ((n:ℝ)+1)) atTop
      (𝓝 (∫ p, v p * ∫ w, realHeatDifference ψ p w)) := by
  obtain ⟨D,hD,hd⟩ := windowOp_decay hψ hc hz
  have hi := (height_plane_integrable hs hC hm hg).const_mul D
  rw [hs]
  change Tendsto (fun n : ℕ => ∫ p, windowOp (1/((n:ℝ)+1)) ((n:ℝ)+1) ψ p * v p) _ _
  refine tendsto_integral_of_dominated_convergence _ ?_ hi ?_ ?_
  · intro n
    exact ((windowOp_measurable (by positivity) _ hψ.continuous).mul hm).aestronglyMeasurable
  · intro n
    filter_upwards with p
    rw [Real.norm_eq_abs,abs_mul]
    have hle : 1/((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α:=ℝ) n])
    refine (mul_le_mul_of_nonneg_right (hd _ _ (by positivity) (by positivity) hle p)
      (abs_nonneg _)).trans_eq ?_
    ring
  · filter_upwards with p
    rw [mul_comm (v p)]
    exact (tendsto_windowOp hψ hc p).mul_const _

end Parabolic
