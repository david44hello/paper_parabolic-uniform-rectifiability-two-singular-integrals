-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.CutPrimitive

@[expose] public section
open scoped ContDiff
noncomputable section
namespace Parabolic
namespace CutMoment

variable {d : ℕ} {s : ℝ} {K F T N : Point d → ℝ}

/-- Subtract the time moment primitive so that differentiating tF - T
leaves exactly F. -/
def secondPrimitive (F T : Point d → ℝ) (z : Point d) : ℝ := z.2 * F z - T z

theorem smooth_secondPrimitive (hF : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ F z)
    (hT : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ T z) :
    ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ (secondPrimitive F T) z :=
  fun z hz => (contDiffAt_snd.mul (hF z hz)).sub (hT z hz)

theorem secondPrimitive_even (hFo : ∀ z, F (-z) = -F z) (hTe : ∀ z, T (-z) = T z)
    (z : Point d) : secondPrimitive F T (-z) = secondPrimitive F T z := by
  rw [secondPrimitive, secondPrimitive, Prod.snd_neg, hFo, hTe, neg_mul_neg]

theorem secondPrimitive_scale
    (hFs : ∀ a : ℝ, 0 < a → ∀ z, F (scale a z) = a^(2-s) * F z)
    (hTs : ∀ a : ℝ, 0 < a → ∀ z, T (scale a z) = a^(4-s) * T z)
    (a : ℝ) (ha : 0 < a) (z : Point d) :
    secondPrimitive F T (scale a z) = a^(4-s) * secondPrimitive F T z := by
  have he : a^2 * a^(2-s) = a^(4-s) := by
    rw [← Real.rpow_two, ← Real.rpow_add ha, show 2 + (2-s) = 4-s by ring]
  rw [secondPrimitive, secondPrimitive, hFs a ha, hTs a ha,
    show (scale a z).2 = a^2 * z.2 from rfl, ← he]
  ring

theorem secondPrimitive_hasDerivAt
    (hdF : ∀ x t, (x,t) ≠ (0 : Point d) → HasDerivAt (fun u => F (x,u)) (K (x,t)) t)
    (hdT : ∀ x t, (x,t) ≠ (0 : Point d) → HasDerivAt (fun u => T (x,u)) (t * K (x,t)) t)
    (x : Space d) (t : ℝ) (hz : (x,t) ≠ (0 : Point d)) :
    HasDerivAt (fun u => secondPrimitive F T (x,u)) (F (x,t)) t := by
  have h := ((hasDerivAt_id' t).mul (hdF x t hz)).sub (hdT x t hz)
  rw [one_mul, add_sub_cancel_right] at h
  exact h

/-- The even second primitive required before introducing a radial cutoff. -/
theorem exists_second_primitive
    (hF : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ F z)
    (hT : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ T z)
    (hFs : ∀ a : ℝ, 0 < a → ∀ z, F (scale a z) = a^(2-s) * F z)
    (hTs : ∀ a : ℝ, 0 < a → ∀ z, T (scale a z) = a^(4-s) * T z)
    (hFo : ∀ z, F (-z) = -F z) (hTe : ∀ z, T (-z) = T z)
    (hdF : ∀ x t, (x,t) ≠ (0 : Point d) → HasDerivAt (fun u => F (x,u)) (K (x,t)) t)
    (hdT : ∀ x t, (x,t) ≠ (0 : Point d) → HasDerivAt (fun u => T (x,u)) (t * K (x,t)) t) :
    ∃ N : Point d → ℝ, (∀ z, z ≠ 0 → ContDiffAt ℝ ∞ N z) ∧
      (∀ a : ℝ, 0 < a → ∀ z, N (scale a z) = a^(4-s) * N z) ∧
      (∀ z, N (-z) = N z) ∧
      ∀ x t, (x,t) ≠ (0 : Point d) → HasDerivAt (fun u => N (x,u)) (F (x,t)) t :=
  ⟨secondPrimitive F T, smooth_secondPrimitive hF hT, secondPrimitive_scale hFs hTs,
    secondPrimitive_even hFo hTe, secondPrimitive_hasDerivAt hdF hdT⟩

open CutPrimitive

/-- Cut the second primitive before differentiating twice. The first
derivative provides the annular primitive for the second difference. -/
theorem of_second_primitive
    (hK : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ K z)
    (hF : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ F z)
    (hN : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ N z)
    (hKs : ∀ a : ℝ, 0 < a → ∀ z, K (scale a z) = a^(-s) * K z)
    (hFs : ∀ a : ℝ, 0 < a → ∀ z, F (scale a z) = a^(2-s) * F z)
    (hNs : ∀ a : ℝ, 0 < a → ∀ z, N (scale a z) = a^(4-s) * N z)
    (hNe : ∀ z, N (-z) = N z)
    (hdF : ∀ x t, (x,t) ≠ (0 : Point d) → HasDerivAt (fun u => F (x,u)) (K (x,t)) t)
    (hdN : ∀ x t, (x,t) ≠ (0 : Point d) → HasDerivAt (fun u => N (x,u)) (F (x,t)) t) :
    ∃ J G : Point d → ℝ, ContDiff ℝ ∞ J ∧
      (∀ z, gauge z ≤ 1 → J z = 0) ∧ (∀ z, 2 ≤ gauge z → J z = K z) ∧
      (∀ z, J (-z) = J z) ∧ FiberProfile G ∧
      (∀ x t, HasDerivAt (fun u => G (x,u)) ((dilated s (1/2) J - J) (x,t)) t) ∧
      FiberProfile (dilated s (1/2) J - J) := by
  let H := timeDeriv (lower N)
  let J := timeDeriv H
  let G := dilated (s-2) (1/2) H - H
  have hhalf : (0:ℝ) < 1/2 := by norm_num
  have hH : ContDiff ℝ ∞ H := smooth_timeDeriv (smooth_lower hN)
  have hJ : ContDiff ℝ ∞ J := smooth_timeDeriv hH
  have hJin : ∀ z, gauge z ≤ 1 → J z = 0 :=
    timeDeriv_zero_inside hH zero_lt_one (fun z hz => lower_deriv_zero hN z hz.le)
  have hJout : ∀ z, 2 ≤ gauge z → J z = K z :=
    timeDeriv_eq_outside hH zero_lt_two (fun z hz => lower_deriv_eq hF hN hdN z hz.le)
      (fun z hz => (hK z hz).continuousAt) hdF
  have hHodd (z : Point d) : H (-z) = (-1 : ℝ) * H z := by
    rw [neg_one_mul]
    exact lower_deriv_odd hN hNe z
  have hJeven (z : Point d) : J (-z) = J z := by
    simpa only [neg_neg, one_mul] using timeDeriv_parity hH hHodd z
  have hG : FiberProfile G := by
    refine piece_deriv_profile (s := s-2) hF hN ?_ ?_ hdN
    · rw [show -(s-2) = 2-s by ring]
      exact hFs
    · rw [show 2-(s-2) = 4-s by ring]
      exact hNs
  have hdG (x : Space d) (t : ℝ) :
      HasDerivAt (fun u => G (x,u)) ((dilated s (1/2) J - J) (x,t)) t :=
    (dilated_hasDerivAt s hhalf (hasDerivAt_timeDeriv hH) x t).sub
      (hasDerivAt_timeDeriv hH x t)
  refine ⟨J, G, hJ, hJin, hJout, hJeven, hG, hdG, ?_⟩
  exact profile_of_hasDerivAt ((smooth_dilated hJ s (1/2)).sub hJ)
    (dilated_sub_outside hKs hJout hhalf (by norm_num)) hG.outside hdG

end CutMoment

/-- The symmetric inversion case. The first time moment of K supplies
the second primitive, giving both fiber cancellations without time parity. -/
theorem exists_cut_moment {d : ℕ} {s : ℝ} {K F T : Point d → ℝ}
    (hK : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ K z)
    (hF : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ F z)
    (hT : ∀ z, z ≠ 0 → ContDiffAt ℝ ∞ T z)
    (hKs : ∀ a : ℝ, 0 < a → ∀ z, K (scale a z) = a^(-s) * K z)
    (hFs : ∀ a : ℝ, 0 < a → ∀ z, F (scale a z) = a^(2-s) * F z)
    (hTs : ∀ a : ℝ, 0 < a → ∀ z, T (scale a z) = a^(4-s) * T z)
    (hFo : ∀ z, F (-z) = -F z) (hTe : ∀ z, T (-z) = T z)
    (hdF : ∀ x t, (x,t) ≠ (0 : Point d) → HasDerivAt (fun u => F (x,u)) (K (x,t)) t)
    (hdT : ∀ x t, (x,t) ≠ (0 : Point d) → HasDerivAt (fun u => T (x,u)) (t * K (x,t)) t) :
    ∃ J G : Point d → ℝ, ContDiff ℝ ∞ J ∧
      (∀ z, gauge z ≤ 1 → J z = 0) ∧ (∀ z, 2 ≤ gauge z → J z = K z) ∧
      (∀ z, J (-z) = J z) ∧ FiberProfile G ∧
      (∀ x t, HasDerivAt (fun u => G (x,u)) ((dilated s (1/2) J - J) (x,t)) t) ∧
      FiberProfile (dilated s (1/2) J - J) := by
  obtain ⟨N, hN, hNs, hNe, hdN⟩ :=
    CutMoment.exists_second_primitive hF hT hFs hTs hFo hTe hdF hdT
  exact CutMoment.of_second_primitive hK hF hN hKs hFs hNs hNe hdF hdN

end Parabolic
