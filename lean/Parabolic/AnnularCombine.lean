-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.CaoComponents
public import Parabolic.Necessity
public import Parabolic.VectorMax

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ : Measure (Point d)} {M N : ℝ} {K J : Point d → ℝ}

/-- Scalar multiplication of the kernel preserves the sharp annulus and
multiplies the operator bound by the absolute value of the coefficient. -/
theorem Annular.const_mul (hK : Annular par μ K M) (c : ℝ) :
    Annular par μ (fun z => c * K z) (|c| * M) := by
  intro a b ha hab f hf
  obtain ⟨hc, hm, hn⟩ := hK a b ha hab f hf
  have hcomm (u v : ℝ) : u • (c * v) = c * (u • v) := by
    simp only [smul_eq_mul, mul_left_comm u c]
  have he : integralOn par μ (fun z => c * K z) f (Ioo a b) =
      c • integralOn par μ K f (Ioo a b) := by
    funext p
    simp only [integralOn, Pi.smul_apply, hcomm]
    exact integral_const_mul _ _
  rw [he]
  refine ⟨?_, hm.const_smul c, ?_⟩
  · filter_upwards [hc] with p hp
    simp only [hcomm]
    exact Integrable.const_mul hp c
  · rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]
    exact mul_le_mul_of_nonneg_left hn zero_le

/-- Linear combination of real kernels with no regularity or growth
assumptions on the measure. -/
theorem Annular.add_scaled (hK : Annular par μ K M) (hJ : Annular par μ J N)
    (hM : 0 ≤ M) (hN : 0 ≤ N) (c : ℝ) :
    Annular par μ (fun z => K z + c * J z) (M + |c| * N) := by
  have h := annular_sub hM (mul_nonneg (abs_nonneg _) hN) hK (hJ.const_mul (-c))
  have he : K - (fun z => -c * J z) = (fun z => K z + c * J z) := by
    funext z
    rw [Pi.sub_apply, neg_mul, sub_neg_eq_add]
  rwa [he, abs_neg] at h

theorem Annular.average (hK : Annular par μ K M) (hJ : Annular par μ J N)
    (hM : 0 ≤ M) (hN : 0 ≤ N) :
    Annular par μ (fun z => (K z + J z) / 2) ((M + N) / 2) := by
  have h := (hK.add_scaled hJ hM hN 1).const_mul (1/2)
  simpa only [abs_of_pos (show (0:ℝ) < 1/2 by norm_num), abs_one, one_mul,
    one_div_mul_eq_div] using h

/-- Add the Cao coordinates back to the two remainders. The first sum
recovers even heat and averaging the two sums recovers forward heat. -/
theorem annular_of_remainders {d : ℕ} {s M N : ℝ} {μ : Measure (Point d)} {a b : ℝ}
    (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hc : ∀ i : Fin d, Annular par μ (fun z => caoA s z i) M ∧
      Annular par μ (fun z => caoB s z i) M)
    (hr : ∀ i : Fin d, Annular par μ (fun z => evenHeat s z i - a * caoA s z i) N ∧
      Annular par μ (fun z => (2 * forwardHeat s z i - evenHeat s z i) - b * caoB s z i) N) :
    Annular par μ (forwardHeat s) ((d:ℝ) * ((N + |a| * M + (N + |b| * M))/2)) ∧
    Annular par μ (evenHeat s) ((d:ℝ) * (N + |a| * M)) := by
  have heven (i : Fin d) : Annular par μ (fun z => evenHeat s z i) (N + |a| * M) := by
    simpa only [sub_add_cancel] using (hr i).1.add_scaled (hc i).1 hN hM a
  have hodd (i : Fin d) : Annular par μ (fun z => 2 * forwardHeat s z i - evenHeat s z i)
      (N + |b| * M) := by
    simpa only [sub_add_cancel] using (hr i).2.add_scaled (hc i).2 hN hM b
  refine ⟨Annular.of_coord ?_, Annular.of_coord heven⟩
  intro i
  have havg := (heven i).average (hodd i) (by positivity) (by positivity)
  have he (z : Point d) :
      (evenHeat s z i + (2 * forwardHeat s z i - evenHeat s z i)) / 2 =
        forwardHeat s z i := by ring
  simpa only [he] using havg

end Parabolic
