-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddGrid
public import Parabolic.OddPacket
public import Parabolic.OddBumpError
public import Parabolic.OddSymmetric
public import Parabolic.HOddGrid
public import Parabolic.HOddBumpError
public import Parabolic.HOddSymmetric
public import Parabolic.HOddDimension

@[expose] public section
open MeasureTheory Set Filter
noncomputable section
namespace Parabolic.Odd.Heis

variable {n N : ℕ} {s A B C P : ℝ}

private theorem enlarge_partition {J : Finset (Point (n+n))} {E : Set (Point (n+n))}
    {r : ℝ} {θ τ : Point (n+n) → Point (n+n) → ℝ}
    (h : TimePartition (groupDiff n) J E r B N θ τ) (hr : 0 < r) (hB : 0 < B) (hle : B ≤ P) :
    TimePartition (groupDiff n) J E r P N θ τ := by
  refine { h with size := ?_, lip := ?_, lip_time := ?_ }
  · intro U hu x
    exact (h.size U hu x).trans (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))
  · intro U hu x y
    refine (h.lip U hu x y).trans ?_
    have hg := gauge_nonneg ((groupDiff n) x y)
    gcongr
  · intro U hu x y
    refine (h.lip_time U hu x y).trans ?_
    have hg := gauge_nonneg ((groupDiff n) x y)
    have hP := hB.trans_le hle
    gcongr

/-- The partition identities recover the derivative convolution on the
support, so the centered bump estimate applies to any finite set of levels. -/
theorem symmetric_l1_finset (n k N : ℕ) (hs : s = (k : ℝ) + 2)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hP : 0 < P) :
    ∃ D : ℝ, 0 < D ∧ ∀ μ : Measure (Point (n+n)), ADR (groupDiff n) s C μ →
      ∀ p ∈ μ.support, ∀ R : ℝ, 0 < R → ∀ I : Finset ℤ,
      LocalGrid μ k s A B N p R I → ∀ F H : ℤ → Point (n+n) → ℝ,
      (∀ i ∈ I, Response k s P (F i) ∧ SmoothBlock P (H i) ∧
        (∀ z, 4 ≤ gauge z → H i z = 0) ∧
        ∀ x t, HasDerivAt (fun v => F i (x, v)) (H i (x, t)) t) →
      let f := fun x => ∑ i ∈ I, conv μ (dilated s (dyadicRadius i) (H i)) x
      IntegrableOn f (ball (groupDiff n) p (R / 16)) μ ∧
        (∫ x in ball (groupDiff n) p (R / 16), |f x| ∂μ) ≤ D * R ^ s := by
  have hs' : 0 < s := by rw [hs]; positivity
  have hBP : 0 < max B P := lt_max_of_lt_right hP
  obtain ⟨T, hT, hlocal⟩ := symmetric_local_estimate n k hs hC hA hBP N
  obtain ⟨D, hD, hsum⟩ := bump_error n hs' hC hT
    (by positivity : 0 < A * ((N : ℝ) + 1)) N
  refine ⟨D, hD, ?_⟩
  intro μ hμ p hp R hR I G F H hFH f
  let X := fun i => conv μ (dilated s (dyadicRadius i) (F i))
  let Y := fun i => conv μ (dilated s (dyadicRadius i) (H i))
  let g := fun i U x => G.θ i U x * Y i x + G.τ i U x * X i x
  have hpieces (i : ℤ) (hi : i ∈ I) (U) (hu : U ∈ G.J i) :
      ∃ b : Point (n+n) → ℝ, CenteredBump (groupDiff n) μ U (dyadicRadius i) (T * G.e i U) b ∧
        μ.real (Function.support b) ≤ T * dyadicRadius i ^ s ∧
        Integrable (fun x => g i U x - b x) μ ∧
        (∫ x, |g i U x - b x| ∂μ) ≤ T * dyadicRadius i ^ s * (G.e i U) ^ 2 := by
    obtain ⟨a, L, c, hfit⟩ := G.fits i hi U hu
    obtain ⟨hF, hH, hz, hd⟩ := hFH i hi
    have hpart := enlarge_partition (G.partition i hi) (dyadic_pos i) hB (le_max_left B P)
    have hresp := hF.mono (le_max_right B P)
    exact hlocal μ hμ _ (dyadic_pos i) (G.below_one hi) _ _ _ _ hpart U hu
      (G.centers i hi U hu).1 _ (G.nonneg i hi U hu) a L c hfit (F i) (H i)
      hresp.block (hH.mono (le_max_right B P)) hresp.vanish hz hd
      (hresp.plane _ (dyadic_pos i) a L)
  obtain ⟨hi, hb⟩ := hsum μ hμ p hp R hR I G.J G.overlap G.e G.energy g hpieces
  have heq : f =ᵐ[μ.restrict (ball (groupDiff n) p (R / 16))]
      fun x => ∑ i ∈ I, ∑ U ∈ G.J i, g i U x := by
    filter_upwards [ae_restrict_mem (measurable_ball p (R / 16)),
      ae_restrict_of_ae (Measure.support_mem_ae (μ := μ))] with x hx hx'
    have hmem : x ∈ μ.support ∩ closedBall (groupDiff n) p R :=
      ⟨hx', (show gauge ((groupDiff n) p x) < R / 16 from hx).le.trans (by linarith : R / 16 ≤ R)⟩
    exact Finset.sum_congr rfl fun i hI =>
      ((G.partition i hI).sum_multiply (X i) (Y i) hmem).symm
  exact ⟨(integrable_congr heq).mpr hi.integrableOn,
    (integral_congr_ae (heq.mono fun x hx => congrArg abs hx)).trans_le hb⟩

/-- Uniform local L¹ estimate for a symmetric packet over an interval of scales. -/
theorem symmetric_l1 (n k N : ℕ) (hs : s = (k : ℝ) + 2)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hP : 0 < P) :
    ∃ D : ℝ, 0 < D ∧ ∀ μ : Measure (Point (n+n)), ADR (groupDiff n) s C μ →
      ∀ p ∈ μ.support, ∀ R : ℝ, 0 < R → ∀ a b : ℤ, a < b →
      LocalGrid μ k s A B N p R (Finset.Ico a b) → ∀ F H : ℤ → Point (n+n) → ℝ,
      (∀ i ∈ Finset.Ico a b, Response k s P (F i) ∧ SmoothBlock P (H i) ∧
        (∀ z, 4 ≤ gauge z → H i z = 0) ∧
        ∀ x t, HasDerivAt (fun v => F i (x, v)) (H i (x, t)) t) →
      let f := fun x => ∑ i ∈ Finset.Ico a b, conv μ (dilated s (dyadicRadius i) (H i)) x
      IntegrableOn f (ball (groupDiff n) p (R / 16)) μ ∧
        (∫ x in ball (groupDiff n) p (R / 16), |f x| ∂μ) ≤ D * R ^ s := by
  obtain ⟨D, hD, h⟩ := symmetric_l1_finset n k N hs hA hB hC hP
  exact ⟨D, hD, fun μ hμ p hp R hR a b _ => h μ hμ p hp R hR (Finset.Ico a b)⟩

end Parabolic.Odd.Heis
