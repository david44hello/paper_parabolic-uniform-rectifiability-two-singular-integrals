-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddGrid
public import Parabolic.OddSymmetric
public import Parabolic.OddPacket
public import Parabolic.OddProjections
public import Parabolic.OddRecenter
public import Parabolic.OddPlane
public import Parabolic.HOddGrid
public import Parabolic.HOddConvolution
public import Parabolic.HOddDimension

@[expose] public section
open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace Parabolic.Odd.Heis

variable {n k N : ℕ} {s A B C P R : ℝ} {μ : Measure (Point (n+n))}
  {p : Point (n+n)} {a b : ℤ} {χ : Point (n+n) → ℝ} {H : ℤ → Point (n+n) → ℝ}

theorem grid_decomposition
    (G : LocalGrid μ k s A B N p R (Finset.Ico a b))
    (hab : a < b) (hR : 0 < R) (hμ : ADR (groupDiff n) s C μ)
    (hχ : Continuous χ)
    (hχ₀ : ∀ x, R / 8 ≤ gauge ((groupDiff n) p x) → χ x = 0)
    (hχ₁ : ∀ x, gauge ((groupDiff n) p x) ≤ R / 16 → χ x = 1)
    (hH : ∀ i ∈ Finset.Ico a b, Response k s P (H i)) :
    let f := fun j x => χ x * conv μ (dilated s (dyadicRadius j) (H j)) x
    let ζ := fun i U => normalizedZeta (groupDiff n) μ U (dyadicRadius i)
    ∀ᵐ x ∂μ.restrict (ball (groupDiff n) p (R / 16)),
      (∑ j ∈ Finset.Ico a b, conv μ (dilated s (dyadicRadius j) (H j)) x) =
      (∑ j ∈ Finset.Ico a b, ∑ U ∈ G.J j,
        recentered (fun y => G.θ j U y * f j y)
          (∫ y, G.θ j U y * f j y ∂μ) (ζ j U) x) +
      (∑ U ∈ G.J a, coarse μ G.θ f a b U * ζ a U x) +
      ∑ h ∈ Finset.Ico (a + 1) b, ∑ U ∈ G.J h, ∑ V ∈ G.J (h - 1),
        coeff μ G.θ f b h U V * (ζ h U x - ζ (h - 1) V x) := by
  intro f ζ
  have : μ.Regular := hμ.regular
  have hsub : Function.support χ ⊆ closedBall (groupDiff n) p R := by
    intro x hx
    change gauge ((groupDiff n) p x) ≤ R
    refine le_of_not_gt fun h => hx (hχ₀ x ?_)
    linarith
  have hK : HasCompactSupport χ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall_group p R) hsub
  have hpart (h : ℤ) (hh : h ∈ Finset.Ico a b) :
      ∀ᵐ x ∂μ, ∀ j ∈ Finset.Ico a b,
        (∑ U ∈ G.J h, G.θ h U x) * f j x = f j x := by
    filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
    intro j _
    by_cases hz : χ x = 0
    · simp only [f, hz, zero_mul, mul_zero]
    rw [(G.partition h hh).sum_one x ⟨hx, hsub hz⟩, one_mul]
  have hint (h : ℤ) (hh : h ∈ Finset.Ico a b)
      (j : ℤ) (hj : j ∈ Finset.Ico h b)
      {w : Point (n+n) → ℝ} (hw : Continuous w) :
      Integrable (fun x => w x * f j x) μ := by
    obtain ⟨hah, _⟩ := Finset.mem_Ico.mp hh
    obtain ⟨hhj, hjb⟩ := Finset.mem_Ico.mp hj
    have hj₀ : j ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨hah.trans hhj, hjb⟩
    have hr := hH j hj₀
    have hc : Continuous (conv μ (dilated s (dyadicRadius j) (H j))) :=
      continuous_conv (continuous_dilated s _ hr.block.smooth.continuous)
        (compact_dilated s (dyadic_pos j) (compact_of_gauge_support hr.vanish))
    have hf : Continuous (f j) := hχ.mul hc
    have hk : HasCompactSupport (f j) := hK.mul_right
    exact (hw.mul hf).integrable_of_hasCompactSupport (hk.mul_left (f := w))
  have hi (h : ℤ) (hh : h ∈ Finset.Ico a b) (U) (hU : U ∈ G.J h)
      (j : ℤ) (hj : j ∈ Finset.Ico h b) :
      Integrable (fun x => G.θ h U x * f j x) μ :=
    hint h hh j hj (G.test h hh U hU).continuous
  have hi₂ (h : ℤ) (hh : h ∈ Finset.Ico (a + 1) b)
      (U) (hU : U ∈ G.J h) (V) (hV : V ∈ G.J (h - 1))
      (j : ℤ) (hj : j ∈ Finset.Ico h b) :
      Integrable (fun x => G.θ h U x * G.θ (h - 1) V x * f j x) μ := by
    obtain ⟨hah, hhb⟩ := Finset.mem_Ico.mp hh
    have hf : h ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨by omega, hhb⟩
    have hc : h - 1 ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    exact hint h hf j hj ((G.test h hf U hU).continuous.mul
      (G.test (h - 1) hc V hV).continuous)
  have hdec := anti_decomposition (μ := μ) (J := G.J) (θ := G.θ) (f := f)
    ζ hab hpart hi hi₂
  filter_upwards [ae_restrict_of_ae hdec,
    ae_restrict_mem (Retained.ball_meas (group_homogeneous n) p (R / 16))] with x hx hball
  refine Eq.trans ?_ hx
  refine Finset.sum_congr rfl fun j _ => ?_
  have hone := hχ₁ x (show gauge ((groupDiff n) p x) < R / 16 from hball).le
  simp only [f, hone, one_mul]

end Parabolic.Odd.Heis
