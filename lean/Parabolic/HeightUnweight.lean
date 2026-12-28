-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Transfer

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d k : ℕ} {ν : Measure (Point d)} {s A c : ℝ} {w v : Point d → ℝ}

/-- Removing the height weight costs at most (2R)^(s/2+1+3/4) on a
ball of radius R ≥ 1. No mass bound on the ball is needed. -/
theorem height_unweight (hs : 0 < s) (hA : 0 < A)
    (hm : Measurable w) (hw : MemLp w 2 ν) (hb : eLpNorm w 2 ν ≤ ENNReal.ofReal A) :
    let v := fun p => w p * (1 + gauge p)^(s/2+1+3/4)
    Measurable v ∧ ∀ R : ℝ, 1 ≤ R →
      MemLp v 2 (ν.restrict (ball par 0 R)) ∧
      eLpNorm v 2 (ν.restrict (ball par 0 R)) ≤
        ENNReal.ofReal (A * 2^(s/2+1+3/4) * R^(s/2+1+3/4)) := by
  let b := s/2+1+3/4
  let v := fun p => w p * (1 + gauge p)^b
  have hpos : 0 ≤ b := by unfold b; positivity
  have hv : Measurable v := hm.mul ((measurable_const.add measurable_gauge).pow_const b)
  refine ⟨hv,?_⟩
  intro R hR
  have hr := zero_lt_one.trans_le hR
  let D := ball par (0 : Point d) R
  have hD : MeasurableSet D :=
    measurableSet_gauge_mem continuous_uncurry_par.measurable measurableSet_Iio 0
  have hpt : ∀ᵐ p ∂ν.restrict D, ‖v p‖ ≤ (2*R)^b * ‖w p‖ := by
    filter_upwards [ae_restrict_mem hD] with p hp
    have hp' : gauge p < R := by
      change gauge (par 0 p) < R at hp
      rwa [par,zero_sub,gauge_neg] at hp
    have hn : 0 ≤ 1 + gauge p := add_nonneg zero_le_one (Real.sqrt_nonneg _)
    rw [show v p = w p * (1 + gauge p)^b from rfl, norm_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg hn _), mul_comm]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hn (by linarith) hpos) (norm_nonneg _)
  have he := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hv.aestronglyMeasurable hpt 2
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr
    (he.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hw.restrict D).eLpNorm_lt_top)),?_⟩
  refine he.trans ((mul_le_mul_of_nonneg_left
    ((eLpNorm_restrict_le w 2 ν D).trans hb) zero_le).trans_eq ?_)
  rw [mul_comm _ (ENNReal.ofReal A), ← ENNReal.ofReal_mul hA.le,
    Real.mul_rpow zero_le_two hr.le]
  exact congrArg ENNReal.ofReal (by unfold b; ring)

/-- Exact local L² scaling for a plane measure with constant density c. -/
theorem eLpNorm_two_plane (L : Space k →ₗᵢ[ℝ] Space d) (hc : 0 < c)
    (hν : ν = ENNReal.ofReal c • (volume : Measure (Point k)).map (linearChart L))
    (v : Point d → ℝ) (R : ℝ) :
    eLpNorm v 2 (ν.restrict (ball par 0 R)) =
      ENNReal.ofReal (Real.sqrt c) *
        eLpNorm (v ∘ linearChart L) 2 (volume.restrict (ball par 0 R)) := by
  have hp := par_linearChart L
  have he : linearChart L ⁻¹' ball par 0 R = ball par 0 R := by
    simpa only [show linearChart L 0 = 0 by simp [linearChart]] using hp.local_ball 0 R
  rw [hν, Measure.restrict_smul, hp.embed.restrict_map, he,
    eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.mpr hc).ne', smul_eq_mul,
    hp.embed.eLpNorm_map_measure]
  rw [one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ← one_div,
    ENNReal.ofReal_rpow_of_nonneg hc.le (by norm_num), ← Real.sqrt_eq_rpow]

/-- A bound at a single radius pulls back with the reciprocal square
root of the density. Finiteness of the bound gives local L² membership. -/
theorem local_l2_linearChart (L : Space k →ₗᵢ[ℝ] Space d) (hc : 0 < c)
    (hν : ν = ENNReal.ofReal c • (volume : Measure (Point k)).map (linearChart L))
    {R M : ℝ} (hb : eLpNorm v 2 (ν.restrict (ball par 0 R)) ≤ ENNReal.ofReal M) :
    MemLp (v ∘ linearChart L) 2 (volume.restrict (ball par 0 R)) ∧
    eLpNorm (v ∘ linearChart L) 2 (volume.restrict (ball par 0 R)) ≤
      ENNReal.ofReal ((Real.sqrt c)⁻¹ * M) := by
  have hpos := Real.sqrt_pos.mpr hc
  rw [eLpNorm_two_plane L hc hν v R] at hb
  have he := mul_le_mul_of_nonneg_left hb (zero_le : 0 ≤ ENNReal.ofReal ((Real.sqrt c)⁻¹))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one, one_mul,
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le)] at he
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr
    (he.trans_lt ENNReal.ofReal_lt_top),he⟩

/-- Transfer the height growth bound for any ambient v to plane coordinates. -/
theorem height_unweight_plane (L : Space k →ₗᵢ[ℝ] Space d) (hc : 0 < c)
    (hν : ν = ENNReal.ofReal c • (volume : Measure (Point k)).map (linearChart L))
    (hb : ∀ R : ℝ, 1 ≤ R → eLpNorm v 2 (ν.restrict (ball par 0 R)) ≤
      ENNReal.ofReal (A * 2^(s/2+1+3/4) * R^(s/2+1+3/4))) :
    ∀ R : ℝ, 1 ≤ R →
      MemLp (v ∘ linearChart L) 2 (volume.restrict (ball par 0 R)) ∧
      eLpNorm (v ∘ linearChart L) 2 (volume.restrict (ball par 0 R)) ≤
        ENNReal.ofReal ((Real.sqrt c)⁻¹ * A * 2^(s/2+1+3/4) * R^(s/2+1+3/4)) := by
  intro R hR
  simpa only [mul_assoc] using local_l2_linearChart L hc hν (hb R hR)

end Parabolic
