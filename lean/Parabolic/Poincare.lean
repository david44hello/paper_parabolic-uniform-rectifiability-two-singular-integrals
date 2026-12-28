-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.BridgeEnergy
public import Parabolic.BridgeBall
public import Parabolic.PairVariance

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d : ℕ} {s C b : ℝ}

/-- The double integral is nonnegative, with value infinity allowed.
The factor of one half is the normalization in Section 5. -/
def heatEnergy (μ : Measure (Point d)) (s : ℝ) (U : Set (Point d)) (f : Point d → ℝ) : ℝ≥0∞ :=
  (∫⁻ p in U, ∫⁻ q in U, ENNReal.ofReal ((f p - f q)^2 * heat s (par p q)) ∂μ ∂μ) / 2

theorem heatEnergy_congr {μ : Measure (Point d)} {U : Set (Point d)} {f g : Point d → ℝ}
    (h : f =ᵐ[μ.restrict U] g) : heatEnergy μ s U f = heatEnergy μ s U g := by
  unfold heatEnergy
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [h] with p hp
  refine lintegral_congr_ae ?_
  filter_upwards [h] with q hq
  rw [hp,hq]

/-- The parabolic energy Poincaré estimate (Section 5). Uniform time
spread in the ball supplies a common intermediate region for every
pair with small time separation. -/
theorem heat_poincare (hs : 0 < s) (hC : 0 < C) (hb : 0 < b) :
    ∃ D : ℝ, 0 < D ∧ ∀ μ : Measure (Point d), ADR par s C μ → Spread μ b →
      ∀ z ∈ μ.support, ∀ r : ℝ, 0 < r → Below par μ r → ∀ f : Point d → ℝ,
        MemLp f 2 (μ.restrict (ball par z r)) →
        (∫⁻ p in ball par z r, ENNReal.ofReal ((f p - (⨍ q in ball par z r, f q ∂μ))^2) ∂μ) ≤
          ENNReal.ofReal (D*r) * heatEnergy μ s (ball par z r) f := by
  obtain ⟨A,hA,hbridge⟩ := heat_bridge_ball (d := d) hs hC hb
  let L := A⁻¹+4*C*A⁻¹^2
  have hL : 0 < L := by unfold L; positivity
  refine ⟨2*C*L,by positivity,?_⟩
  intro μ hμ hsp z hz r hr hd f hf
  let B := ball par z r
  have hB : MeasurableSet B := measurableSet_annulus measurableSet_Iio _
  obtain ⟨hlo,hhi⟩ := hμ.bounds z hz r hr hd
  have hpos : 0 < μ B := (ENNReal.ofReal_pos.mpr (by positivity)).trans_le hlo
  have hfin : μ B < ∞ := hhi.trans_lt ENNReal.ofReal_lt_top
  have hv := variance_pair hB hpos hfin f hf
  let g := hf.aestronglyMeasurable.mk f
  have heg : f =ᵐ[μ.restrict B] g := hf.aestronglyMeasurable.ae_eq_mk
  have hdif : (∫⁻ p in B, ∫⁻ q in B, ENNReal.ofReal ((f p - f q)^2) ∂μ ∂μ) =
      (∫⁻ p in B, ∫⁻ q in B, ENNReal.ofReal ((g p - g q)^2) ∂μ ∂μ) := by
    refine lintegral_congr_ae ?_
    filter_upwards [heg] with p hp
    refine lintegral_congr_ae ?_
    filter_upwards [heg] with q hq
    rw [hp,hq]
  rw [hdif] at hv
  have he := pair_energy_bound hA hr hB hhi hC (hbridge μ hμ hsp z hz r hr hd)
    g hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  rw [heatEnergy_congr heg]
  apply (ENNReal.mul_le_mul_iff_right hpos.ne' hfin.ne).mp
  refine (hv.trans he).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hlo zero_le))
  unfold heatEnergy
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    show r ^ s / C * (2*C*L*r) = (L*r^(s+1))*2 by rw [Real.rpow_add_one hr.ne']; field_simp,
    ENNReal.ofReal_mul (by positivity : 0 ≤ L * r ^ (s + 1)), ENNReal.ofReal_ofNat,
    mul_assoc _ (2:ℝ≥0∞), ENNReal.mul_div_cancel (by norm_num : (2:ℝ≥0∞) ≠ 0) (by norm_num)]
end Parabolic
