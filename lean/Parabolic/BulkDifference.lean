-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.BulkOuter

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Parabolic

namespace BulkDifference

variable {d : ℕ} {μ : Measure (Point d)} {v g H : Point d → ℝ} {h b R D E c : ℝ}

/-- On the support of a mean-zero test, a constant can be added to the
row before applying the pointwise estimate. -/
theorem centered_bound (hμ : μ.Regular) (hv : Continuous v) (hg : Continuous g)
    (hhR : h ≤ R) (hsupp : Function.support g ⊆ ball par 0 h)
    (hz : (∫ p, g p ∂μ) = 0)
    (hi : IntegrableOn (fun p => g p * H p) (ball par 0 R) μ)
    (hrow : ∀ p ∈ ball par 0 h, |H p + c| ≤ D * (|v p| / b + h * E)) :
    |∫ p in ball par 0 R, g p * H p ∂μ| ≤
      D * ((∫ p in ball par 0 h, |g p| * |v p| ∂μ) / b +
        h * E * (∫ p in ball par 0 h, |g p| ∂μ)) := by
  let U := ball par (0 : Point d) h
  let V := ball par (0 : Point d) R
  have hUV : U ⊆ V := fun p hp => (show gauge (par 0 p) < h from hp).trans_le hhR
  have hzero (p) (hp : p ∉ U) : g p = 0 := by_contra fun hn => hp (hsupp hn)
  have hzU : (∫ p in U, g p ∂μ) = 0 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).trans hz
  have hloc {f : Point d → ℝ} (hf : Continuous f) : IntegrableOn f U μ :=
    (hf.continuousOn.integrableOn_compact (isCompact_closedBall_par 0 h)).mono_set
      (fun p hp => (show gauge (par 0 p) < h from hp).le)
  have he : (∫ p in V, g p * H p ∂μ) = ∫ p in U, g p * (H p + c) ∂μ := by
    have hout (p) (hp : p ∉ U) : g p * H p = 0 := by rw [hzero p hp, zero_mul]
    have hout' (p) (hp : p ∉ V) : g p * H p = 0 := hout p (mt (@hUV p) hp)
    simp only [mul_add]
    rw [integral_add (hi.mono_set hUV) ((hloc hg).mul_const c), integral_mul_const,
      hzU, zero_mul, add_zero, setIntegral_eq_integral_of_forall_compl_eq_zero hout',
      setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  have h₁ : IntegrableOn (fun p => |g p| * |v p| / b) U μ :=
    (hloc (hg.abs.mul hv.abs)).div_const b
  have h₂ : IntegrableOn (fun p => h * E * |g p|) U μ :=
    (hloc hg.abs).const_mul _
  have hm : IntegrableOn (fun p => D * (|g p| * |v p| / b + h * E * |g p|)) U μ :=
    (h₁.add h₂).const_mul _
  rw [he, ← Real.norm_eq_abs]
  calc
    _ ≤ ∫ p in U, D * (|g p| * |v p| / b + h * E * |g p|) ∂μ := by
      apply norm_integral_le_of_norm_le hm
      filter_upwards [ae_restrict_mem (show MeasurableSet U from measurable_ball _ _)] with p hp
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hrow p hp) (abs_nonneg _)).trans_eq (by ring)
    _ = _ := by
      rw [integral_const_mul, integral_add h₁ h₂, integral_div, integral_const_mul]

end BulkDifference

/-- The difference between the bulk and outer pairings is controlled by
the local height moment and the weighted height tail. The constant is
independent of both Lipschitz constants and the integration radius. -/
theorem bulk_difference (d : ℕ) {s G : ℝ} (hs : 0 < s) (hG : 0 < G) :
    ∃ D : ℝ, 0 < D ∧ ∀ μ : Measure (Point d), μ.Regular →
      (∀ x r, 0 < r → μ (ball par x r) ≤ ENNReal.ofReal (G * r^s)) →
      ∀ v g : Point d → ℝ, Continuous v → Continuous g →
      ∀ F L : ℝ, 0 < F → 0 < L →
      (∀ p q, |v p - v q| ≤ F * gauge (par p q)) →
      (∀ p q, |g p - g q| ≤ L * gauge (par p q)) →
      ∀ h b R : ℝ, 0 < h → 8*h ≤ b → 2*b ≤ R →
      Function.support g ⊆ ball par 0 h → (∫ p, g p ∂μ) = 0 →
      ∀ E : ℝ, 0 ≤ E →
      (∫⁻ q in (ball par 0 (b/4))ᶜ, ENNReal.ofReal (|v q| * gauge q ^ (-s-2)) ∂μ) ≤
        ENNReal.ofReal E →
      |bulkPair μ s g v R - outerPair μ s g v b| ≤
        D * ((∫ p in ball par 0 h, |g p| * |v p| ∂μ) / b +
          h * E * (∫ p in ball par 0 h, |g p| ∂μ)) := by
  obtain ⟨D,hD,hrow⟩ := lostHeat_row_estimate d hs hG
  refine ⟨D,hD,?_⟩
  intro μ hμ hgrowth v g hv hg F L hF hL hlv hlg h b R hh hhb hbR hsupp hz E hE htail
  have hb : 0 < b := by linarith only [hh,hhb]
  have hR : 0 < R := by linarith only [hb,hbR]
  have hint := heat_pair_integrable hs hG hμ hgrowth hR hv hg hF hL hlv hlg
  rw [bulkPair_sub_outerPair s hμ hv hg hb (by linarith only [hh,hhb]) hsupp hbR hint]
  exact BulkDifference.centered_bound
    (H := fun p => ∫ q in ball par 0 R, (v p - v q) * lostHeat s b (par p q) ∂μ)
    (c := ∫ q in ball par 0 R, v q * lostHeat s b q ∂μ)
    hμ hv hg (by linarith only [hh,hhb,hbR]) hsupp hz
    (lostHeat_outer_integrableOn s hμ hv hg hb R)
    (fun p hp => hrow μ hμ hgrowth h b hh hhb R hR p hp v hv E hE htail)

end Parabolic
