-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.BulkDifference
public import Parabolic.LocalProductCosts

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d : ℕ} {s C A B h H ε η δ : ℝ} {μ : Measure (Point d)}
  {v : Point d → ℝ}

/-- The normalized testing inequality expressed with symmetric pairings
on increasing balls. It is used only for mean-zero Lipschitz tests. -/
def PairControl (μ : Measure (Point d)) (s : ℝ) (v : Point d → ℝ) (H η : ℝ) : Prop :=
  ∀ g : Point d → ℝ, Continuous g → Function.support g ⊆ ball par 0 H →
    (∫ p, g p ∂μ) = 0 →
    ∀ L : ℝ, 0 < L → (∀ p q, |g p - g q| ≤ L*gauge (par p q)) →
    ∀ Q : ℝ, 0 < Q → eLpNorm g 2 μ ≤ ENNReal.ofReal Q →
    heatEnergy μ s univ g ≤ ENNReal.ofReal (Q^2) →
    ∃ t : ℝ, Tendsto (bulkPair μ s g v) atTop (𝓝 t) ∧ |t| ≤ η * Q

/-- The cost of removing the outer cutoff depends on the L² cost of the
test, separately from its energy. This distinction allows absorption when
the energy of a cutoff test itself involves the unknown local energy. -/
theorem outer_estimate (d : ℕ) (hs : 0 < s) (hC : 0 < C)
    (hA : 0 < A) (hB : 0 < B) (hh : 1 ≤ h) :
    ∃ K : ℝ, 0 < K ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      ∀ δ : ℝ, 0 < δ → h ≤ (δ⁻¹)^2 → ∀ v : Point d → ℝ, HeightBounds μ s δ A B v →
      ∀ H η : ℝ, h ≤ H → PairControl μ s v H η →
      ∀ g : Point d → ℝ, Continuous g → Function.support g ⊆ ball par 0 h →
      (∫ p, g p ∂μ) = 0 → ∀ L : ℝ, 0 < L → (∀ p q, |g p-g q| ≤ L*gauge (par p q)) →
      ∀ D Q : ℝ, 0 < D → D ≤ Q → eLpNorm g 2 μ ≤ ENNReal.ofReal D →
      heatEnergy μ s univ g ≤ ENNReal.ofReal (Q^2) →
      ∀ b : ℝ, 8*h ≤ b →
        |outerPair μ s g v b| ≤ η*Q +
          K * (D / b + h * (B * ((b/4)^(-(3:ℝ)/4) + δ)) * D) := by
  obtain ⟨G,hG,hu⟩ := par_upper_growth_all_centers d hs hC
  obtain ⟨Y,hY,hbd⟩ := bulk_difference d hs hG
  obtain ⟨P,hP,hcost⟩ := local_product_costs d hs hC hA hh
  refine ⟨Y*P,mul_pos hY hP,?_⟩
  intro μ hμ δ hδ hd v hv H η hhH hctrl g hg hsub hzero L hL hl D Q hD hQ hn he b hb
  have hh' := zero_lt_one.trans_le hh
  have hb' : 0 < b := by linarith
  have hsupp : Function.support g ⊆ ball par 0 H := fun p hp =>
    (show gauge (par 0 p) < h from hsub hp).trans_le hhH
  obtain ⟨t,ht,ht'⟩ := hctrl g hg hsupp hzero L hL hl Q (hD.trans_le hQ)
    (hn.trans (ENNReal.ofReal_le_ofReal hQ)) he
  obtain ⟨h₁,h₂⟩ := hcost μ hμ δ hδ B v hv hd D hD g hg hn
  let E := B * ((b/4)^(-(3:ℝ)/4) + δ)
  have he' : 0 ≤ E := by unfold E; positivity
  have hdiff : |t - outerPair μ s g v b| ≤
      Y * ((∫ p in ball par 0 h, |g p| * |v p| ∂μ) / b +
        h * E * (∫ p in ball par 0 h, |g p| ∂μ)) := by
    apply le_of_tendsto (ht.sub_const _).abs
    filter_upwards [eventually_ge_atTop (2*b)] with R hR
    exact hbd μ hμ.regular (hu μ hμ) v g hv.cont hg δ⁻¹ L (inv_pos.mpr hδ) hL hv.lip hl
      h b R hh' hb hR hsub hzero E he' (hv.tail _ (by linarith))
  have htri : |outerPair μ s g v b| ≤ |t| + |t-outerPair μ s g v b| := by
    simpa only [sub_sub_cancel] using abs_sub t (t-outerPair μ s g v b)
  refine htri.trans (add_le_add ht' (hdiff.trans ?_))
  refine (mul_le_mul_of_nonneg_left (add_le_add (div_le_div_of_nonneg_right h₁ hb'.le)
    (mul_le_mul_of_nonneg_left h₂ (mul_nonneg hh'.le he'))) hY.le).trans_eq ?_
  unfold E
  ring

end Parabolic
