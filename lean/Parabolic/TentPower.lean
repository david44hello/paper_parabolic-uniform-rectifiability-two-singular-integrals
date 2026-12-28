-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.TentEnergy

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

namespace TimeTent
open scoped Classical
variable {d k N : ℕ} {μ : Measure (Point d)} {s C M r w B : ℝ}
  {J : Finset (Point (d+d))} {θ τ : Point (d+d) → Point (d+d) → ℝ}

/-- The group comparison controls the dyadic square difference sum of
the normalized weighted time marginal. No comparison of two alpha
coefficients or continuum of admissible scales is needed. -/
theorem energy_packing
    (hc : Inputs.Cao43_44On d k (range (lifted (d := d))))
    (hk : k < d) (hs : s = (k:ℝ)+2) (hC : 0 < C) (hM : 0 < M) :
    ∃ L Q : ℝ, 0 < L ∧ 0 < Q ∧ ∀ μ : Measure (Point d),
      ADR par s C μ → Square par μ s k M → 0 ∈ μ.support → Below par μ 1 →
      ∀ I : Finset ℤ, (∀ i ∈ I, L * dyadicRadius i < 1 ∧ dyadicRadius i ≤ 1) →
      ∀ w : ℤ → ℝ, (∀ i ∈ I, dyadicRadius i ^ 2 / 2 ≤ w i ∧ w i ≤ dyadicRadius i ^ 2) →
      (∑ i ∈ I, energy (lineMeasure (lifted μ)) (w i)) ≤ Q := by
  have hs' : 0 < s := by rw [hs]; positivity
  obtain ⟨L,A,B,N,hL,hA,hB,hf⟩ := group_fitted_partition hc (by omega) (by omega) hs hC hM
  obtain ⟨P,hP,ht⟩ := one_scale (k := k) d hs' hC B N
  obtain ⟨V,hV,hv⟩ := group_net_area d hs' hC N
  refine ⟨L,P*(A*2^s + V*2),by linarith,by positivity,?_⟩
  intro μ hμ hS hz hb I hI w hw
  have hzero := (zero_mem_support_lifted μ).mpr hz
  have hd : Below (groupDiff d) (lifted μ) 1 := (below_lifted μ 1).mpr hb
  obtain ⟨J,θ,τ,e,he,hov,hpart,hcost⟩ := hf (lifted μ) ⟨μ,rfl⟩ hμ.lifted hS.lifted
    0 hzero 2 zero_lt_two (by simpa using hd) I
    (fun i hi => ⟨(hI i hi).2.trans one_le_two,hd.mono (hI i hi).1.le⟩)
  let E := fun i => ∑ u ∈ J i, dyadicRadius i ^ s * (e i u)^2
  have hsum (i : ℤ) (hi : i ∈ I) : energy (lineMeasure (lifted μ)) (w i) ≤
      P * (E i + V * dyadicRadius i ^ 2) := by
    have hr := dyadic_pos i
    have hr2 : 2 * dyadicRadius i ≤ 1 :=
      (mul_le_mul_of_nonneg_right (show (2:ℝ) ≤ L by linarith) hr.le).trans (hI i hi).1.le
    have harea := hv _ hμ.lifted hzero _ hr (hI i hi).2 (hd.mono (hI i hi).2)
      (J i) (fun U hU => (he i hi U hU).1) (hov i hi)
    refine (ht μ hμ _ _ hr (hb.mono hr2) (hw i hi).1 (hw i hi).2
      (J i) (θ i) (τ i) (e i) (fun U hu => ⟨(he i hi U hu).1.1,(he i hi U hu).2⟩)
      (hov i hi) (hpart i hi)).trans (mul_le_mul_of_nonneg_left ?_ hP.le)
    simp_rw [mul_add,Finset.sum_add_distrib]
    exact add_le_add le_rfl (by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right harea (sq_nonneg _))
  refine (Finset.sum_le_sum hsum).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (add_le_add hcost (mul_le_mul_of_nonneg_left
    (sum_dyadicRadius_sq_le I (fun i hi => (hI i hi).2)) hV.le)) hP.le

end TimeTent

/-- Proposition 6.1 for k < d and s = k+2. For s-ADR measures with fixed positive
regularity and square bounds, uniform plane fits on lifts give the power estimate below the diameter. -/
theorem square_to_power {d k : ℕ} {C M : ℝ}
    (hc : Inputs.Cao43_44On d k (range (lifted (d := d))))
    (hk : k < d) (hC : 0 < C) (hM : 0 < M) :
    let s := (k:ℝ)+2
    ∃ W θ : ℝ, 0 < W ∧ 0 < θ ∧ ∀ μ : Measure (Point d),
      ADR par s C μ → Square par μ s k M → Power μ s W θ := by
  intro s
  have hs : 0 < s := by unfold s; positivity
  obtain ⟨L,Q,hL,hQ,he⟩ := TimeTent.energy_packing hc hk (rfl : s = (k:ℝ)+2) hC hM
  obtain ⟨G,hG,hg⟩ := (group_homogeneous d).upper_growth hs.le hC
  obtain ⟨W,hW,hent⟩ := TimeTent.tent_telescoping L Q (4 * G * 3^s) hL hQ (by positivity)
  refine TimeTent.power_of_line_small hs hC hM ?_
  intro η hη
  obtain ⟨δ,hδ,hsmall⟩ := TimeTent.entropy_small_set W hW η hη
  refine ⟨δ,hδ,?_⟩
  intro μ hμ hS hz hd
  have := TimeTent.lineMeasure_finite hμ.lifted
  have ht := TimeTent.lineMeasure_ae (lifted μ)
  have hmass := TimeTent.lineMeasure_real_le hμ.lifted hG
    (hg _ hμ.lifted _ ((zero_mem_support_lifted μ).mpr hz) 3 (by norm_num))
  exact hsmall _ ht (hent _ hmass ht (he μ hμ hS hz hd))

end Parabolic
