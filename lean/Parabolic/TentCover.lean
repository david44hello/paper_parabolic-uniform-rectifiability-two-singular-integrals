-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.TentVariance
public import Parabolic.TentUniform
public import Parabolic.EnergyCover
public import Parabolic.Net

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

open scoped Classical
variable {d : ℕ} {s C b r ε : ℝ}

private theorem lintegral_finite_cover {X : Type} [MeasurableSpace X] (μ : Measure X)
    (J : Finset X) (U : X → Set X) (F : X → ℝ≥0∞) :
    (∫⁻ x in ⋃ i ∈ J, U i, F x ∂μ) ≤ ∑ i ∈ J, ∫⁻ x in U i, F x ∂μ := by
  induction J using Finset.induction_on with
  | empty => simp
  | @insert i J hi ih =>
    rw [Finset.sum_insert hi,Finset.set_biUnion_insert]
    exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)

/-- A small pairing against every tent at one radius controls the full
second moment. The overlap constant does not depend on that radius. -/
theorem tent_cover (d : ℕ) (hs : 0 < s) (hC : 0 < C) (hb : 0 < b) :
    ∃ K : ℝ, 0 < K ∧ ∀ μ : Measure (Point d), ADR par s C μ → Spread μ b →
      0 ∈ μ.support → ∀ r : ℝ, 0 < r → r ≤ 1 → Below par μ r →
      ∀ v : Point d → ℝ, Continuous v → ∀ ε : ℝ, 0 < ε →
      (∀ x ∈ closedBall par 0 1, |∫ q, vertexTent x r q * v q ∂μ| ≤ ε * r ^ (s + 1)) →
      (∫⁻ q in ball par 0 1, ENNReal.ofReal ((v q)^2) ∂μ) ≤
        ENNReal.ofReal (K*r) * heatEnergy μ s (ball par 0 2) v +
        ENNReal.ofReal (K*ε^2) * μ (ball par 0 2) := by
  obtain ⟨N,hnet⟩ := par_homogeneous.finite_net (d := d) gauge_par_comm
  obtain ⟨A,hA,hvar⟩ := tent_variance d s C b hs hC hb
  refine ⟨A*((N:ℝ)+1),by positivity,?_⟩
  intro μ hμ hsp hz r hr hr1 hd v hv ε he ht
  obtain ⟨J,_,hJ,_,hcov,hov⟩ := hnet μ.support 0 hz 1 r one_pos hr
  let U := fun x : Point d => ball par x r
  let V := ball par (0 : Point d) 2
  have hcover : ball par (0 : Point d) 1 ≤ᵐ[μ] ⋃ i ∈ J, U i := by
    filter_upwards [Measure.support_mem_ae (μ := μ)] with p hp
    intro h
    exact hcov ⟨hp,(show gauge (par 0 p) < 1 from h).le⟩
  have hm (i) (_ : i ∈ J) : MeasurableSet (U i) := measurable_ball _ _
  have hsub (i) (hi : i ∈ J) : U i ⊆ V := by
    intro p hp
    refine (par_triangle 0 i p).trans_lt ?_
    linarith only [show gauge (par 0 i) ≤ 1 from (hJ hi).2,show gauge (par i p) < r from hp,hr1]
  have hover (p : Point d) : (J.filter fun i => p ∈ U i).card ≤ N := by
    refine (Finset.card_le_card ?_).trans (hov p)
    intro i hi
    obtain ⟨hi,hip⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_filter.mpr ⟨hi,?_⟩
    rw [gauge_par_comm]
    linarith only [show gauge (par i p) < r from hip,hr]
  have hmass : (∑ i ∈ J, μ (U i)) ≤ N * μ V := by
    simpa only [setLIntegral_const,one_mul] using
      sum_setLIntegral_le_overlap (μ := μ) J U hm hsub hover (fun _ => 1)
  have henergy := heatEnergy_cover μ s v J U hm hsub hover
  have hscale (t : ℝ) (ht : 0 ≤ t) (E : ℝ≥0∞) :
      ENNReal.ofReal (A*t) * (N*E) ≤ ENNReal.ofReal (A*((N:ℝ)+1)*t)*E := by
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ zero_le
    rw [← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg hA.le ht])
  refine (lintegral_mono_set' hcover).trans ((lintegral_finite_cover μ J U _).trans ?_)
  refine (Finset.sum_le_sum (fun i hi => hvar μ hμ hsp i (hJ hi).1 r hr hd v hv ε he
    (ht i (hJ hi).2))).trans ?_
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
  exact add_le_add ((mul_le_mul_of_nonneg_left henergy zero_le).trans (hscale r hr.le _))
    ((mul_le_mul_of_nonneg_left hmass zero_le).trans (hscale _ (sq_nonneg ε) _))

end Parabolic
