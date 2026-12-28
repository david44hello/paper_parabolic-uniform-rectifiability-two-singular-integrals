-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.BulkPair
public import Parabolic.LostHeatRow

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ : Measure (Point d)} {g v : Point d → ℝ} {h b R : ℝ}

/-- Local integrability on the product follows from continuity on the
compact pair of closed balls, for every real exponent s. -/
theorem lostHeat_pair_integrable (s : ℝ) (hμ : μ.Regular)
    (hv : Continuous v) (hg : Continuous g) (hb : 0 < b) (R : ℝ) :
    let ρ := μ.restrict (ball par 0 R)
    Integrable (fun z : Point d × Point d =>
      g z.1 * ((v z.1 - v z.2) * lostHeat s b (par z.1 z.2))) (ρ.prod ρ) := by
  have hc : Continuous (fun z : Point d × Point d =>
      g z.1 * ((v z.1 - v z.2) * lostHeat s b (par z.1 z.2))) :=
    (hg.comp continuous_fst).mul (((hv.comp continuous_fst).sub
      (hv.comp continuous_snd)).mul ((continuous_lostHeat s hb).comp continuous_uncurry_par))
  have hK := isCompact_closedBall_par (0 : Point d) R
  have hsub : ball par (0 : Point d) R ⊆ closedBall par 0 R :=
    fun q hq => (show gauge (par 0 q) < R from hq).le
  dsimp only
  rw [Measure.prod_restrict]
  exact (hc.continuousOn.integrableOn_compact (hK.prod hK)).mono_set
    (Set.prod_mono hsub hsub)

/-- Integrability of the outer integrand in the cutoff error. -/
theorem lostHeat_outer_integrableOn (s : ℝ) (hμ : μ.Regular)
    (hv : Continuous v) (hg : Continuous g) (hb : 0 < b) (R : ℝ) :
    IntegrableOn (fun p => g p * (∫ q in ball par 0 R,
      (v p - v q) * lostHeat s b (par p q) ∂μ)) (ball par 0 R) μ := by
  have hi := (lostHeat_pair_integrable s hμ hv hg hb R).integral_prod_left
  simp only [integral_const_mul] at hi
  exact hi

/-- The cutoff and the support of the test force both points into the
ball of radius 2b. Increasing the integration radius has no effect. -/
theorem outerPair_eq_weightedPair (s : ℝ) (hμ : μ.Regular) (v : Point d → ℝ)
    (hb : 0 < b) (hhb : h < b) (hs : Function.support g ⊆ ball par 0 h)
    (hR : 2*b ≤ R) :
    outerPair μ s g v b = weightedPair μ s g v R (outerFactor b) := by
  let F := fun z : Point d × Point d =>
    (v z.1 - v z.2) * (g z.1 - g z.2) * heat s (par z.1 z.2) * outerFactor b (par z.1 z.2)
  have hstep {p q : Point d} (hp : g p ≠ 0) (hpq : gauge (par p q) < b) :
      gauge (par 0 p) < 2*b ∧ gauge (par 0 q) < 2*b := by
    have hp' : gauge (par 0 p) < h := hs hp
    exact ⟨by linarith,(par_triangle 0 p q).trans_lt (by linarith)⟩
  have hloc (r : ℝ) (hr : 2*b ≤ r) :
      (∫ z, F z ∂(μ.restrict (ball par 0 r)).prod (μ.restrict (ball par 0 r))) =
        ∫ z, F z ∂μ.prod μ := by
    rw [Measure.prod_restrict]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    rintro ⟨p,q⟩ hout
    change (v p - v q) * (g p - g q) * heat s (par p q) * outerFactor b (par p q) = 0
    by_cases hd : gauge (par p q) < b
    · by_cases he : g p = g q
      · rw [he,sub_self,mul_zero,zero_mul,zero_mul]
      have hin : gauge (par 0 p) < 2*b ∧ gauge (par 0 q) < 2*b := by
        by_cases hp : g p = 0
        · have hq : g q ≠ 0 := fun hq => he (hp.trans hq.symm)
          exact (hstep hq (by rwa [gauge_par_comm q p])).symm
        · exact hstep hp hd
      exact (hout ⟨hin.1.trans_le hr,hin.2.trans_le hr⟩).elim
    · have ht : 2 ≤ 2 * gauge (par p q) / b := (le_div_iff₀ hb).mpr (by linarith)
      rw [outerFactor, χ_eq_zero (by linarith), mul_zero]
  exact congrArg (fun t : ℝ => t/2) ((hloc (2*b) le_rfl).trans (hloc R hR).symm)

/-- Removing the outer cutoff. In the difference of the symmetric
pairings the two height increments paired with g at opposite endpoints
give equal integrals after the swap. -/
theorem bulkPair_sub_outerPair (s : ℝ) (hμ : μ.Regular) (hv : Continuous v)
    (hg : Continuous g) (hb : 0 < b) (hhb : h < b)
    (hs : Function.support g ⊆ ball par 0 h) (hR : 2*b ≤ R)
    (hint : let ρ := μ.restrict (ball par 0 R)
            Integrable (fun z : Point d × Point d =>
              (v z.1 - v z.2) * (g z.1 - g z.2) * heat s (par z.1 z.2)) (ρ.prod ρ)) :
    bulkPair μ s g v R - outerPair μ s g v b =
      ∫ p in ball par 0 R, g p * (∫ q in ball par 0 R,
        (v p - v q) * lostHeat s b (par p q) ∂μ) ∂μ := by
  let ρ := μ.restrict (ball par 0 R)
  let F := fun z : Point d × Point d =>
    (v z.1 - v z.2) * (g z.1 - g z.2) * heat s (par z.1 z.2)
  let H := fun z : Point d × Point d =>
    g z.1 * ((v z.1 - v z.2) * lostHeat s b (par z.1 z.2))
  have hi : Integrable F (ρ.prod ρ) := hint
  have hj : Integrable H (ρ.prod ρ) := lostHeat_pair_integrable s hμ hv hg hb R
  have hj' : Integrable (fun z => H z.swap) (ρ.prod ρ) := hj.swap
  have hadd : Integrable (fun z => H z + H z.swap) (ρ.prod ρ) := hj.add hj'
  have he : (fun z : Point d × Point d => F z * outerFactor b (par z.1 z.2)) =
      fun z => F z - (H z + H z.swap) := by
    funext z
    simp only [F,H,Prod.fst_swap,Prod.snd_swap]
    rw [lostHeat_par_comm s b z.2 z.1]
    unfold lostHeat outerFactor
    ring
  have hpair : (∫ z, H z ∂ρ.prod ρ) =
      ∫ p, g p * (∫ q, (v p - v q) * lostHeat s b (par p q) ∂ρ) ∂ρ := by
    rw [integral_prod _ hj]
    simp only [H, integral_const_mul]
  rw [outerPair_eq_weightedPair s hμ v hb hhb hs hR]
  simp only [bulkPair,weightedPair,mul_one]
  change (∫ z, F z ∂ρ.prod ρ) / 2 -
      (∫ z, F z * outerFactor b (par z.1 z.2) ∂ρ.prod ρ) / 2 =
      ∫ p, g p * (∫ q, (v p - v q) * lostHeat s b (par p q) ∂ρ) ∂ρ
  rw [he, integral_sub hi hadd, integral_add hj hj', integral_prod_swap H, ← hpair]
  ring

end Parabolic
