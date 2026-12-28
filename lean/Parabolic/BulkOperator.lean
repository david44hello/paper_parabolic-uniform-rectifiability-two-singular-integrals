-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeightCoordinates
public import Parabolic.SharpBall
public import Parabolic.Oscillation

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d : ℕ} {s G R M L δ : ℝ} {μ : Measure (Point d)} {g v : Point d → ℝ}
  {T : Fin d → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
  {V : Submodule ℝ (Space d)} {e a : Space d}

open PairTail

/-- A common sharp truncation represents the pairing with a projected
component on every fixed ball containing the support of the test. -/
theorem canonical_ball_height {x : Point d} (hs : 0 < s) (hG : 0 < G) (hμ : μ.Regular)
    (hu : ∀ x t, 0 < t → μ (ball par x t) ≤ ENNReal.ofReal (G * t^s))
    (hop : Annular par μ (evenHeat s) M)
    (hT : ∀ i, Canonical μ (fun z => evenHeat s z i) (T i))
    (hδ : 0 < δ) (hv : v = heightComponent δ a V e) (he : ‖e‖ = 1)
    (hg : Continuous g) (hL : 0 < L) (hl : ∀ p q, |g p - g q| ≤ L*gauge (par p q))
    (hg₂ : MemLp g 2 μ) (hR : 0 < R) (hsub : Function.support g ⊆ ball par x R) :
    (∑ i, (Vᗮ.starProjection e) i * inner ℝ (T i (ballIndicator hu x R)) (hg₂.toLp g)) =
      δ * bulkPairAt μ s g v x R := by
  subst v
  let f := (ball par x R).indicator (fun _ => (1:ℝ))
  have hf : MemLp f 2 μ := memLp_indicator_const 2 (ball_meas _ _).nullMeasurableSet 1
    (Or.inr (PairTail.finite hu (ball_bounded x R)))
  have hf' : hf.toLp f = ballIndicator hu x R := rfl
  have ht := Canonical.tendsto_heat_sum hop hT (Vᗮ.starProjection e) f g hf hg₂
  rw [hf'] at ht
  have hv' := continuous_heightComponent δ a V e
  have hi := heat_pair_integrable_at hs hG hμ hu x hR hv' hg (inv_pos.mpr hδ) hL
    (heightComponent_lipschitz hδ a V he) hl
  have hh := (sharpWindow_tendsto_bulk hi).const_mul δ
  refine tendsto_nhds_unique ht ((hh.mono_left (Ultrafilter.of_le atTop)).congr'
    (Eventually.of_forall fun n => ?_))
  exact (sharp_ball_pairing (K := fun z => ∑ i, (Vᗮ.starProjection e) i * evenHeat s z i)
    hμ hs hg hv' hsub (height_coord_evenHeat V e s hδ a) n).symm


/-- Exhausting balls about x recovers the common operator pairing at x.
The test has zero integral, so no limit of constants is involved. -/
theorem tendsto_bulkPairAt {x : Point d} (hs : 0 < s) (hG : 0 < G) (hμ : μ.Regular)
    (hu : ∀ x t, 0 < t → μ (ball par x t) ≤ ENNReal.ofReal (G * t^s))
    (hop : Annular par μ (evenHeat s) M)
    (hT : ∀ i, Canonical μ (fun z => evenHeat s z i) (T i))
    {D : ℝ} (hD : 0 < D) (hK : ∀ i : Fin d,
      Inputs.StandardKernel par s D (fun z : Point d => evenHeat s z i))
    (hδ : 0 < δ) (hv : v = heightComponent δ a V e) (he : ‖e‖ = 1)
    (hg : Continuous g) (hL : 0 < L) (hl : ∀ p q, |g p - g q| ≤ L*gauge (par p q))
    (hg₂ : MemLp g 2 μ) (hR : 0 < R) (hsub : Function.support g ⊆ ball par x R)
    (hzero : (∫ p, g p ∂μ) = 0) :
    Tendsto (fun t : ℝ => bulkPairAt μ s g v x t) atTop
      (𝓝 ((∑ i, (Vᗮ.starProjection e) i *
        largeBallPair hu (T i) x (hg₂.toLp g)) / δ)) := by
  have h := tendsto_finsetSum (s := Finset.univ) fun i _ =>
    (tendsto_largeBallPair hs hG hD hu (hK i) (hT i).associated hR hg₂ hsub hzero).const_mul
      ((Vᗮ.starProjection e) i)
  refine (h.div_const δ).congr' ?_
  filter_upwards [eventually_ge_atTop R] with t ht
  have ht' : Function.support g ⊆ ball par x t :=
    fun p hp => (show gauge (par x p) < R from hsub hp).trans_le ht
  change (∑ i, (Vᗮ.starProjection e) i *
    inner ℝ (T i (ballIndicator hu x t)) (hg₂.toLp g)) / δ = _
  rw [canonical_ball_height hs hG hμ hu hop hT hδ hv he hg hL hl hg₂
    (hR.trans_le ht) ht',mul_div_cancel_left₀ _ hδ.ne']

end Parabolic
