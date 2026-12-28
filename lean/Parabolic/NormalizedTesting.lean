-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OuterEstimate
public import Parabolic.HeatTestScale
public import Parabolic.BulkScale
public import Parabolic.BulkOperator
public import Parabolic.LipschitzCost

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ : Measure (Point d)} {s G M r H δ η : ℝ}
  {T : Fin d → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}

/-- The normalized heights satisfy the required testing bound if the
original ball has small oscillation. The two powers of the scaling
factor in the testing norm are kept separate through the calculation. -/
theorem normalized_testing (hs : 0 < s) (hG : 0 < G) (hμ : μ.Regular)
    (hu : ∀ x t, 0 < t → μ (ball par x t) ≤ ENNReal.ofReal (G * t^s))
    (hop : Annular par μ (evenHeat s) M)
    (hT : ∀ i, Canonical μ (fun z => evenHeat s z i) (T i))
    (x : Point d) (hr : 0 < r) (hH : 0 < H) (hδ : 0 < δ) (hη : 0 < η)
    (hosc : lipOscillation hu T H r x ≤ ENNReal.ofReal ((η*δ)^2 * r^s))
    (a : Space d) (V : Submodule ℝ (Space d)) {e : Space d} (he : ‖e‖ = 1) :
    PairControl (normalizeMeasure par s μ x r) s (heightComponent δ a V e) H η := by
  intro g hg hsub hzero L hL hl Q hQ hn hen
  let f := g ∘ normalizeMap par x r
  have hf : Continuous f := hg.comp (par_homogeneous.continuous_normalizeMap x r)
  have hfsub := support_comp_normalizeMap x hr hsub
  have hfzero : (∫ p, f p ∂μ) = 0 := by
    rw [integral_normalizeMeasure_par μ s x hr hg] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (Real.rpow_pos_of_pos hr _).ne'
  have hfn : eLpNorm f 2 μ ≤ ENNReal.ofReal (Q * r^(s/2)) := by
    unfold f
    rw [eLpNorm_comp_normalizeMap μ s x hr, mul_comm Q, ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_of_nonneg_left hn zero_le
  have hfe : heatEnergy μ s univ f ≤ ENNReal.ofReal (Q^2 * r^(s-1)) := by
    unfold f
    rw [heatEnergy_comp_normalizeMap μ s x hr, mul_comm (Q^2), ENNReal.ofReal_mul (by positivity)]
    exact mul_le_mul_of_nonneg_left hen zero_le
  have hf₂ : MemLp f 2 μ :=
    (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr (hfn.trans_lt ENNReal.ofReal_lt_top)
  have hcost := scaled_lip_cost_evenHeat hs hG hu T (fun i => (hT i).associated)
    hH (mul_pos hη hδ) x r hr hosc hf₂ hfsub hfzero hQ hfn hfe
    ⟨L/r,div_pos hL hr,lip_comp_normalizeMap x hr hl⟩
  let z := fun i => largeBallPair hu (T i) x (hf₂.toLp f)
  let P := ∑ i, (Vᗮ.starProjection e) i * z i
  have hP : |P| ≤ η*δ*Q*r^s :=
    le_of_sq_le_sq ((height_coord_cauchy V he z).trans hcost) (by positivity)
  refine ⟨P/δ/r^s,?_,?_⟩
  · obtain ⟨D,hD,hK⟩ := evenHeat_par_standard d s
    have ht := tendsto_bulkPairAt hs hG hμ hu hop hT hD hK hδ
      (rfl : heightComponent δ (x.1 + r • a) V e = _) he hf (div_pos hL hr)
      (lip_comp_normalizeMap x hr hl) hf₂ (mul_pos hH hr) hfsub hfzero
    have hscale : Tendsto (fun R : ℝ => r*R) atTop atTop :=
      tendsto_id.const_mul_atTop hr
    refine ((ht.comp hscale).div_const (r^s)).congr' (Eventually.of_forall fun R => ?_)
    dsimp only [Function.comp_apply,f]
    rw [bulkPairAt_heightComponent hμ s hr,mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hr _).ne']
  · have hpow := Real.rpow_pos_of_pos hr s
    rw [abs_div,abs_div,abs_of_pos hδ,abs_of_pos hpow,div_le_iff₀ hpow,div_le_iff₀ hδ]
    exact hP.trans_eq (by ring)

end Parabolic
