-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.TentCover
public import Parabolic.HeightSelection

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d : ℕ} {s C b E A B : ℝ} {δ : ℕ → ℝ}
  {μ : ℕ → Measure (Point d)} {v : ℕ → Point d → ℝ}

/-- Passing to a smaller filter is allowed. In particular, no sequence of
strong limits for interpolants has to be chosen. -/
theorem tent_strong_zero (l : Filter ℕ) (hs : 0 < s) (hC : 0 < C) (hb : 0 < b)
    (hμ : ∀ j, ADR par s C (μ j)) (hsp : ∀ j, Spread (μ j) b)
    (hz : ∀ j, 0 ∈ (μ j).support) (hd : ∀ᶠ j in l, Below par (μ j) 1)
    (hv : ∀ j, Continuous (v j)) {M : ℝ} (hM : 0 < M)
    (hl : ∀ᶠ j in l, (∫ p in ball par 0 3, |v j p| ∂μ j) ≤ M)
    (hE : 0 < E)
    (hen : ∀ᶠ j in l, heatEnergy (μ j) s (ball par 0 2) (v j) ≤ ENNReal.ofReal E)
    (hw : ∀ f : Point d → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun j => ∫ p, f p * v j p ∂μ j) l (𝓝 0)) :
    ∀ a : ℝ, 0 < a → ∀ᶠ j in l,
      (∫⁻ p in ball par 0 1, ENNReal.ofReal ((v j p)^2) ∂μ j) < ENNReal.ofReal a := by
  obtain ⟨K,hK,hcov⟩ := tent_cover d hs hC hb
  obtain ⟨G,hG,hupper⟩ := par_upper_growth_all_centers d hs hC
  intro a ha
  let D := K*(E+G*2^s)
  have hD : 0 < D := by unfold D; positivity
  let r := min 1 (a/(2*D))
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r ≤ 1 := min_le_left _ _
  have hsmall : K*r*E + K*r^2*(G*2^s) < a := by
    have hle : r*D ≤ a/2 := (le_div_iff₀ hD).mp
      ((min_le_right 1 (a/(2*D))).trans_eq (by field_simp))
    have hr2 : r^2 ≤ r := by nlinarith
    calc
      _ ≤ K*r*E + K*r*(G*2^s) := by gcongr
      _ = r*D := by unfold D; ring
      _ < _ := hle.trans_lt (half_lt_self ha)
  have ht := tent_uniform l (fun i => (hμ i).regular) hv hM hl hw hr hr1
    (show 0 < r*r^(s+1) by positivity)
  filter_upwards [ht,hd,hen] with j hj hdj hej
  have hu := hupper _ (hμ j) 0 2 zero_lt_two
  refine (hcov _ (hμ j) (hsp j) (hz j) r hr hr1 (hdj.mono hr1) _ (hv j) r hr hj).trans_lt ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left hej zero_le)
    (mul_le_mul_of_nonneg_left hu zero_le)).trans_lt ?_
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (ENNReal.ofReal_lt_ofReal_iff ha).mpr hsmall

/-- The mass of a selected component prevents weak convergence to zero
once the local energy has been bounded. -/
theorem height_nonzero (l : Filter ℕ) [l.NeBot] (hd : 0 < d)
    (hs : 0 < s) (hC : 0 < C) (hb : 0 < b) (hA : 0 < A)
    (hμ : ∀ j, ADR par s C (μ j)) (hsp : ∀ j, Spread (μ j) b)
    (hz : ∀ j, 0 ∈ (μ j).support) (hdiam : ∀ᶠ j in l, Below par (μ j) 1)
    (hv : ∀ j, HeightBounds (μ j) s (δ j) A B (v j))
    (hδ : ∀ᶠ j in l, 3 ≤ ((δ j)⁻¹)^2)
    (hE : 0 < E)
    (hen : ∀ᶠ j in l, heatEnergy (μ j) s (ball par 0 2) (v j) ≤ ENNReal.ofReal E) :
    ¬ ∀ f : Point d → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun j => ∫ p, f p * v j p ∂μ j) l (𝓝 0) := by
  intro hw
  obtain ⟨G,hG,hupper⟩ := par_upper_growth_all_centers d hs hC
  let M := Real.sqrt (A*G) * 3^(s+1+1/4)
  have hM : 0 < M := by unfold M; positivity
  have hl : ∀ᶠ j in l, (∫ p in ball par 0 3, |v j p| ∂μ j) ≤ M := by
    filter_upwards [hδ] with j hj
    have h := height_growth_l1 hG hA (hupper _ (hμ j) 0) (hv j).cont.measurable
      (hv j).growth 3 (by norm_num) hj
    rw [← ofReal_integral_eq_lintegral_ofReal
      (show IntegrableOn (fun p => |v j p|) (ball par 0 3) (μ j) from by
        have := (hμ j).regular
        exact ((hv j).cont.abs.continuousOn.integrableOn_compact
          (isCompact_closedBall _ _)).mono_set (ball_subset_metric_closedBall 0 (by norm_num)))
      (Eventually.of_forall fun _ => abs_nonneg _)] at h
    exact (ENNReal.ofReal_le_ofReal_iff hM.le).mp h
  obtain ⟨j,hj⟩ := (tent_strong_zero l hs hC hb hμ hsp hz hdiam (fun j => (hv j).cont)
    hM hl hE hen hw (1/d) (by positivity)).exists
  have := (hμ j).regular
  have hi : IntegrableOn (fun p => (v j p)^2) (ball par 0 1) (μ j) :=
    (((hv j).cont.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set (ball_subset_metric_closedBall 0 zero_le_one)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)] at hj
  exact hj.not_ge (ENNReal.ofReal_le_ofReal (hv j).mass)

end Parabolic
