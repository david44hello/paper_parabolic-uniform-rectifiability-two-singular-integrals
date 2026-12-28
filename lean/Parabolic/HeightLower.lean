-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.ThinTube
public import Parabolic.BestFit

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d k j : ℕ} {μ : Measure (Point d)} {C r s : ℝ}

/-- A small tube covers at most half the regularity lower bound.
The complement inside the ball therefore has at least that much mass. -/
theorem outside_tube (hjk : j < k) (hkd : k ≤ d) (hC : 0 < C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ μ : Measure (Point d), ADR par ((k:ℝ)+2) C μ →
      ∀ x ∈ μ.support, ∀ R : ℝ, 0 < R → Below par μ R →
      ∀ (a : Space d) (V : Submodule ℝ (Space d)), Module.finrank ℝ V = j →
        ENNReal.ofReal (R^((k:ℝ)+2)/(2*C)) ≤
          μ (ball par x R ∩ {q | ε*R ≤ spatialDistance a V q}) := by
  obtain ⟨A,hA,ht⟩ := thin_tube hjk hkd hC
  let ε := min 1 (1/(2*C)/A)
  have he : 0 < ε := by unfold ε; positivity
  have heA : A * ε ≤ 1/(2*C) := by
    rw [mul_comm]
    exact (le_div_iff₀ hA).mp (min_le_right _ _)
  refine ⟨ε,he,?_⟩
  intro μ hμ x hx R hR hd a V hV
  let t := R^((k:ℝ)+2)/(2*C)
  let B := ball par x R
  let U := B ∩ {q | spatialDistance a V q < ε*R}
  let F := B ∩ {q | ε*R ≤ spatialDistance a V q}
  have ht0 : 0 ≤ t := by unfold t; positivity
  have hu : μ U ≤ ENNReal.ofReal t := by
    refine (ht μ hμ x hx R hR ε he (min_le_left _ _) a V hV).trans ?_
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_right heA (by positivity : 0 ≤ R^((k:ℝ)+2))).trans_eq ?_
    unfold t
    ring
  have hcov : B ⊆ U ∪ F := by
    intro q hq
    rcases lt_or_ge (spatialDistance a V q) (ε*R) with hl|hl
    · exact Or.inl ⟨hq,hl⟩
    · exact Or.inr ⟨hq,hl⟩
  have hbound : ENNReal.ofReal (t+t) ≤ ENNReal.ofReal t + μ F := by
    rw [show t+t = R^((k:ℝ)+2)/C by unfold t; ring]
    exact (hμ.bounds x hx R hR hd).1.trans ((measure_mono hcov).trans
      ((measure_union_le U F).trans (add_le_add_left hu _)))
  rw [ENNReal.ofReal_add ht0 ht0] at hbound
  exact (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp hbound

/-- Quantitative nonconcentration of the spatial second moment. The constant
is uniform in the center, radius and affine j-plane for fixed dimensions and C. -/
theorem lower_slice_moment (hjk : j < k) (hkd : k ≤ d) (hC : 0 < C) :
    ∃ c : ℝ, 0 < c ∧ ∀ μ : Measure (Point d), ADR par ((k:ℝ)+2) C μ →
      ∀ x ∈ μ.support, ∀ R : ℝ, 0 < R → Below par μ R →
      ∀ (a : Space d) (V : Submodule ℝ (Space d)), Module.finrank ℝ V = j →
        c * R^((k:ℝ)+2+2) ≤ ∫ q in ball par x R, spatialDistance a V q ^ 2 ∂μ := by
  obtain ⟨ε,he,ht⟩ := outside_tube hjk hkd hC
  refine ⟨ε^2/(2*C),by positivity,?_⟩
  intro μ hμ x hx R hR hd a V hV
  let F := ball par x R ∩ {q | ε*R ≤ spatialDistance a V q}
  have hc : Continuous (spatialDistance a V) :=
    (Metric.continuous_infDist_pt _).comp (continuous_fst.sub continuous_const)
  have hF : MeasurableSet F := (measurableSet_annulus measurableSet_Iio _).inter
    (measurableSet_le measurable_const hc.measurable)
  have hl : ENNReal.ofReal (ε^2/(2*C) * R^((k:ℝ)+2+2)) ≤
      ENNReal.ofReal (fitEnergy μ x R a V.starProjection) := by
    rw [fitEnergy_starProjection hμ,Real.rpow_add hR,Real.rpow_two,
      show ε^2/(2*C)*(R^((k:ℝ)+2)*R^2) = (ε*R)^2*(R^((k:ℝ)+2)/(2*C)) by ring,
      ENNReal.ofReal_mul (sq_nonneg _)]
    refine (mul_le_mul_of_nonneg_left (ht μ hμ x hx R hR hd a V hV) zero_le).trans ?_
    change ENNReal.ofReal ((ε*R)^2) * μ F ≤ _
    rw [← setLIntegral_const]
    refine le_trans ?_ (lintegral_mono_set (show F ⊆ ball par x R from inter_subset_left))
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hF] with q hq
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (mul_nonneg he.le hR.le) hq.2 2)
  rw [fitEnergy_spatialDistance] at hl
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)).mp hl

end Parabolic
