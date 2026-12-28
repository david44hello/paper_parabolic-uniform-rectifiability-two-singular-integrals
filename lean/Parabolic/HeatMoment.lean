-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeatSplit
public import Parabolic.NearDifference
public import Parabolic.ScaleRigidity

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

open scoped SchwartzMap
variable {k : ℕ} {A : ℝ}

theorem integrable_heightWeight (k : ℕ) : Integrable (heightWeight k) volume := by
  let s := (k:ℝ)+2
  have hg (R : ℝ) (hr : 1 ≤ R) :
      (∫⁻ _p in ball par (0 : Point k) R, ENNReal.ofReal ((1:ℝ)^2) ∂volume) ≤
        ENNReal.ofReal (WeightedGrowth.boxMass k * R^(s+2+2*(1/2 : ℝ))) := by
    simp only [one_pow,ENNReal.ofReal_one,setLIntegral_one]
    have h := WeightedGrowth.volume_ball_le (k := k) (s := s) rfl (zero_lt_one.trans_le hr)
    refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_
      (WeightedGrowth.boxMass_pos k).le))
    exact Real.rpow_le_rpow_of_exponent_le hr (by linarith)
  simpa using (weighted_height (v := fun _ : Point k => (1:ℝ)) (s := s) rfl
    (WeightedGrowth.boxMass_pos k) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
    measurable_const hg)

theorem smoothMoment_bound (g : 𝓢(Point k, ℂ))
    (h : ∀ x, ‖g x‖ ≤ A * (1 + gauge x)^(-((2*(k+4):ℕ):ℝ))) :
    smoothMoment g ≤ A * ∫ x, heightWeight k x := by
  rw [← integral_const_mul]
  refine integral_mono (schwartz_integrable_weight g (k+4))
    ((integrable_heightWeight k).const_mul A) fun x => ?_
  have hx := add_pos_of_pos_of_nonneg zero_lt_one (gauge_nonneg x)
  refine (mul_le_mul_of_nonneg_right (h x) (pow_nonneg hx.le _)).trans_eq ?_
  rw [mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hx,heightWeight]
  push_cast
  ring_nf

theorem heightWeight_le_one (x : Point k) : heightWeight k x ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (le_add_of_nonneg_right (gauge_nonneg _))
    (neg_nonpos.mpr (by positivity))

theorem heatDifference_split (g : Point k → ℂ) (p w : Point k) :
    heatDifference g p w = nearDifference g p w + farDifference g p w := by
  by_cases h : gauge w < 1 <;> simp [heatDifference,nearDifference,farDifference,nearHeat,farHeat,h]

theorem farDifference_domination {g : Point k → ℂ} (h : ∀ x, ‖g x‖ ≤ A) (p w : Point k) :
    ‖farDifference g p w‖ ≤ 2*A * |farHeat w| := by
  rw [farDifference,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_div,Complex.norm_ofNat]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  have hh := norm_sub_le (2*g p - g (p+w)) (g (p-w))
  have h' := norm_sub_le (2*g p) (g (p+w))
  rw [norm_mul,Complex.norm_ofNat] at h'
  linarith [h p,h (p+w),h (p-w)]

end Parabolic
