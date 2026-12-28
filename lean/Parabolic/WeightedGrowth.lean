-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Symmetrize

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {k : ℕ} {v : Point k → ℝ} {γ C s R : ℝ}

namespace WeightedGrowth

/-- Volume of the unit spatial ball times the length of the unit time interval. -/
def boxMass (k : ℕ) : ℝ :=
  2 * ((volume : Measure (Space k)) (Metric.ball 0 1)).toReal

theorem boxMass_pos (k : ℕ) : 0 < boxMass k :=
  mul_pos zero_lt_two (ENNReal.toReal_pos
    (Metric.measure_ball_pos (volume : Measure (Space k)) 0 zero_lt_one).ne' measure_ball_ne_top)

/-- The spatial radius is at most R and the time coordinate has
absolute value at most R², including in spatial dimension zero. -/
theorem volume_ball_le (hs : s = (k:ℝ)+2) (hR : 0 < R) :
    volume (ball par (0 : Point k) R) ≤ ENNReal.ofReal (boxMass k * R^s) := by
  have hsub : ball par (0 : Point k) R ⊆
      Metric.ball (0 : Space k) R ×ˢ Icc (-(R^2)) (R^2) := by
    intro p hp
    have h : gauge p < R := by simpa [ball,par,gauge_neg] using hp
    refine ⟨?_,abs_le.mp ?_⟩
    · rw [Metric.mem_ball,dist_zero_right]
      exact (spatial_le_gauge p).trans_lt h
    · have h2 := pow_le_pow_left₀ (gauge_nonneg p) h.le 2
      linarith [four_mul_abs_snd_le_gauge_sq p, abs_nonneg p.2]
  refine (measure_mono hsub).trans ?_
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
    (volume : Measure (Space k)).addHaar_ball_of_pos 0 hR, finrank_euclideanSpace_fin]
  let m := (volume : Measure (Space k)) (Metric.ball 0 1)
  have he : m = ENNReal.ofReal m.toReal := (ENNReal.ofReal_toReal measure_ball_ne_top).symm
  change ENNReal.ofReal (R^k) * m * ENNReal.ofReal (R^2 - -(R^2)) ≤
    ENNReal.ofReal (2 * m.toReal * R^s)
  nth_rw 1 [he]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    hs, Real.rpow_add hR, Real.rpow_natCast, Real.rpow_two]
  exact le_of_eq (congrArg ENNReal.ofReal (by ring))

/-- Cauchy–Schwarz in extended nonnegative reals, before taking any
finite-mass or integrability hypotheses. -/
theorem lintegral_abs_sq {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {f : X → ℝ} (hm : Measurable f) :
    (∫⁻ x, ENNReal.ofReal |f x| ∂μ)^2 ≤
      (∫⁻ x, ENNReal.ofReal ((f x)^2) ∂μ) * μ univ := by
  have h₁ : AEStronglyMeasurable (fun _ => (1:ℝ)) μ := aestronglyMeasurable_const
  have h := lintegral_eNorm_mul_le_eLpNorm_two hm.aestronglyMeasurable h₁
  simp only [eNorm_one,mul_one,Real.eNorm_eq_ofReal_abs] at h
  refine (pow_le_pow_left h 2).trans_eq ?_
  rw [mul_pow,eLpNorm_two_sq_eq_lintegral hm.aestronglyMeasurable,
    eLpNorm_two_sq_eq_lintegral h₁]
  simp only [eNorm_one,one_pow,lintegral_const,one_mul]
  congr 1
  refine lintegral_congr fun x => ?_
  rw [Real.eNorm_eq_ofReal_abs,sq,← ENNReal.ofReal_mul (abs_nonneg _),abs_mul_abs_self,sq]

end WeightedGrowth

/-- L² height growth implies L¹ growth of order s + 1 + γ. -/
theorem height_l1_growth (hs : s = (k:ℝ)+2) (hc : 0 < C)
    (hm : Measurable v) (hR : 1 ≤ R)
    (hg : (∫⁻ p in ball par 0 R, ENNReal.ofReal ((v p)^2) ∂volume) ≤
      ENNReal.ofReal (C*R^(s+2+2*γ))) :
    (∫⁻ p in ball par 0 R, ENNReal.ofReal |v p| ∂volume) ≤
      ENNReal.ofReal (Real.sqrt (C * WeightedGrowth.boxMass k) * R^(s+1+γ)) := by
  have hr := zero_lt_one.trans_le hR
  have hbox := WeightedGrowth.boxMass_pos k
  have hi := WeightedGrowth.lintegral_abs_sq (volume.restrict (ball par 0 R)) hm
  rw [Measure.restrict_apply_univ] at hi
  apply ennreal_le_of_sq_le_sq
  refine hi.trans ((mul_le_mul' hg (WeightedGrowth.volume_ball_le hs hr)).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), sq, ← ENNReal.ofReal_mul (by positivity)]
  apply congrArg ENNReal.ofReal
  rw [mul_mul_mul_comm C, ← Real.rpow_add hr, ← sq, mul_pow, Real.sq_sqrt (by positivity),
    sq, ← Real.rpow_add hr]
  congr 2
  ring

namespace WeightedGrowth

/-- Dyadic shells for 1 + gauge, so the first shell covers the origin. -/
def shell (k n : ℕ) : Set (Point k) :=
  {p | (2:ℝ)^n ≤ 1 + gauge p ∧ 1 + gauge p < 2 * (2:ℝ)^n}

theorem shell_meas (k n : ℕ) : MeasurableSet (shell k n) :=
  (measurableSet_le measurable_const (measurable_const.add measurable_gauge)).inter
    (measurableSet_lt (measurable_const.add measurable_gauge) measurable_const)

theorem shell_cover (k : ℕ) : (⋃ n, shell k n) = univ := by
  refine eq_univ_of_forall fun p => ?_
  obtain ⟨n,hl,hu⟩ := exists_nat_pow_near (le_add_of_nonneg_right (gauge_nonneg p) :
    1 ≤ 1 + gauge p) (by norm_num : (1:ℝ) < 2)
  rw [pow_succ, mul_comm] at hu
  exact mem_iUnion.mpr ⟨n,hl,hu⟩

theorem shell_subset (k n : ℕ) : shell k n ⊆ ball par 0 (2 * (2:ℝ)^n) := by
  intro p hp
  change gauge (par 0 p) < _
  rw [par, zero_sub, gauge_neg]
  exact (lt_one_add _).trans hp.2

private theorem shell_factor (D s γ : ℝ) (n : ℕ) :
    ((2:ℝ)^n)^(-s-2) * (D * (2 * (2:ℝ)^n)^(s+1+γ)) =
      (D * 2^(s+1+γ)) * ((2:ℝ)^(γ-1))^n := by
  have hr : 0 < (2:ℝ)^n := by positivity
  have hpow : ((2:ℝ)^n)^(-s-2) * ((2:ℝ)^n)^(s+1+γ) = ((2:ℝ)^(γ-1))^n := by
    rw [← Real.rpow_add hr, show -s-2+(s+1+γ) = γ-1 by ring,
      ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), mul_comm (n:ℝ),
      Real.rpow_mul_natCast (by norm_num)]
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le, ← hpow]
  ring

/-- On a shell the weight contributes the power -s-2, leaving a net
power γ-1 after the L¹ bound on the enclosing ball. -/
theorem shell_le {D : ℝ} (hs : 0 ≤ s)
    (hL : ∀ R : ℝ, 1 ≤ R → (∫⁻ p in ball par 0 R, ENNReal.ofReal |v p| ∂volume) ≤
      ENNReal.ofReal (D * R^(s+1+γ))) (n : ℕ) :
    (∫⁻ p in shell k n, ENNReal.ofReal (|v p| * (1+gauge p)^(-s-2)) ∂volume) ≤
      ENNReal.ofReal ((D * 2^(s+1+γ)) * ((2:ℝ)^(γ-1))^n) := by
  have hr : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  have hr' := zero_lt_one.trans_le hr
  calc
    _ ≤ ∫⁻ p in shell k n, ENNReal.ofReal (((2:ℝ)^n)^(-s-2)) * ENNReal.ofReal |v p| ∂volume := by
      refine setLIntegral_mono' (shell_meas k n) fun p hp => ?_
      rw [← ENNReal.ofReal_mul (by positivity), mul_comm _ |v p|]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hr' hp.1 (by linarith)) (abs_nonneg _))
    _ ≤ ENNReal.ofReal (((2:ℝ)^n)^(-s-2)) *
        ENNReal.ofReal (D * (2 * (2:ℝ)^n)^(s+1+γ)) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_of_nonneg_left ((lintegral_mono_set (shell_subset k n)).trans
        (hL _ (by linarith))) zero_le
    _ = _ := by rw [← ENNReal.ofReal_mul (by positivity), shell_factor]

theorem weighted_lintegral_le {D : ℝ} (hD : 0 < D) (hs : 0 ≤ s) (hγ : γ < 1)
    (hL : ∀ R : ℝ, 1 ≤ R → (∫⁻ p in ball par 0 R, ENNReal.ofReal |v p| ∂volume) ≤
      ENNReal.ofReal (D * R^(s+1+γ))) :
    (∫⁻ p, ENNReal.ofReal (|v p| * (1+gauge p)^(-s-2)) ∂volume) ≤
      ENNReal.ofReal (D * 2^(s+1+γ) * (1 - (2:ℝ)^(γ-1))⁻¹) := by
  have hq : (2:ℝ)^(γ-1) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hsum : ∑' n : ℕ, ENNReal.ofReal ((D * 2^(s+1+γ)) * ((2:ℝ)^(γ-1))^n) =
      ENNReal.ofReal (D * 2^(s+1+γ) * (1 - (2:ℝ)^(γ-1))⁻¹) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      ((summable_geometric_of_lt_one (by positivity) hq).mul_left _),
      tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hq]
  have h := lintegral_iUnion_le (μ := volume) (shell k)
    (fun p => ENNReal.ofReal (|v p| * (1+gauge p)^(-s-2)))
  rw [shell_cover, Measure.restrict_univ] at h
  exact h.trans ((tsum_le_tsum (shell_le hs hL)).trans_eq hsum)

end WeightedGrowth

/-- The large-ball L² growth in Lemma 5.2 gives an integrable weighted
height. Only the upper bound on γ is needed for convergence. -/
theorem weighted_height_integrable {k : ℕ} {v : Point k → ℝ} {γ C s : ℝ}
    (hs : s = (k:ℝ)+2) (hc : 0 < C) (hγ : 0 < γ) (hγ' : γ < 1)
    (hm : Measurable v)
    (hg : ∀ R : ℝ, 1 ≤ R → (∫⁻ p in ball par 0 R, ENNReal.ofReal ((v p)^2) ∂volume) ≤
      ENNReal.ofReal (C*R^(s+2+2*γ))) :
    Integrable (fun p => |v p| * (1+gauge p)^(-s-2)) volume := by
  have hγI : γ ∈ Ioo (0:ℝ) 1 := ⟨hγ,hγ'⟩
  have hs' : 0 ≤ s := by rw [hs]; positivity
  have hD := Real.sqrt_pos.mpr (mul_pos hc (WeightedGrowth.boxMass_pos k))
  have hbound := WeightedGrowth.weighted_lintegral_le (v := v) hD hs' hγI.2
    (fun R hR => height_l1_growth hs hc hm hR (hg R hR))
  have hmeas : Measurable (fun p => |v p| * (1+gauge p)^(-s-2)) :=
    hm.abs.mul ((measurable_const.add measurable_gauge).pow_const _)
  refine (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable ?_).mp
    (hbound.trans_lt ENNReal.ofReal_lt_top).ne
  exact Filter.Eventually.of_forall fun p => mul_nonneg (abs_nonneg _)
    (Real.rpow_nonneg (add_nonneg zero_le_one (gauge_nonneg p)) _)

end Parabolic
