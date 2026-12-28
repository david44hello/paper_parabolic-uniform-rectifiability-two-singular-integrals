-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.EnergyBessel
public import Parabolic.WOT
public import Parabolic.MetricData

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

open scoped RealInnerProductSpace
variable {d : ℕ} {μ : Measure (Point d)} {s C b L D M : ℝ}

/-- L² norm of a finite measure indicator. -/
theorem indicator_test_norm {U : Set (Point d)} (hU : MeasurableSet U)
    (hf : MemLp (U.indicator fun _ => (1:ℝ)) 2 μ) :
    ‖hf.toLp _‖ ^ 2 = μ.real U := by
  rw [Lp.norm_toLp,eLpNorm_indicator_const hU.nullMeasurableSet (by norm_num) (by simp),
      eNorm_one,one_mul,ENNReal.toReal_ofNat,← ENNReal.toReal_rpow,← Real.sqrt_eq_rpow,
      Real.sq_sqrt ENNReal.toReal_nonneg]
  rfl

/-- The energy Bessel estimate for the action of a bounded operator on
the indicator of a fixed enlargement of the top ball. -/
theorem indicator_energy_bessel (hs : 0 < s) (hC : 0 < C) (hb : 0 < b) (hL : 0 < L)
    (hD : 0 < D) (hM : 0 < M) (d : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ μ : Measure (Point d), ADR par s C μ → Spread μ b →
    ∀ (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ), ‖T‖ ≤ M →
    ∀ z ∈ μ.support, ∀ R : ℝ, 0 < R →
    ∀ (I : Finset ℤ) (J : ℤ → Finset (Point d)) (g : ℤ → Point d → Point d → ℝ)
      (hg : ∀ i x, MemLp (g i x) 2 μ),
      (∀ i ∈ I, Below par μ (dyadicRadius i)) →
      (∀ i ∈ I, (↑(J i) : Set (Point d)).Pairwise (fun y z => dyadicRadius i ≤ gauge (par y z))) →
      (∀ i ∈ I, ∀ x ∈ J i, x ∈ μ.support ∧ EnergyTest μ s L i x (g i x) (hg i x)) →
      ∀ h : MemLp ((ball par z (D*R)).indicator fun _ => (1:ℝ)) 2 μ,
      (∑ i ∈ I, ∑ x ∈ J i, ⟪T (h.toLp _), (hg i x).toLp (g i x)⟫^2) ≤ K * R^s := by
  obtain ⟨A,hA,ha⟩ := par_homogeneous.upper_growth (d := d) hs.le hC
  obtain ⟨K,hK,h⟩ := energy_bessel hs hC hb hL d
  refine ⟨K * M^2 * A * D^s,by positivity,?_⟩
  intro μ hμ hsp T ht z hz R hr I J g hg hd hsep htest hf
  have hball : MeasurableSet (ball par z (D*R)) := measurableSet_annulus measurableSet_Iio _
  have hbound := ENNReal.toReal_mono ENNReal.ofReal_ne_top (ha μ hμ z hz _ (mul_pos hD hr))
  rw [ENNReal.toReal_ofReal (by positivity), Real.mul_rpow hD.le hr.le] at hbound
  have hT := (T.le_opNorm (hf.toLp _)).trans
    (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hT 2
  rw [mul_pow,indicator_test_norm hball hf] at hsq
  refine (h μ hμ hsp I J g hg hd hsep htest _).trans ?_
  refine (mul_le_mul_of_nonneg_left (hsq.trans (mul_le_mul_of_nonneg_left hbound
    (sq_nonneg _))) hK.le).trans_eq ?_
  ring

end Parabolic
