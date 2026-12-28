-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeightTail

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d : ℕ} {s A G δ R : ℝ} {μ : Measure (Point d)} {v : Point d → ℝ}

namespace HeightWeight

/-- Beyond the cutoff, the radius absorbs the square of the height normalization.
The coarse bound applies on the entire ball, including its inner part. -/
theorem coarse_growth (hδ : 0 < δ)
    (hμ : ∀ R : ℝ, 0 < R → μ (ball par 0 R) ≤ ENNReal.ofReal (G * R^s))
    (hv : ∀ p, |v p| ≤ (1 + gauge p)/δ) (hR : 1 ≤ R) (hfar : (δ⁻¹)^2 ≤ R) :
    (∫⁻ p in ball par 0 R, ENNReal.ofReal ((v p)^2) ∂μ) ≤
      ENNReal.ofReal (4*G * R^(s+3)) := by
  have hr := zero_lt_one.trans_le hR
  calc
    _ ≤ ∫⁻ _p in ball par (0 : Point d) R, ENNReal.ofReal (4 * R^3) ∂μ := by
      refine setLIntegral_mono' (measurableSet_annulus (I := Iio R) measurableSet_Iio 0) ?_
      intro p hp
      have hgp : gauge p < R := by
        change gauge (par 0 p) < R at hp
        rwa [par, zero_sub, gauge_neg] at hp
      have h : |v p| ≤ 2 * R / δ :=
        (hv p).trans (div_le_div_of_nonneg_right (by linarith) hδ.le)
      apply ENNReal.ofReal_le_ofReal
      calc
        _ = |v p|^2 := (sq_abs _).symm
        _ ≤ (2 * R / δ)^2 := pow_le_pow_left₀ (abs_nonneg _) h 2
        _ = (2 * R)^2 * (δ⁻¹)^2 := by rw [div_eq_mul_inv, mul_pow]
        _ ≤ (2 * R)^2 * R := mul_le_mul_of_nonneg_left hfar (sq_nonneg _)
        _ = 4 * R^3 := by ring
    _ ≤ ENNReal.ofReal (4 * R^3) * ENNReal.ofReal (G * R^s) := by
      rw [setLIntegral_const]
      exact mul_le_mul_of_nonneg_left (hμ R hr) zero_le
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_add hr,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact congrArg ENNReal.ofReal (by ring)

/-- A single moment bound above radius one, uniform in δ. -/
theorem uniform_growth (hA : 0 < A) (hδ : 0 < δ)
    (hμ : ∀ R : ℝ, 0 < R → μ (ball par 0 R) ≤ ENNReal.ofReal (G * R^s))
    (hv : ∀ p, |v p| ≤ (1 + gauge p)/δ)
    (hg : ∀ R : ℝ, 1 ≤ R → R ≤ (δ⁻¹)^2 →
      (∫⁻ p in ball par 0 R, ENNReal.ofReal ((v p)^2) ∂μ) ≤
        ENNReal.ofReal (A * R^(s+2+1/2)))
    (hR : 1 ≤ R) :
    (∫⁻ p in ball par 0 R, ENNReal.ofReal ((v p)^2) ∂μ) ≤
      ENNReal.ofReal (max A (4*G) * R^(s+3)) := by
  have hr := zero_lt_one.trans_le hR
  rcases le_total R ((δ⁻¹)^2) with h | h
  · refine (hg R hR h).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_exponent_le hR (by linarith))
      (by positivity) (le_max_of_le_left hA.le)
  · exact (coarse_growth hδ hμ hv hR h).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

/-- Outside radius T the squared weight contributes the power -s-7/2.
Applied to the squared height, the dyadic tail lemma gives a gain of T^(-1/2). -/
theorem tail {D T : ℝ} (hs : 0 < s) (hD : 0 < D)
    (hL : ∀ R : ℝ, 1 ≤ R →
      (∫⁻ p in ball par 0 R, ENNReal.ofReal ((v p)^2) ∂μ) ≤ ENNReal.ofReal (D * R^(s+3)))
    (hT : 1 ≤ T) :
    (∫⁻ p in (ball par 0 T)ᶜ,
      ENNReal.ofReal ((v p * (1+gauge p)^(-(s/2+1+3/4) : ℝ))^2) ∂μ) ≤
      ENNReal.ofReal (D * HeightTail.factor (s+3/2) (-1/2) * T^(-1/2 : ℝ)) := by
  have hL' (R : ℝ) (hR : 1 ≤ R) :
      (∫⁻ p in ball par 0 R, ENNReal.ofReal |(v p)^2| ∂μ) ≤
        ENNReal.ofReal (D * R^(s+3/2+2+(-1/2))) := by
    rw [show s+3/2+2+(-1/2) = s+3 by ring]
    simpa only [abs_pow, sq_abs] using hL R hR
  have ht := HeightTail.tail_le (v := fun p => (v p)^2)
    (show 0 < s+3/2 by positivity) hD (show (-1/2 : ℝ) < 0 by norm_num) hL' hT
  refine le_trans ?_ ht
  have hm : MeasurableSet (ball par (0 : Point d) T) :=
    measurableSet_annulus measurableSet_Iio _
  refine setLIntegral_mono' hm.compl fun p hp => ?_
  have hl : T ≤ gauge p := by
    change ¬ gauge (par 0 p) < T at hp
    rwa [par, zero_sub, gauge_neg, not_lt] at hp
  have hp' := zero_lt_one.trans_le (hT.trans hl)
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity : 0 ≤ 1 + gauge p),
    show -(s/2+1+3/4) * ((2:ℕ) : ℝ) = -(s+3/2)-2 by push_cast; ring,
    abs_of_nonneg (sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hp' (le_add_of_nonneg_left zero_le_one) (by linarith))
    (sq_nonneg _))

end HeightWeight

/-- Uniform global weighted L² bound. The nonnegative integral formulation
requires no measurability of the height and no regularity of the measure. -/
theorem height_weight_bound (d : ℕ) (hs : 0 < s) (hA : 0 < A) (hG : 0 < G) :
    ∃ B : ℝ, 0 < B ∧ ∀ μ : Measure (Point d),
      (∀ R : ℝ, 0 < R → μ (ball par 0 R) ≤ ENNReal.ofReal (G * R^s)) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ v : Point d → ℝ,
      (∀ p, |v p| ≤ (1 + gauge p)/δ) →
      (∀ R : ℝ, 1 ≤ R → R ≤ (δ⁻¹)^2 →
        (∫⁻ p in ball par 0 R, ENNReal.ofReal ((v p)^2) ∂μ) ≤
          ENNReal.ofReal (A * R^(s+2+1/2))) →
      (∫⁻ p, ENNReal.ofReal ((v p * (1+gauge p)^(-(s/2+1+3/4) : ℝ))^2) ∂μ) ≤
        ENNReal.ofReal (B^2) := by
  let D := max A (4*G)
  let K := D * HeightTail.factor (s+3/2) (-1/2)
  have hD : 0 < D := lt_max_of_lt_right (by positivity)
  have hK : 0 < K := mul_pos hD (HeightTail.factor_pos _ (by norm_num))
  refine ⟨Real.sqrt (A+K), by positivity, ?_⟩
  intro μ hμ δ hδ hδ' v hv hg
  have hnear : (∫⁻ p in ball par 0 1,
      ENNReal.ofReal ((v p * (1+gauge p)^(-(s/2+1+3/4) : ℝ))^2) ∂μ) ≤ ENNReal.ofReal A := by
    have h1 := hg 1 le_rfl (one_le_pow₀ ((one_le_inv₀ hδ).mpr hδ'))
    rw [Real.one_rpow, mul_one] at h1
    refine le_trans (lintegral_mono fun p => ?_) h1
    have hp : 1 ≤ 1 + gauge p := le_add_of_nonneg_right (gauge_nonneg _)
    have hw := Real.rpow_le_one_of_one_le_of_nonpos hp
      (show -(s/2+1+3/4) ≤ 0 by linarith)
    rw [mul_pow]
    exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (sq_nonneg _)
      (pow_le_one₀ (Real.rpow_nonneg (zero_le_one.trans hp) _) hw))
  have hfar := HeightWeight.tail hs hD (μ := μ) (v := v)
    (fun _ hR => HeightWeight.uniform_growth hA hδ hμ hv hg hR) (le_refl 1)
  rw [Real.one_rpow, mul_one] at hfar
  have hm : MeasurableSet (ball par (0 : Point d) 1) :=
    measurableSet_annulus measurableSet_Iio _
  rw [← lintegral_add_compl _ hm, Real.sq_sqrt (by positivity), ENNReal.ofReal_add hA.le hK.le]
  exact add_le_add hnear hfar

end Parabolic
