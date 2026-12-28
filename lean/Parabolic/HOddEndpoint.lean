-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddGeometric
public import Parabolic.OddResponse
public import Parabolic.OddSharp
public import Parabolic.Growth
public import Parabolic.HOddBase

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Parabolic.Odd.Heis

variable {n : ℕ} {s C B : ℝ}

theorem measurable_conv (μ : Measure (Point (n+n))) [IsLocallyFiniteMeasure μ]
    {K : Point (n+n) → ℝ} (hK : Continuous K) : Measurable (conv μ K) := by
  have hm : StronglyMeasurable (fun p => ∫ q, K ((groupDiff n) p q) ∂μ) :=
    (hK.measurable.comp (continuous_uncurry_groupDiff n).measurable).stronglyMeasurable.integral_prod_right'
  exact hm.measurable

private theorem endpoint_half_bound {μ : Measure (Point (n+n))} {p : Point (n+n)}
    {A r : ℝ} {G : Point (n+n) → ℝ} (hA : 0 < A) (hB : 0 < B) (hr : 0 < r)
    (hm : μ (ball (groupDiff n) p (2 * r)) ≤ ENNReal.ofReal (A * (2 * r) ^ s))
    (hG : SmoothBlock (2 * B) G) (hz : ∀ z, 2 ≤ gauge z → G z = 0) :
    |∫ q, 1 / 2 * dilated s r G ((groupDiff n) p q) ∂μ| ≤ B * A * (2 : ℝ) ^ s := by
  have hout (q : Point (n+n)) (hq : q ∉ ball (groupDiff n) p (2 * r)) :
      1 / 2 * dilated s r G ((groupDiff n) p q) = 0 := by
    have hfar : 2 ≤ gauge (scale r⁻¹ ((groupDiff n) p q)) := by
      rw [gauge_scale (inv_pos.mpr hr), le_inv_mul_iff₀ hr, mul_comm r]
      exact le_of_not_gt hq
    rw [dilated, hz _ hfar, mul_zero, mul_zero]
  have hsize (q : Point (n+n)) :
      ‖1 / 2 * dilated s r G ((groupDiff n) p q)‖ ≤ B * r ^ (-s) := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      dilated, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr (-s))]
    calc
      _ ≤ 1 / 2 * (r ^ (-s) * (2 * B)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hG.bound _) (Real.rpow_nonneg hr.le _))
          (by norm_num)
      _ = _ := by ring
  have hmass : μ.real (ball (groupDiff n) p (2 * r)) ≤ A * (2 * r) ^ s :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hm
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout, ← Real.norm_eq_abs]
  calc
    _ ≤ B * r ^ (-s) * μ.real (ball (groupDiff n) p (2 * r)) :=
      norm_setIntegral_le_of_norm_le_const (hm.trans_lt ENNReal.ofReal_lt_top)
        (fun q _ => hsize q)
    _ ≤ B * r ^ (-s) * (A * (2 * r) ^ s) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = B * A * (2 : ℝ) ^ s * (r ^ (-s) * r ^ s) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le]
      ring
    _ = _ := by rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, mul_one]

private theorem endpoint_shift_bound {μ : Measure (Point (n+n))} [IsLocallyFiniteMeasure μ]
    {p : Point (n+n)} {A r u : ℝ} {I : Finset ℤ} {H G : ℤ → Point (n+n) → ℝ}
    (hA : 0 < A) (hB : 0 < B)
    (hg : ∀ R : ℝ, 0 < R → μ (ball (groupDiff n) p R) ≤ ENNReal.ofReal (A * R ^ s))
    (t : ℝ) (hu : 0 < u) (hr : 0 < r) (j : ℤ)
    (hH : ∀ i ∈ I, SmoothBlock B (H i))
    (hzH : ∀ i ∈ I, ∀ z, 2 ≤ gauge z → H i z = 0)
    (hG : ∀ i, SmoothBlock (2 * B) (G i))
    (hzG : ∀ i z, 2 ≤ gauge z → G i z = 0)
    (he : ∀ z, blockSum s I H z =
      blockSum s I (fun i => cancel t u (G i)) z + 1 / 2 * dilated s r (G j) z) :
    |(∑ i ∈ I, conv μ (dilated s (dyadicRadius i) (H i)) p) -
      (∑ i ∈ I, conv μ (dilated s (dyadicRadius i) (cancel t u (G i))) p)| ≤
        B * A * (2 : ℝ) ^ s := by
  have hp := group_right_closed p
  have hint {K : Point (n+n) → ℝ} (hc : Continuous K) (hk : HasCompactSupport K) (i : ℤ) :
      Integrable (fun q => dilated s (dyadicRadius i) K ((groupDiff n) p q)) μ :=
    ((continuous_dilated s (dyadicRadius i) hc).comp hp.continuous).integrable_of_hasCompactSupport
      ((compact_dilated s (dyadic_pos i) hk).comp_isClosedEmbedding hp)
  have hi (i : ℤ) (hi : i ∈ I) :
      Integrable (fun q => dilated s (dyadicRadius i) (H i) ((groupDiff n) p q)) μ :=
    hint (hH i hi).smooth.continuous (compact_of_gauge_support (hzH i hi)) i
  have hf (i : ℤ) (_hi : i ∈ I) :
      Integrable (fun q => dilated s (dyadicRadius i) (cancel t u (G i)) ((groupDiff n) p q)) μ :=
    hint ((hG i).cancel t hu).smooth.continuous
      (compact_cancel t hu (compact_of_gauge_support (hzG i))) i
  have hdiff :
      (∑ i ∈ I, conv μ (dilated s (dyadicRadius i) (H i)) p) -
        (∑ i ∈ I, conv μ (dilated s (dyadicRadius i) (cancel t u (G i))) p) =
      ∫ q, 1 / 2 * dilated s r (G j) ((groupDiff n) p q) ∂μ := by
    unfold conv
    rw [← integral_finsetSum I hi, ← integral_finsetSum I hf,
      ← integral_sub (integrable_finsetSum I hi) (integrable_finsetSum I hf)]
    apply integral_congr_ae
    exact Eventually.of_forall fun q => sub_eq_iff_eq_add'.mpr (he ((groupDiff n) p q))
  rw [hdiff]
  exact endpoint_half_bound hA hB hr (hg _ (by positivity)) (hG j) (hzG j)

theorem shift_endpoint (n : ℕ) (hs : 0 < s) (hC : 0 < C) (hB : 0 < B) :
    ∃ T : ℝ, 0 < T ∧
      ∀ μ : Measure (Point (n+n)), ADR (groupDiff n) s C μ →
      ∀ a b : ℤ, a < b → ∀ H : ℤ → Point (n+n) → ℝ,
        (∀ i ∈ Finset.Ico a b, SmoothBlock B (H i) ∧ spatialOdd (H i) ∧
          ∀ z, gauge z ≤ 1 / 2 ∨ 2 ≤ gauge z → H i z = 0) →
        ((∀ i ∈ Finset.Ico a b, ∀ z, H i (-z) = -H i z) ∨
         (∀ i ∈ Finset.Ico a b, ∀ z, H i (-z) = H i z)) →
        ∃ F : ℤ → Point (n+n) → ℝ,
          (((∀ i ∈ Finset.Ico a b, ∀ z, H i (-z) = -H i z) ∧
            F = (fun i => cancel s 2 (antiMix (Finset.Ico a b) H i))) ∨
           ((∀ i ∈ Finset.Ico a b, ∀ z, H i (-z) = H i z) ∧
            F = (fun i => cancel (s + 2) (1 / 2) (symmMix (Finset.Ico a b) H i)))) ∧
          ∀ p ∈ μ.support,
            |(∑ i ∈ Finset.Ico a b, conv μ (dilated s (dyadicRadius i) (H i)) p) -
             (∑ i ∈ Finset.Ico a b, conv μ (dilated s (dyadicRadius i) (F i)) p)| ≤ T := by
  obtain ⟨A, hA, hg⟩ := (group_homogeneous n).upper_growth hs.le hC
  refine ⟨B * A * (2 : ℝ) ^ s, by positivity, ?_⟩
  intro μ hμ a b hab H hH hpar
  have : μ.Regular := hμ.regular
  have hb (i : ℤ) (hi : i ∈ Finset.Ico a b) : SmoothBlock B (H i) :=
    (hH i hi).1
  have hz (i : ℤ) (hi : i ∈ Finset.Ico a b) (z : Point (n+n)) (hz : 2 ≤ gauge z) :
      H i z = 0 :=
    (hH i hi).2.2 z (.inr hz)
  rcases hpar with hodd | heven
  · refine ⟨fun i => cancel s 2 (antiMix (Finset.Ico a b) H i),
      Or.inl ⟨hodd, rfl⟩, ?_⟩
    intro p hp
    exact endpoint_shift_bound (G := antiMix (Finset.Ico a b) H)
      hA hB (hg μ hμ p hp) s (by norm_num : (0 : ℝ) < 2) (dyadic_pos b) (b - 1)
      hb hz (antiMix_block hB.le hb)
      (fun i z h => antiMix_zero (I := Finset.Ico a b) (H := H) (z := z)
        (fun k hk => hz k hk z h) i)
      (anti_shift s hab H)
  · refine ⟨fun i => cancel (s + 2) (1 / 2) (symmMix (Finset.Ico a b) H i),
      Or.inr ⟨heven, rfl⟩, ?_⟩
    intro p hp
    exact endpoint_shift_bound (G := symmMix (Finset.Ico a b) H)
      hA hB (hg μ hμ p hp) (s + 2) (by norm_num : (0 : ℝ) < 1 / 2)
      (dyadic_pos (a - 1)) a hb hz (symmMix_block hB.le hb)
      (fun i z h => symmMix_zero (I := Finset.Ico a b) (H := H) (z := z)
        (fun k hk => hz k hk z h) i)
      (symm_shift s hab H)

end Parabolic.Odd.Heis
