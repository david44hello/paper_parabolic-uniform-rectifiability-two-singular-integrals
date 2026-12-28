-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.AlphaRadius
public import Parabolic.OddSelected
public import Parabolic.BetaControl

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d k : ℕ} {s C M : ℝ}

/-- The minimizing plane can be taken in the subgroup. At each support
point the intrinsic alpha error is at most ten times the lifted error,
so no measurability of the alpha infimum is needed. -/
theorem alpha_dyadic (hc : Inputs.CaoBestOn d k (range (lifted (d := d))))
    (hk : k < d) (hs : s = (k : ℝ) + 2) (hC : 0 < C) (hM : 0 < M) :
    ∃ L A : ℝ, 1000 ≤ L ∧ 0 < A ∧
      ∀ μ : Measure (Point d), ADR par s C μ → Square par μ s k M →
      ∀ p ∈ μ.support, ∀ R : ℝ, 0 < R → Below par μ (R / 2) →
      ∀ I : Finset ℤ, (∀ i ∈ I, dyadicRadius i ≤ R ∧ Below par μ (L * dyadicRadius i)) →
        (∑ i ∈ I, ∫⁻ q in ball par p R, (alphaError μ k s q (dyadicRadius i) 100) ^ 2 ∂μ) ≤
          ENNReal.ofReal (A * R ^ s) := by
  obtain ⟨L, A, hL, hA, hfit⟩ := hc (by omega) (by omega) C M hC hM
  rw [← hs] at hfit
  have hL₀ : 0 < L := by linarith
  have hA₀ : 0 < A := by linarith
  refine ⟨10 * L, 100 * A, by linarith, by positivity, ?_⟩
  intro μ hμ hsq p hp R hR hdiam I hI
  obtain ⟨E, hE, henergy⟩ := hfit (lifted μ) (mem_range_self μ) hμ.lifted hsq.lifted
  have hmem (x : Point d) (hx : x ∈ μ.support) : subgroup d x ∈ (lifted μ).support := by
    rw [support_lifted]
    exact mem_image_of_mem _ hx
  have hd (i : ℤ) (hi : i ∈ I) : Below (groupDiff d) (lifted μ) (10 * L * dyadicRadius i) :=
    (below_lifted μ _).mpr (hI i hi).2
  have hcost := henergy (subgroup d p) (hmem p hp) R hR ((below_lifted μ _).mpr hdiam)
    I (fun i hi => ⟨(hI i hi).1, hd i hi⟩)
  simp_rw [subgroup_lintegral] at hcost
  have hsub : ball par p R ⊆ ball par p (3 * R) :=
    fun q hq => (show gauge (par p q) < R from hq).trans (by linarith)
  rw [mul_assoc, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 100)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hcost zero_le)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans ?_ (lintegral_mono_set hsub)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae (Measure.support_mem_ae (μ := μ))] with q hq
  obtain ⟨hnn, hmin⟩ := hE i (hd i hi) _ (hmem q hq)
  obtain ⟨a, P, hP⟩ := Odd.exists_lifted_minimizer hμ hk.le q (mul_pos hL₀ (dyadic_pos i))
  obtain ⟨c, hF⟩ := hmin _ _ hP
  have h := (Odd.fits_of_lifted hF hnn (dyadic_pos i)).alphaError_le
    (mul_nonneg (by norm_num) hnn)
  refine (pow_le_pow_left₀ zero_le h 2).trans_eq ?_
  rw [← ENNReal.ofReal_pow (mul_nonneg (by norm_num) hnn), mul_pow,
    ENNReal.ofReal_mul (sq_nonneg _)]
  norm_num

/-- If 2L < 2ⁿ, the window R/(2L) < r ≤ R contains at most n dyadic radii. -/
private theorem alpha_coarse_card {L R : ℝ} {n : ℕ} {I : Finset ℤ}
    (hn : 2 * L < (2 : ℝ) ^ n)
    (hi : ∀ i ∈ I, dyadicRadius i ≤ R ∧ R / 2 < L * dyadicRadius i) :
    I.card ≤ n := by
  obtain hI | hI := I.eq_empty_or_nonempty
  · simp [hI]
  let j := I.min' hI
  have hj : j ∈ I := I.min'_mem hI
  have hsub : I ⊆ Finset.Ico j (j + n) := by
    intro i h
    have hpow : dyadicRadius j < (2 : ℝ) ^ ((n : ℤ) + -i) := by
      rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_natCast]
      refine (hi j hj).1.trans_lt (lt_trans ?_ (mul_lt_mul_of_pos_right hn (dyadic_pos i)))
      change R < 2 * L * dyadicRadius i
      linarith only [(hi i h).2]
    have hji : -j < (n : ℤ) + -i :=
      (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hpow
    exact Finset.mem_Ico.mpr ⟨I.min'_le i h, by omega⟩
  refine (Finset.card_le_card hsub).trans ?_
  rw [Int.card_Ico]
  omega

/-- The uniform zero-density bound absorbs every dyadic radius omitted
by the diameter cutoff, with the same outer ball as in alpha_dyadic. -/
theorem alpha_dyadic_all (hc : Inputs.CaoBestOn d k (range (lifted (d := d))))
    (hk : k < d) (hs : s = (k : ℝ) + 2) (hC : 0 < C) (hM : 0 < M) :
    ∃ D : ℝ, 0 < D ∧
      ∀ μ : Measure (Point d), ADR par s C μ → Square par μ s k M →
      ∀ p ∈ μ.support, ∀ R : ℝ, 0 < R → Below par μ (R / 2) →
      ∀ I : Finset ℤ, (∀ i ∈ I, dyadicRadius i ≤ R) →
        (∑ i ∈ I, ∫⁻ q in ball par p R, (alphaError μ k s q (dyadicRadius i) 100) ^ 2 ∂μ) ≤
          ENNReal.ofReal (D * R ^ s) := by
  classical
  obtain ⟨L, A, _, hA, hbound⟩ := alpha_dyadic hc hk hs hC hM
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * L) (by norm_num : (1 : ℝ) < 2)
  have hs' : 0 < s := by rw [hs]; positivity
  obtain ⟨G, hG, hg⟩ := par_upper_growth_all_centers d hs' hC
  obtain ⟨T, hT, ht⟩ := alphaError_uniform hk.le s hG (by norm_num : (0 : ℝ) < 100)
  refine ⟨A + (n : ℝ) * (T ^ 2 * G), by positivity, ?_⟩
  intro μ hμ hsq p hp R hR hdiam I hI
  let f := fun i => ∫⁻ q in ball par p R, (alphaError μ k s q (dyadicRadius i) 100) ^ 2 ∂μ
  let fine := fun i => Below par μ (L * dyadicRadius i)
  let J := I.filter fun i => ¬fine i
  have hfine : (∑ i ∈ I.filter fine, f i) ≤ ENNReal.ofReal (A * R ^ s) := by
    refine hbound μ hμ hsq p hp R hR hdiam _ ?_
    intro i hi
    obtain ⟨hi, hi'⟩ := Finset.mem_filter.mp hi
    exact ⟨hI i hi, hi'⟩
  have hcard : J.card ≤ n := by
    apply alpha_coarse_card (R := R) hn
    intro i hi
    obtain ⟨hi, hi'⟩ := Finset.mem_filter.mp hi
    exact ⟨hI i hi, lt_of_not_ge fun h => hi' (hdiam.mono h)⟩
  have hsingle (i : ℤ) : f i ≤ ENNReal.ofReal (T ^ 2 * G * R ^ s) := by
    calc
      _ ≤ ∫⁻ _q in ball par p R, (ENNReal.ofReal T) ^ 2 ∂μ :=
        lintegral_mono fun q => pow_le_pow_left₀ zero_le (ht μ (hg μ hμ) q _ (dyadic_pos i)) 2
      _ ≤ (ENNReal.ofReal T) ^ 2 * ENNReal.ofReal (G * R ^ s) := by
        rw [setLIntegral_const]
        exact mul_le_mul_of_nonneg_left (hg μ hμ p R hR) zero_le
      _ = _ := by
        rw [← ENNReal.ofReal_pow hT.le, ← ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
  have hcoarse : (∑ i ∈ J, f i) ≤ ENNReal.ofReal ((n : ℝ) * (T ^ 2 * G) * R ^ s) := by
    calc
      _ ≤ ∑ _i ∈ J, ENNReal.ofReal (T ^ 2 * G * R ^ s) := Finset.sum_le_sum fun i _ => hsingle i
      _ ≤ (n : ℝ≥0∞) * ENNReal.ofReal (T ^ 2 * G * R ^ s) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) zero_le
      _ = _ := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n), ← mul_assoc]
  change (∑ i ∈ I, f i) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not I fine, add_mul,
    ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add hfine hcoarse

/-- The full series over all dyadic radii at most R. -/
theorem alpha_dyadic_tsum (hc : Inputs.CaoBestOn d k (range (lifted (d := d))))
    (hk : k < d) (hs : s = (k : ℝ) + 2) (hC : 0 < C) (hM : 0 < M) :
    ∃ D : ℝ, 0 < D ∧
      ∀ μ : Measure (Point d), ADR par s C μ → Square par μ s k M →
      ∀ p ∈ μ.support, ∀ R : ℝ, 0 < R → Below par μ (R / 2) →
        (∑' i : {j : ℤ // dyadicRadius j ≤ R},
          ∫⁻ q in ball par p R, (alphaError μ k s q (dyadicRadius i.1) 100) ^ 2 ∂μ) ≤
          ENNReal.ofReal (D * R ^ s) := by
  obtain ⟨D, hD, hbound⟩ := alpha_dyadic_all hc hk hs hC hM
  refine ⟨D, hD, ?_⟩
  intro μ hμ hsq p hp R hR hdiam
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun I => ?_
  have h := hbound μ hμ hsq p hp R hR hdiam (I.image Subtype.val) (by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact j.property)
  rw [Finset.sum_image Subtype.val_injective.injOn] at h
  exact h

end Parabolic
