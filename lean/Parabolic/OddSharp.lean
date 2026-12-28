-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddBlockSum
public import Parabolic.OddRaw
public import Parabolic.OddTOne
public import Parabolic.Sharp

@[expose] public section
open MeasureTheory
noncomputable section
namespace Parabolic.Odd

/-- Uniform operator bounds for annular profiles with one common inversion parity.
Only the profiles indexed by the interval are constrained. -/
def IntervalBounds (d k : ℕ) (s C M : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ N : ℝ, 0 < N ∧
    ∀ μ : Measure (Point d), ADR par s C μ → Square par μ s k M →
    ∀ (a b : ℤ) (H : ℤ → Point d → ℝ),
      (∀ i ∈ Finset.Ico a b, SmoothBlock A (H i) ∧ spatialOdd (H i) ∧
        ∀ z, gauge z ≤ 1 / 2 ∨ 2 ≤ gauge z → H i z = 0) →
      ((∀ i ∈ Finset.Ico a b, ∀ z, H i (-z) = -H i z) ∨
       (∀ i ∈ Finset.Ico a b, ∀ z, H i (-z) = H i z)) →
      OpBound par μ (blockSum s (Finset.Ico a b) H) N

variable {d k : ℕ} {s C M A : ℝ} {K : Point d → ℝ}

theorem blockSum_anti_add_symm (s : ℝ) (J : Finset ℤ) (H : ℤ → Point d → ℝ) :
    blockSum s J (fun i => anti (H i)) + blockSum s J (fun i => symm (H i)) =
      blockSum s J H := by
  funext z
  simp only [Pi.add_apply, blockSum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [dilated, dilated, dilated, anti, symm]
  ring

/-- Splitting every profile in the interval costs at most twice the common bound. -/
theorem IntervalBounds.remove_parity (h : IntervalBounds d k s C M) (hA : 0 < A) :
    ∃ N : ℝ, 0 < N ∧ ∀ μ : Measure (Point d), ADR par s C μ → Square par μ s k M →
      ∀ (a b : ℤ) (H : ℤ → Point d → ℝ),
        (∀ i ∈ Finset.Ico a b, SmoothBlock A (H i) ∧ spatialOdd (H i) ∧
          ∀ z, gauge z ≤ 1 / 2 ∨ 2 ≤ gauge z → H i z = 0) →
        OpBound par μ (blockSum s (Finset.Ico a b) H) N := by
  obtain ⟨N, hN, hop⟩ := h A hA
  refine ⟨N + N, add_pos hN hN, ?_⟩
  intro μ hμ hsq a b H hH
  have hzero (i : ℤ) (hi : i ∈ Finset.Ico a b) (z : Point d)
      (hz : gauge z ≤ 1 / 2 ∨ 2 ≤ gauge z) : H i z = 0 ∧ H i (-z) = 0 :=
    ⟨(hH i hi).2.2 _ hz, (hH i hi).2.2 _ (by rwa [gauge_neg])⟩
  have ha := hop μ hμ hsq a b (fun i => anti (H i)) (by
    intro i hi
    refine ⟨(hH i hi).1.anti, (hH i hi).2.1.anti, ?_⟩
    intro z hz
    obtain ⟨hz₁, hz₂⟩ := hzero i hi z hz
    rw [anti, hz₁, hz₂, sub_zero, zero_div])
    (Or.inl fun i _ => anti_neg (H i))
  have hb := hop μ hμ hsq a b (fun i => symm (H i)) (by
    intro i hi
    refine ⟨(hH i hi).1.symm, (hH i hi).2.1.symm, ?_⟩
    intro z hz
    obtain ⟨hz₁, hz₂⟩ := hzero i hi z hz
    rw [symm, hz₁, hz₂, add_zero, zero_div])
    (Or.inr fun i _ => symm_neg (H i))
  rw [← blockSum_anti_add_symm]
  exact ha.add hb hN.le hN.le

/-- A smooth lower cutoff at the dyadic radius indexed by i. -/
def rawLower (K : Point d → ℝ) (i : ℤ) (z : Point d) : ℝ :=
  χ ((dyadicRadius i)⁻¹ * gauge z) * K z

theorem dilated_raw (s : ℝ) (K : Point d → ℝ) (i : ℤ) :
    dilated s (dyadicRadius i) (raw s (dyadicRadius i) K) =
      rawLower K (i + 1) - rawLower K i := by
  have hr := dyadic_pos i
  have he : (dyadicRadius (i + 1))⁻¹ = 2 * (dyadicRadius i)⁻¹ := by
    rw [dyadicRadius, dyadicRadius, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      zpow_neg_one, mul_inv_rev, inv_inv]
  have hp : dyadicRadius i ^ (-s) * dyadicRadius i ^ s = 1 := by
    rw [← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero]
  funext z
  rw [dilated, raw, scale_scale_inv hr, shellCut, gauge_scale (inv_pos.mpr hr),
    Pi.sub_apply, rawLower, rawLower, he, mul_assoc (2 : ℝ),
    mul_left_comm _ _ (_ * K z), ← mul_assoc (dyadicRadius i ^ (-s)), hp, one_mul, sub_mul]

theorem blockSum_raw (s : ℝ) (K : Point d → ℝ) {a b : ℤ} (hab : a ≤ b) :
    blockSum s (Finset.Ico a b) (fun i => raw s (dyadicRadius i) K) =
      rawLower K b - rawLower K a := by
  funext z
  simp only [blockSum, dilated_raw, Pi.sub_apply]
  induction b, hab using Int.leInduction with
  | base => simp
  | succ b hb ih =>
    have he : Finset.Ico a (b + 1) = insert b (Finset.Ico a b) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [he, Finset.sum_insert (by simp), ih]
    ring

private theorem size_of_standard (hK : Inputs.StandardKernel par s A K)
    (z : Point d) (hz : z ≠ 0) : |K z| ≤ A * gauge z ^ (-s) := by
  have hg : 0 < gauge z :=
    (gauge_nonneg z).lt_of_ne (Ne.symm (mt (gauge_eq_zero_iff z).mp hz))
  have h := hK.2 z 0 z (by simpa [par] using hg)
    (by simp only [par, sub_self, gauge_zero, sub_zero]; positivity)
  simpa only [par, sub_zero, Real.norm_eq_abs] using h.1

theorem rawLower_cut (hs : 0 < s) (hA : 0 < A) (hK : Inputs.StandardKernel par s A K)
    (i : ℤ) : LowerCut s A (dyadicRadius i) K (rawLower K i) := by
  have hr := dyadic_pos i
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (contDiff_χ.continuous.measurable.comp
      (measurable_const.mul measurable_gauge)).mul hK.1
  · intro z hz
    have hu : (dyadicRadius i)⁻¹ * gauge z ≤ 1 := by
      rwa [inv_mul_le_iff₀ hr, mul_one]
    rw [rawLower, χ_eq_zero hu, zero_mul]
  · intro z hz
    have hu : 2 ≤ (dyadicRadius i)⁻¹ * gauge z := by
      rwa [le_inv_mul_iff₀ hr, mul_comm (dyadicRadius i)]
    rw [rawLower, χ_eq_one hu, one_mul]
  · intro z hz _
    have hne : z ≠ 0 := fun he => (hr.trans hz).ne' (by rw [he, gauge_zero])
    rw [rawLower, abs_mul, abs_of_nonneg (χ_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (χ_le_one _)).trans
      ((size_of_standard hK z hne).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hr hz.le (neg_nonpos.mpr hs.le)) hA.le))

/-- Uniform sharp annular bounds for the whole odd class. The dyadic
comparison rounds both endpoints, including the case when they coincide. -/
theorem IntervalBounds.annular (h : IntervalBounds d k s C M) (hs : 0 < s)
    (hC : 0 < C) (B : ℕ → ℝ) :
    ∃ N : ℝ, 0 < N ∧ ∀ μ : Measure (Point d), ADR par s C μ → Square par μ s k M →
      ∀ K : Point d → ℝ, OddClass s B K → Annular par μ K N := by
  obtain ⟨A, hA, hraw⟩ := raw_bounds d s B
  obtain ⟨P, hP, hop⟩ := h.remove_parity hA
  obtain ⟨D, hD, hstd⟩ := standardKernel d s B
  obtain ⟨N, hN, hsharp⟩ := (par_homogeneous (d := d)).annular_of_dyadic
    gauge_par_comm hs hC D P
  refine ⟨N, hN, ?_⟩
  intro μ hμ hsq K hK
  have hk := hstd K hK
  apply hsharp μ hμ K hk.1 (size_of_standard hk) (rawLower K) (rawLower_cut hs hD hk)
  intro a b hab
  rw [← blockSum_raw s K hab.le]
  exact hop μ hμ hsq a b _ (fun i _ => hraw K hK _ (dyadic_pos i))

end Parabolic.Odd
