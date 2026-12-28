-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Definitions

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d k : ℕ} {δ : Diff d} {μ : Measure (Point d)} {s M L R : ℝ}

/-- Enlarging a radius by at most two only costs the normalization of the moment. -/
theorem betaSq_le_double_scale (δ : Diff d) (μ : Measure (Point d)) (k : ℕ)
    (hs : 0 < s) (q : Point d) {r t : ℝ} (hr : 0 < r) (hrt : r ≤ t) (ht : t ≤ 2 * r) :
    ENNReal.ofReal ((2 : ℝ) ^ (-s - 2)) * betaSq δ μ s k q r ≤ betaSq δ μ s k q t := by
  have hsub : ball δ q r ⊆ ball δ q t := fun x hx =>
    (show gauge (δ q x) < r from hx).trans_le hrt
  have hpow : (2 : ℝ) ^ (-s - 2) * r ^ (-s - 2) ≤ t ^ (-s - 2) := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le]
    exact Real.rpow_le_rpow_of_nonpos (hr.trans_le hrt) ht (by linarith)
  unfold betaSq
  refine le_iInf fun a => le_iInf fun V => le_iInf fun hV => ?_
  refine le_trans (mul_le_mul_of_nonneg_left
    (iInf_le_of_le a (iInf_le_of_le V (iInf_le _ hV))) zero_le) ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal hpow) (lintegral_mono_set hsub)

/-- An open octave has length r, and the density 1/t on it is at least 1/(2r). -/
theorem betaSq_le_scale_integral (δ : Diff d) (μ : Measure (Point d)) (k : ℕ)
    (hs : 0 < s) (q : Point d) {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal ((2 : ℝ) ^ (-s - 2) / 2) * betaSq δ μ s k q r ≤
      ∫⁻ t in Ioo r (2 * r), betaSq δ μ s k q t / ENNReal.ofReal t := by
  let a := (2 : ℝ) ^ (-s - 2)
  have ha : 0 < a := by unfold a; positivity
  calc
    _ = ∫⁻ _t in Ioo r (2 * r),
        ENNReal.ofReal a * betaSq δ μ s k q r / ENNReal.ofReal (2 * r) := by
      rw [setLIntegral_const, Real.volume_Ioo, show 2 * r - r = r by ring,
        div_eq_mul_inv _ (ENNReal.ofReal (2 * r)),
        ← ENNReal.ofReal_inv_of_pos (by positivity)]
      have he : a / 2 = a * (2 * r)⁻¹ * r := by field_simp
      rw [he, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul ha.le]
      ac_rfl
    _ ≤ _ := by
      refine setLIntegral_mono' measurableSet_Ioo fun t ht => ?_
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' (betaSq_le_double_scale δ μ k hs q hr ht.1.le ht.2.le)
        (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal ht.2.le))

private theorem dyadic_intervals_disjoint (hL : 0 < L) (I : Finset ℤ) :
    Set.PairwiseDisjoint (↑I : Set ℤ)
      (fun i => Ioo (L * (2 : ℝ) ^ (-i)) (2 * (L * (2 : ℝ) ^ (-i)))) := by
  have hsep {i j : ℤ} (hij : i < j) :
      2 * (L * (2 : ℝ) ^ (-j)) ≤ L * (2 : ℝ) ^ (-i) := by
    rw [mul_left_comm, ← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
    exact mul_le_mul_of_nonneg_left
      (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)) hL.le
  intro i _ j _ hij
  apply Ioo_disjoint_Ioo.mpr
  rcases lt_or_gt_of_ne hij with h | h
  · exact (min_le_right _ _).trans ((hsep h).trans (le_max_left _ _))
  · exact (min_le_left _ _).trans ((hsep h).trans (le_max_right _ _))

/-- Superadditivity suffices for the spatial integral, even for nonmeasurable functions. -/
private theorem sum_lintegral_le_lintegral_sum {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (I : Finset ℤ) (f : ℤ → α → ℝ≥0∞) :
    (∑ i ∈ I, ∫⁻ x, f i x ∂ν) ≤ ∫⁻ x, ∑ i ∈ I, f i x ∂ν := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    simp only [Finset.sum_insert hi]
    exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

/-- Pointwise control at a finite set of scales by the continuous square function.
The open intervals are disjoint even at consecutive indices. -/
theorem betaSq_dyadic_le (δ : Diff d) (μ : Measure (Point d)) (k : ℕ)
    (hs : 0 < s) (hL : 0 < L) (q : Point d) (I : Finset ℤ)
    (hI : ∀ i ∈ I, (2 : ℝ) ^ (-i) ≤ R) :
    ENNReal.ofReal ((2 : ℝ) ^ (-s - 2) / 2) *
        (∑ i ∈ I, betaSq δ μ s k q (L * (2 : ℝ) ^ (-i))) ≤
      ∫⁻ t in Ioo (0 : ℝ) (2 * L * R), betaSq δ μ s k q t / ENNReal.ofReal t := by
  let J := fun i : ℤ => Ioo (L * (2 : ℝ) ^ (-i)) (2 * (L * (2 : ℝ) ^ (-i)))
  have hsub : (⋃ i ∈ I, J i) ⊆ Ioo (0 : ℝ) (2 * L * R) := by
    refine iUnion₂_subset fun i hi => Ioo_subset_Ioo (by positivity) ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left (hI i hi) (by positivity)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ I, ∫⁻ t in J i, betaSq δ μ s k q t / ENNReal.ofReal t := by
      apply Finset.sum_le_sum
      intro i _
      exact betaSq_le_scale_integral δ μ k hs q (by positivity)
    _ = ∫⁻ t in ⋃ i ∈ I, J i, betaSq δ μ s k q t / ENNReal.ofReal t :=
      (lintegral_biUnion_finset (dyadic_intervals_disjoint hL I)
        (fun _ _ => measurableSet_Ioo) _).symm
    _ ≤ _ := lintegral_mono_set hsub

/-- The discrete Carleson estimate, with no regularity hypothesis on the measure
or the difference map. The outer ball and the range of radii are enlarged together. -/
theorem Square.dyadic (hSq : Square δ μ s k M) (hs : 0 < s) (hL : 1 ≤ L)
    (p : Point d) (hp : p ∈ μ.support) (R : ℝ) (hR : 0 < R) (I : Finset ℤ)
    (hI : ∀ i ∈ I, (2 : ℝ) ^ (-i) ≤ R) :
    (∑ i ∈ I, ∫⁻ q in ball δ p R, betaSq δ μ s k q (L * (2 : ℝ) ^ (-i)) ∂μ) ≤
      ENNReal.ofReal ((2 ^ (s + 3) * M * (2 * L) ^ s) * R ^ s) := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hsub : ball δ p R ⊆ ball δ p (2 * L * R) := by
    have hle : R ≤ 2 * L * R := le_mul_of_one_le_left hR.le (by linarith)
    intro x hx
    exact (show gauge (δ p x) < R from hx).trans_le hle
  let c : ℝ := (2 : ℝ) ^ (-s - 2) / 2
  have hc : 0 < c := by unfold c; positivity
  have hcancel : c * 2 ^ (s + 3) = 1 := by
    unfold c
    rw [div_mul_eq_mul_div, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show -s - 2 + (s + 3) = 1 by ring, Real.rpow_one]
    norm_num
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hc).ne'
    ENNReal.ofReal_ne_top).mp
  calc
    _ ≤ ENNReal.ofReal c * ∫⁻ q in ball δ p R,
        ∑ i ∈ I, betaSq δ μ s k q (L * (2 : ℝ) ^ (-i)) ∂μ :=
      mul_le_mul_of_nonneg_left (sum_lintegral_le_lintegral_sum (μ.restrict (ball δ p R)) I
        (fun i q => betaSq δ μ s k q (L * (2 : ℝ) ^ (-i)))) zero_le
    _ ≤ ∫⁻ q in ball δ p R, ENNReal.ofReal c *
        (∑ i ∈ I, betaSq δ μ s k q (L * (2 : ℝ) ^ (-i))) ∂μ :=
      lintegral_const_mul_le _ _
    _ ≤ ∫⁻ q in ball δ p R, (∫⁻ t in Ioo (0 : ℝ) (2 * L * R),
          betaSq δ μ s k q t / ENNReal.ofReal t) ∂μ :=
      lintegral_mono fun q => betaSq_dyadic_le δ μ k hs hLp q I hI
    _ ≤ ENNReal.ofReal (M * (2 * L * R) ^ s) :=
      (lintegral_mono_set hsub).trans (hSq p hp _ (by positivity))
    _ = _ := by
      rw [← ENNReal.ofReal_mul hc.le, Real.mul_rpow (by positivity : 0 ≤ 2 * L) hR.le,
        ← mul_assoc c, ← mul_assoc c, ← mul_assoc c, hcancel, one_mul, mul_assoc]

/-- A single positive constant works in all ambient and plane dimensions and for
all measures and difference maps satisfying the continuous square estimate. -/
theorem exists_dyadic_square_bound (hs : 0 < s) (hM : 0 < M) (hL : 1 ≤ L) :
    ∃ B : ℝ, 0 < B ∧ ∀ {d k : ℕ} {δ : Diff d} {μ : Measure (Point d)}, Square δ μ s k M →
      ∀ p ∈ μ.support, ∀ R : ℝ, 0 < R → ∀ I : Finset ℤ,
        (∀ i ∈ I, (2 : ℝ) ^ (-i) ≤ R) →
        (∑ i ∈ I, ∫⁻ q in ball δ p R, betaSq δ μ s k q (L * (2 : ℝ) ^ (-i)) ∂μ) ≤
          ENNReal.ofReal (B * R ^ s) := by
  have hLp : 0 < L := zero_lt_one.trans_le hL
  refine ⟨2 ^ (s + 3) * M * (2 * L) ^ s, by positivity, ?_⟩
  intro d k δ μ hSq p hp R hR I hI
  exact hSq.dyadic hs hL p hp R hR I hI

end Parabolic
