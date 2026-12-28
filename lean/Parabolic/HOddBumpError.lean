-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.BumpSum
public import Parabolic.Recenter
public import Parabolic.Growth
public import Parabolic.Sharp
public import Parabolic.HOddDimension

@[expose] public section
open MeasureTheory Set
open scoped ENNReal Classical
noncomputable section
namespace Parabolic.Odd.Heis

variable {s C D A : ℝ}

theorem bump_error (n : ℕ) (hs : 0 < s) (hC : 0 < C) (hD : 0 < D)
    (hA : 0 < A) (N : ℕ) :
    ∃ T : ℝ, 0 < T ∧
      ∀ μ : Measure (Point (n+n)), ADR (groupDiff n) s C μ →
      ∀ p ∈ μ.support, ∀ R : ℝ, 0 < R →
      ∀ (I : Finset ℤ) (J : ℤ → Finset (Point (n+n))),
        (∀ i ∈ I, ∀ x, ((J i).filter
          (fun U => x ∈ closedBall (groupDiff n) U (10 * dyadicRadius i))).card ≤ N) →
      ∀ e : ℤ → Point (n+n) → ℝ,
        (∑ i ∈ I, ∑ U ∈ J i, dyadicRadius i ^ s * (e i U) ^ 2) ≤ A * R ^ s →
      ∀ f : ℤ → Point (n+n) → Point (n+n) → ℝ,
        (∀ i ∈ I, ∀ U ∈ J i, ∃ g : Point (n+n) → ℝ,
          CenteredBump (groupDiff n) μ U (dyadicRadius i) (D * e i U) g ∧
          μ.real (Function.support g) ≤ D * dyadicRadius i ^ s ∧
          Integrable (fun x => f i U x - g x) μ ∧
          (∫ x, |f i U x - g x| ∂μ) ≤ D * dyadicRadius i ^ s * (e i U) ^ 2) →
        Integrable (fun x => ∑ i ∈ I, ∑ U ∈ J i, f i U x) μ ∧
        (∫ x in ball (groupDiff n) p (R / 16), |∑ i ∈ I, ∑ U ∈ J i, f i U x| ∂μ) ≤
          T * R ^ s := by
  obtain ⟨M, hM, hupper⟩ := (group_homogeneous n).upper_growth hs.le hC
  let K := 16 * (N : ℝ) * D ^ 3 * A
  refine ⟨Real.sqrt (K * M) + D * A, by positivity, ?_⟩
  intro μ hμ p hp R hR I J hover e henergy f hf
  choose! g hg hmass hint herr using hf
  let a := fun i U => D * e i U
  let G := fun x => ∑ i ∈ I, ∑ U ∈ J i, g i U x
  let P := fun x => ∑ i ∈ I, ∑ U ∈ J i, |f i U x - g i U x|
  let B := ball (groupDiff n) p (R / 16)
  have hfi (i) (hi : i ∈ I) (U) (hU : U ∈ J i) : Integrable (f i U) μ := by
    have h : Integrable (fun x => (f i U x - g i U x) + g i U x) μ :=
      (hint i hi U hU).add (hg i hi U hU).integrable
    simpa only [sub_add_cancel] using h
  have hF : Integrable (fun x => ∑ i ∈ I, ∑ U ∈ J i, f i U x) μ :=
    integrable_finsetSum I fun i hi => integrable_finsetSum (J i) (hfi i hi)
  refine ⟨hF, ?_⟩
  have hlevel (i) (hi : i ∈ I) :
      CenteredBumpLevel (groupDiff n) μ s D N i (J i) (a i) (g i) := by
    refine ⟨hg i hi, hmass i hi, ?_⟩
    intro x
    refine le_trans (Finset.card_le_card ?_) (hover i hi x)
    intro U hU
    obtain ⟨hU, hx⟩ := Finset.mem_filter.mp hU
    have hb := hg i hi U hU
    refine Finset.mem_filter.mpr ⟨hU, ?_⟩
    change gauge ((groupDiff n) U x) ≤ 10 * dyadicRadius i
    exact (hb.radius x hx).trans
      (mul_le_mul_of_nonneg_right (by norm_num) hb.radius_pos.le)
  have hsq : (∫ x, G x ^ 2 ∂μ) ≤ K * R ^ s := by
    calc
      _ ≤ 16 * (N : ℝ) * D *
          ∑ i ∈ I, ∑ U ∈ J i, dyadicRadius i ^ s * (a i U) ^ 2 :=
        CenteredBumpLevel.sum_sq_le (a := a) (g := g) hD.le hlevel
      _ = 16 * (N : ℝ) * D ^ 3 *
          ∑ i ∈ I, ∑ U ∈ J i, dyadicRadius i ^ s * (e i U) ^ 2 := by
        simp only [a, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun U _ => by ring
      _ ≤ 16 * (N : ℝ) * D ^ 3 * (A * R ^ s) :=
        mul_le_mul_of_nonneg_left henergy (by positivity)
      _ = _ := by unfold K; ring
  have hG₂ : MemLp G 2 μ := by
    apply memLp_finsetSum
    intro i hi
    apply memLp_finsetSum
    intro U hU
    have hb := hg i hi U hU
    apply (memLp_two_iff_integrable_sq hb.measurable.aestronglyMeasurable).mpr
    simpa only [sq] using hb.integrable_mul hb
  have hB : μ B ≤ ENNReal.ofReal (M * R ^ s) := by
    refine (measure_mono ?_).trans (hupper μ hμ p hp R hR)
    intro x hx
    exact lt_trans (show gauge ((groupDiff n) p x) < R / 16 from hx) (by linarith : R / 16 < R)
  have hG₁ := recenter_local_l1_of_l2 hM.le (by positivity : 0 < R ^ s) hB hG₂ hsq
  have hGi : Integrable G μ :=
    integrable_finsetSum I fun i hi =>
      integrable_finsetSum (J i) fun U hU => (hg i hi U hU).integrable
  have hei (i) (hi : i ∈ I) (U) (hU : U ∈ J i) :
      Integrable (fun x => |f i U x - g i U x|) μ :=
    (hint i hi U hU).abs
  have hrow (i) (hi : i ∈ I) :
      Integrable (fun x => ∑ U ∈ J i, |f i U x - g i U x|) μ :=
    integrable_finsetSum (J i) (hei i hi)
  have hPi : Integrable P μ := integrable_finsetSum I hrow
  have hP₁ : (∫ x in B, P x ∂μ) ≤ D * A * R ^ s := by
    have hnonneg (x) : 0 ≤ P x :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun U _ => abs_nonneg _
    refine (setIntegral_le_integral hPi (Filter.Eventually.of_forall hnonneg)).trans ?_
    unfold P
    rw [integral_finsetSum I hrow]
    calc
      _ ≤ D * (∑ i ∈ I, ∑ U ∈ J i, dyadicRadius i ^ s * (e i U) ^ 2) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_le_sum fun i hi => ?_
        rw [integral_finsetSum (J i) (hei i hi)]
        refine Finset.sum_le_sum fun U hU => ?_
        rw [← mul_assoc]
        exact herr i hi U hU
      _ ≤ D * (A * R ^ s) := mul_le_mul_of_nonneg_left henergy hD.le
      _ = _ := by ring
  have hpoint (x) : |∑ i ∈ I, ∑ U ∈ J i, f i U x| ≤ |G x| + P x := by
    have he : (∑ i ∈ I, ∑ U ∈ J i, f i U x) =
        (∑ i ∈ I, ∑ U ∈ J i, (f i U x - g i U x)) + G x := by
      simp only [G, Finset.sum_sub_distrib, sub_add_cancel]
    rw [he, add_comm _ (G x)]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact Finset.abs_sum_le_sum_abs _ _
  have hGa : Integrable (fun x => |G x|) (μ.restrict B) := hGi.abs.integrableOn
  calc
    _ ≤ ∫ x in B, |G x| + P x ∂μ :=
      integral_mono hF.abs.integrableOn (hGa.add hPi.integrableOn) hpoint
    _ = (∫ x in B, |G x| ∂μ) + ∫ x in B, P x ∂μ :=
      integral_add hGa hPi.integrableOn
    _ ≤ Real.sqrt (K * M) * R ^ s + D * A * R ^ s := add_le_add hG₁ hP₁
    _ = _ := by rw [add_mul]

end Parabolic.Odd.Heis
