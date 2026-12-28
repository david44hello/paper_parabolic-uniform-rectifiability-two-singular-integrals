-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.BumpSum

@[expose] public section
open MeasureTheory Set
open scoped ENNReal Classical
noncomputable section
namespace Parabolic

variable {d : ℕ} {δ : Diff d} {μ : Measure (Point d)} {U : Point d}
  {D B : Set (Point d)} {s A r a e V : ℝ} {H ζ : Point d → ℝ}

/-- A term and a nonnegative correction of integral one, at the same scale. -/
structure RecenterData (δ : Diff d) (μ : Measure (Point d)) (U : Point d)
    (D : Set (Point d)) (s A r a e : ℝ) (H ζ : Point d → ℝ) : Prop where
  amplitude : a ∈ Icc 0 A
  radius : ∀ x ∈ D, gauge (δ U x) ≤ 2 * r
  mass : μ D ≤ ENNReal.ofReal (A * r ^ s)
  measurable : Measurable H
  support : Function.support H ⊆ D
  size : ∀ x, |H x| ≤ A * a
  lip : ∀ x y, |H x - H y| ≤ A * a / r * gauge (δ x y)
  mean : (∫ x, H x ∂μ) = e
  small : |e| ≤ A * r ^ s * a ^ 2
  measurable_zeta : Measurable ζ
  support_zeta : Function.support ζ ⊆ D
  nonneg_zeta : ∀ x, 0 ≤ ζ x
  size_zeta : ∀ x, ζ x ≤ A * r ^ (-s)
  lip_zeta : ∀ x y, |ζ x - ζ y| ≤ A * r ^ (-s) / r * gauge (δ x y)
  integral_zeta : (∫ x, ζ x ∂μ) = 1

def recentered (H : Point d → ℝ) (e : ℝ) (ζ : Point d → ℝ) (x : Point d) : ℝ :=
  H x - e * ζ x

namespace RecenterData

variable (h : RecenterData δ μ U D s A r a e H ζ)
include h

theorem integrable : Integrable H μ := by
  apply (integrableOn_iff_integrable_of_support_subset h.support).mp
  apply Measure.integrableOn_of_bounded (h.mass.trans_lt ENNReal.ofReal_lt_top).ne
    h.measurable.aestronglyMeasurable (M := A * a)
  exact Filter.Eventually.of_forall fun x => by simpa using h.size x

theorem integrable_zeta : Integrable ζ μ :=
  Integrable.of_integral_ne_zero (h.integral_zeta.trans_ne one_ne_zero)

theorem centered : (∫ x, recentered H e ζ x ∂μ) = 0 := by
  unfold recentered
  rw [integral_sub h.integrable (h.integrable_zeta.const_mul e), integral_const_mul,
    h.mean, h.integral_zeta, mul_one, sub_self]

theorem recentered_support : Function.support (recentered H e ζ) ⊆ D := by
  intro x hx
  by_contra hD
  have hz : ζ x = 0 := Function.notMem_support.mp (fun h' => hD (h.support_zeta h'))
  have hh : H x = 0 := Function.notMem_support.mp (fun h' => hD (h.support h'))
  exact hx (by simp [recentered, hz, hh])

theorem recentered_amplitude (hr : 0 < r) :
    A * a + |e| * (A * r ^ (-s)) ≤ (A + A ^ 3) * a := by
  have ha := h.amplitude.1
  have hA := ha.trans h.amplitude.2
  calc
    _ ≤ A * a + (A * r ^ s * a ^ 2) * (A * r ^ (-s)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_right h.small (by positivity))
    _ = A * a + A ^ 2 * a * a := by
      rw [Real.rpow_neg hr.le]
      have hp : 0 < r ^ s := by positivity
      field_simp
    _ ≤ A * a + A ^ 2 * a * A :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left h.amplitude.2 (by positivity))
    _ = _ := by ring

theorem centeredBump (hr : 0 < r) :
    CenteredBump δ μ U r ((A + A ^ 3) * a) (recentered H e ζ) := by
  have ha := h.amplitude.1
  have hA := ha.trans h.amplitude.2
  refine ⟨hr, by positivity, h.measurable.sub (h.measurable_zeta.const_mul e),
    (measure_mono h.recentered_support).trans_lt (h.mass.trans_lt ENNReal.ofReal_lt_top),
    h.centered, ?_, ?_, fun x hx => h.radius x (h.recentered_support hx)⟩
  · intro x
    refine (abs_sub _ _).trans (le_trans ?_ (h.recentered_amplitude hr))
    rw [abs_mul, abs_of_nonneg (h.nonneg_zeta x)]
    exact add_le_add (h.size x) (mul_le_mul_of_nonneg_left (h.size_zeta x) (abs_nonneg _))
  · intro x y
    have hg : 0 ≤ gauge (δ x y) := Real.sqrt_nonneg _
    rw [recentered, recentered, sub_sub_sub_comm, ← mul_sub]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    calc
      _ ≤ A * a / r * gauge (δ x y) + |e| * (A * r ^ (-s) / r * gauge (δ x y)) :=
        add_le_add (h.lip x y) (mul_le_mul_of_nonneg_left (h.lip_zeta x y) (abs_nonneg _))
      _ = (A * a + |e| * (A * r ^ (-s))) / r * gauge (δ x y) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (h.recentered_amplitude hr) hr.le) hg

end RecenterData

theorem RecenterData.memLp (h : RecenterData δ μ U D s A r a e H ζ) (hr : 0 < r) :
    MemLp (recentered H e ζ) 2 μ := by
  have hc := h.centeredBump hr
  apply (memLp_two_iff_integrable_sq hc.measurable.aestronglyMeasurable).mpr
  simpa only [sq] using hc.integrable_mul hc

/-- Cauchy–Schwarz on the test set, using the global square estimate. -/
theorem recenter_local_l1_of_l2 {F : Point d → ℝ} {C : ℝ}
    (hA : 0 ≤ A) (hV : 0 < V) (hB : μ B ≤ ENNReal.ofReal (A * V))
    (hF : MemLp F 2 μ) (h₂ : (∫ x, F x ^ 2 ∂μ) ≤ C * V) :
    (∫ x in B, |F x| ∂μ) ≤ Real.sqrt (C * A) * V := by
  have : IsFiniteMeasure (μ.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hB.trans_lt ENNReal.ofReal_lt_top⟩
  have h := integral_mul_norm_le_Lp_mul_Lq (μ := μ.restrict B)
    (f := F) (g := fun _ => (1 : ℝ)) Real.HolderConjugate.two_two
    (by rw [ENNReal.ofReal_ofNat]; exact hF.restrict B) (memLp_const _)
  simp only [Real.norm_eq_abs, abs_one, mul_one, Real.rpow_two, sq_abs, one_pow,
    setIntegral_const, smul_eq_mul, ← Real.sqrt_eq_rpow] at h
  have hpos : 0 ≤ ∫ x in B, F x ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hsq : (∫ x in B, F x ^ 2 ∂μ) ≤ C * V :=
    (setIntegral_le_integral hF.integrable_sq
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)).trans h₂
  have hm : μ.real B ≤ A * V := ENNReal.toReal_le_of_le_ofReal (by positivity) hB
  calc
    _ ≤ Real.sqrt (∫ x in B, F x ^ 2 ∂μ) * Real.sqrt (μ.real B) := h
    _ = Real.sqrt ((∫ x in B, F x ^ 2 ∂μ) * μ.real B) := (Real.sqrt_mul hpos _).symm
    _ ≤ Real.sqrt (C * V * (A * V)) :=
      Real.sqrt_le_sqrt (mul_le_mul hsq hm measureReal_nonneg (hpos.trans hsq))
    _ = _ := by
      rw [show C * V * (A * V) = V ^ 2 * (C * A) by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq hV.le, mul_comm]

variable {N : ℕ} {I : Finset ℤ} {J : ℤ → Finset (Point d)}
  {T : ℤ → Point d → Set (Point d)} {b E : ℤ → Point d → ℝ}
  {F Z : ℤ → Point d → Point d → ℝ}

/-- Centering increases each amplitude by a factor at most A + A³. -/
theorem recentered_sum_sq_le (hA : 0 ≤ A)
    (h : ∀ i ∈ I, ∀ U ∈ J i, RecenterData δ μ U (T i U) s A
      ((2 : ℝ) ^ (-i)) (b i U) (E i U) (F i U) (Z i U))
    (hover : ∀ i ∈ I, ∀ x, ((J i).filter (fun U => x ∈ T i U)).card ≤ N)
    (henergy : (∑ i ∈ I, ∑ U ∈ J i, ((2 : ℝ) ^ (-i)) ^ s * b i U ^ 2) ≤ A * V) :
    (∫ x, (∑ i ∈ I, ∑ U ∈ J i, recentered (F i U) (E i U) (Z i U) x) ^ 2 ∂μ) ≤
      16 * N * A ^ 2 * (A + A ^ 3) ^ 2 * V := by
  let G := fun i U => recentered (F i U) (E i U) (Z i U)
  let c := fun i U => (A + A ^ 3) * b i U
  have hc (i) (hi : i ∈ I) (U) (hU : U ∈ J i) :
      CenteredBump δ μ U ((2 : ℝ) ^ (-i)) (c i U) (G i U) :=
    (h i hi U hU).centeredBump (by positivity)
  have hsq := centered_bump_sum δ μ I J T c G
    (fun i hi U hU => (hc i hi U hU).nonneg)
    (fun i hi U hU => (hc i hi U hU).measurable)
    (fun i hi U hU => (h i hi U hU).recentered_support)
    (fun i hi U hU => (h i hi U hU).radius)
    (fun i hi U hU => (hc i hi U hU).centered)
    (fun i hi U hU => (hc i hi U hU).size)
    (fun i hi U hU => (hc i hi U hU).lip)
    (fun i hi U hU => (h i hi U hU).mass) hover
  rw [abs_of_nonneg hA] at hsq
  have heq : (∑ i ∈ I, ∑ U ∈ J i, ((2 : ℝ) ^ (-i)) ^ s * c i U ^ 2) =
      (A + A ^ 3) ^ 2 * ∑ i ∈ I, ∑ U ∈ J i, ((2 : ℝ) ^ (-i)) ^ s * b i U ^ 2 := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun U _ => ?_
    unfold c
    ring
  refine hsq.trans ?_
  rw [heq]
  calc
    _ ≤ 16 * N * A * ((A + A ^ 3) ^ 2 * (A * V)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left henergy (sq_nonneg _)) (by positivity)
    _ = _ := by ring

/-- The total absolute cost of the removed means is at most A²V. -/
theorem recenter_residual_bound (hA : 0 ≤ A)
    (h : ∀ i ∈ I, ∀ U ∈ J i, RecenterData δ μ U (T i U) s A
      ((2 : ℝ) ^ (-i)) (b i U) (E i U) (F i U) (Z i U))
    (henergy : (∑ i ∈ I, ∑ U ∈ J i, ((2 : ℝ) ^ (-i)) ^ s * b i U ^ 2) ≤ A * V) :
    Integrable (fun x => ∑ i ∈ I, ∑ U ∈ J i, |E i U| * Z i U x) μ ∧
      (∫ x, ∑ i ∈ I, ∑ U ∈ J i, |E i U| * Z i U x ∂μ) ≤ A ^ 2 * V := by
  have hi (i) (hi : i ∈ I) (U) (hU : U ∈ J i) :
      Integrable (fun x => |E i U| * Z i U x) μ :=
    (h i hi U hU).integrable_zeta.const_mul _
  have hlevel (i) (hi' : i ∈ I) :
      Integrable (fun x => ∑ U ∈ J i, |E i U| * Z i U x) μ :=
    integrable_finsetSum _ (hi i hi')
  refine ⟨integrable_finsetSum I hlevel, ?_⟩
  rw [integral_finsetSum I hlevel]
  calc
    _ ≤ A * (∑ i ∈ I, ∑ U ∈ J i, ((2 : ℝ) ^ (-i)) ^ s * b i U ^ 2) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi' => ?_
      rw [integral_finsetSum _ (hi i hi')]
      refine Finset.sum_le_sum fun U hU => ?_
      rw [integral_const_mul, (h i hi' U hU).integral_zeta, mul_one, ← mul_assoc]
      exact (h i hi' U hU).small
    _ ≤ A * (A * V) := mul_le_mul_of_nonneg_left henergy hA
    _ = _ := by ring

/-- The first term is the centered contribution and the second pays for the means. -/
def recenterConstant (A : ℝ) (N : ℕ) : ℝ :=
  Real.sqrt (16 * N * A ^ 3 * (A + A ^ 3) ^ 2) + A ^ 2

/-- Section 3 local L¹ test. The constant is independent of the test set, its
volume parameter, the finite set of levels and the number of centers. -/
theorem recenter_local_test (hA : 0 ≤ A) (hV : 0 < V)
    (h : ∀ i ∈ I, ∀ U ∈ J i, RecenterData δ μ U (T i U) s A
      ((2 : ℝ) ^ (-i)) (b i U) (E i U) (F i U) (Z i U))
    (hover : ∀ i ∈ I, ∀ x, ((J i).filter (fun U => x ∈ T i U)).card ≤ N)
    (henergy : (∑ i ∈ I, ∑ U ∈ J i, ((2 : ℝ) ^ (-i)) ^ s * b i U ^ 2) ≤ A * V)
    (hB : μ B ≤ ENNReal.ofReal (A * V)) :
    (∫ x in B, |∑ i ∈ I, ∑ U ∈ J i, F i U x| ∂μ) ≤ recenterConstant A N * V := by
  let G := fun x => ∑ i ∈ I, ∑ U ∈ J i, recentered (F i U) (E i U) (Z i U) x
  let P := fun x => ∑ i ∈ I, ∑ U ∈ J i, |E i U| * Z i U x
  have hG : MemLp G 2 μ := by
    apply memLp_finsetSum
    intro i hi
    apply memLp_finsetSum
    exact fun U hU => (h i hi U hU).memLp (by positivity)
  have hG₁ := recenter_local_l1_of_l2 hA hV hB hG (recentered_sum_sq_le hA h hover henergy)
  have : IsFiniteMeasure (μ.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hB.trans_lt ENNReal.ofReal_lt_top⟩
  have hGi : Integrable (fun x => |G x|) (μ.restrict B) :=
    ((hG.restrict B).integrable (by norm_num)).abs
  obtain ⟨hPi, hP⟩ := recenter_residual_bound hA h henergy
  have hP₁ : (∫ x in B, P x ∂μ) ≤ A ^ 2 * V := by
    refine le_trans (setIntegral_le_integral hPi (Filter.Eventually.of_forall ?_)) hP
    intro x
    exact Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun U hU =>
      mul_nonneg (abs_nonneg _) ((h i hi U hU).nonneg_zeta x)
  have hpoint (x) : |∑ i ∈ I, ∑ U ∈ J i, F i U x| ≤ |G x| + P x := by
    have he : (∑ i ∈ I, ∑ U ∈ J i, F i U x) =
        G x + ∑ i ∈ I, ∑ U ∈ J i, E i U * Z i U x := by
      simp only [G, recentered, Finset.sum_sub_distrib, sub_add_cancel]
    rw [he]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun U hU => ?_)
    rw [abs_mul, abs_of_nonneg ((h i hi U hU).nonneg_zeta x)]
  calc
    _ ≤ ∫ x in B, |G x| + P x ∂μ :=
      integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
        (hGi.add hPi.integrableOn) (Filter.Eventually.of_forall hpoint)
    _ = (∫ x in B, |G x| ∂μ) + ∫ x in B, P x ∂μ := integral_add hGi hPi.integrableOn
    _ ≤ Real.sqrt (16 * N * A ^ 2 * (A + A ^ 3) ^ 2 * A) * V + A ^ 2 * V :=
      add_le_add hG₁ hP₁
    _ = _ := by
      rw [recenterConstant, add_mul, show 16 * (N : ℝ) * A ^ 2 * (A + A ^ 3) ^ 2 * A =
        16 * N * A ^ 3 * (A + A ^ 3) ^ 2 by ring]

end Parabolic
