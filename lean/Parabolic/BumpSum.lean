-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Definitions

@[expose] public section
open MeasureTheory Set
open scoped ENNReal Classical
noncomputable section
namespace Parabolic

/-- The ratio of the smaller dyadic radius to the larger. -/
def bumpWeight (i j : ℤ) : ℝ := (1 / 2 : ℝ) ^ (i - j).natAbs

theorem bumpWeight_nonneg (i j : ℤ) : 0 ≤ bumpWeight i j := by
  unfold bumpWeight
  positivity

theorem bumpWeight_comm (i j : ℤ) : bumpWeight i j = bumpWeight j i := by
  rw [bumpWeight, bumpWeight, ← neg_sub i j, Int.natAbs_neg]

theorem bumpWeight_ratio {i j : ℤ} (hij : i ≤ j) :
    bumpWeight i j = (2 : ℝ) ^ (-j) / (2 : ℝ) ^ (-i) := by
  rw [bumpWeight, one_div, inv_pow, ← zpow_natCast, ← zpow_neg,
    ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
  congr 1
  omega

theorem sum_bumpWeight_le (I : Finset ℤ) (i : ℤ) :
    ∑ j ∈ I, bumpWeight i j ≤ 4 := by
  have hhalf (J : Finset ℤ) (hinj : Set.InjOn (fun j => (i - j).natAbs) (↑J : Set ℤ)) :
      ∑ j ∈ J, bumpWeight i j ≤ 2 := by
    unfold bumpWeight
    rw [← Finset.sum_image hinj]
    exact (summable_geometric_two.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq
      tsum_geometric_two
  rw [← Finset.sum_filter_add_sum_filter_not I (fun j => j ≤ i)]
  have hl : ∑ j ∈ I.filter (fun j => j ≤ i), bumpWeight i j ≤ 2 := by
    apply hhalf
    intro j hj k hk h
    simp only [Finset.mem_coe, Finset.mem_filter] at hj hk
    dsimp at h
    omega
  have hr : ∑ j ∈ I.filter (fun j => ¬ j ≤ i), bumpWeight i j ≤ 2 := by
    apply hhalf
    intro j hj k hk h
    simp only [Finset.mem_coe, Finset.mem_filter] at hj hk
    dsimp at h
    omega
  linarith

/-- Summation over both orders of a pair of levels. -/
theorem bumpWeight_energy_le (I : Finset ℤ) (E : ℤ → ℝ) (hE : ∀ i ∈ I, 0 ≤ E i) :
    ∑ i ∈ I, ∑ j ∈ I, bumpWeight i j * (E i + E j) ≤ 8 * ∑ i ∈ I, E i := by
  have hrow : ∑ i ∈ I, ∑ j ∈ I, bumpWeight i j * E i ≤ 4 * ∑ i ∈ I, E i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_bumpWeight_le I i) (hE i hi)
  have hcol : ∑ i ∈ I, ∑ j ∈ I, bumpWeight i j * E j ≤ 4 * ∑ i ∈ I, E i := by
    rw [Finset.sum_comm]
    simpa only [bumpWeight_comm] using hrow
  simp only [mul_add, Finset.sum_add_distrib]
  linarith

variable {d : ℕ} {δ : Diff d} {μ : Measure (Point d)} {U V : Point d}
  {r t a b : ℝ} {f g : Point d → ℝ}

/-- Single-scale hypotheses, stated on the nonzero set of the function. -/
structure CenteredBump (δ : Diff d) (μ : Measure (Point d)) (U : Point d)
    (r a : ℝ) (f : Point d → ℝ) : Prop where
  radius_pos : 0 < r
  nonneg : 0 ≤ a
  measurable : Measurable f
  finite : μ (Function.support f) < ∞
  centered : (∫ x, f x ∂μ) = 0
  size : ∀ x, |f x| ≤ a
  lip : ∀ x y, |f x - f y| ≤ a / r * gauge (δ x y)
  radius : ∀ x ∈ Function.support f, gauge (δ U x) ≤ 2 * r

theorem CenteredBump.measurableSet (hf : CenteredBump δ μ U r a f) :
    MeasurableSet (Function.support f) :=
  hf.measurable (measurableSet_singleton (0 : ℝ)).compl

theorem CenteredBump.integrable (hf : CenteredBump δ μ U r a f) : Integrable f μ := by
  have hi : Integrable ((Function.support f).indicator (fun _ => a)) μ :=
    (integrable_indicator_iff hf.measurableSet).mpr (integrableOn_const hf.finite.ne)
  apply hi.mono' hf.measurable.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs]
  by_cases h : x ∈ Function.support f
  · rw [indicator_of_mem h]
    exact hf.size x
  · rw [indicator_of_notMem h, Function.notMem_support.mp h, abs_zero]

theorem CenteredBump.integrable_mul (hf : CenteredBump δ μ U r a f)
    (hg : CenteredBump δ μ V t b g) : Integrable (fun x => f x * g x) μ := by
  apply hg.integrable.bdd_mul (c := a) hf.measurable.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by simpa using hf.size x

/-- Choose a constant to subtract from the coarse bump. When the fine support
extends outside the coarse one, its coarse value there is zero, so we may
keep the product supported on the actual intersection in both cases. -/
private theorem CenteredBump.choose_constant (hf : CenteredBump δ μ U r a f)
    (hg : CenteredBump δ μ V t b g) :
    ∃ c : ℝ, (∀ x ∈ Function.support g, |f x - c| ≤ 4 * (t / r) * a) ∧
      (∀ x ∉ Function.support f ∩ Function.support g, (f x - c) * g x = 0) := by
  have hr := hf.radius_pos
  have ht := hg.radius_pos
  have ha := hf.nonneg
  have hosc (x) (hx : x ∈ Function.support g) : |f x - f V| ≤ 2 * (t / r) * a := by
    rw [abs_sub_comm]
    calc
      _ ≤ a / r * (2 * t) :=
        (hf.lip V x).trans (mul_le_mul_of_nonneg_left (hg.radius x hx) (by positivity))
      _ = _ := by ring
  by_cases h : Function.support g ⊆ Function.support f
  · refine ⟨f V, fun x hx => (hosc x hx).trans ?_, ?_⟩
    · gcongr
      norm_num
    · intro x hx
      have hz : x ∉ Function.support g := fun h' => hx ⟨h h', h'⟩
      rw [Function.notMem_support.mp hz, mul_zero]
  · obtain ⟨y, hy, hy'⟩ := Set.not_subset.mp h
    refine ⟨0, ?_, ?_⟩
    · intro x hx
      rw [← Function.notMem_support.mp hy']
      calc
        _ ≤ |f x - f V| + |f V - f y| := abs_sub_le _ _ _
        _ ≤ 2 * (t / r) * a + 2 * (t / r) * a :=
          add_le_add (hosc x hx) (by rw [abs_sub_comm]; exact hosc y hy)
        _ = _ := by ring
    · intro x hx
      by_cases hx' : x ∈ Function.support g
      · have hz : x ∉ Function.support f := fun h' => hx ⟨h', hx'⟩
        rw [Function.notMem_support.mp hz, sub_zero, zero_mul]
      · rw [Function.notMem_support.mp hx', mul_zero]

/-- Cancellation at the second center gives the scale ratio times the mass
of the intersection, even if neither nonzero set contains the other. -/
theorem CenteredBump.pair_le (hf : CenteredBump δ μ U r a f)
    (hg : CenteredBump δ μ V t b g) :
    |∫ x, f x * g x ∂μ| ≤
      4 * (t / r) * a * b * μ.real (Function.support f ∩ Function.support g) := by
  obtain ⟨c, hbound, hzero⟩ := hf.choose_constant hg
  have he : (∫ x, (f x - c) * g x ∂μ) = ∫ x, f x * g x ∂μ := by
    simp only [sub_mul]
    rw [integral_sub (hf.integrable_mul hg) (hg.integrable.const_mul c),
      integral_const_mul, hg.centered, mul_zero, sub_zero]
  have hfin : μ (Function.support f ∩ Function.support g) < ∞ :=
    (measure_mono inter_subset_left).trans_lt hf.finite
  rw [← he, ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero, ← Real.norm_eq_abs]
  apply norm_setIntegral_le_of_norm_le_const hfin
  intro x hx
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (hbound x hx.2) (hg.size x) (abs_nonneg _) ((abs_nonneg _).trans (hbound x hx.2))

theorem CenteredBump.dyadic_pair_le {i j : ℤ}
    (hf : CenteredBump δ μ U ((2 : ℝ) ^ (-i)) a f)
    (hg : CenteredBump δ μ V ((2 : ℝ) ^ (-j)) b g) :
    |∫ x, f x * g x ∂μ| ≤ 2 * bumpWeight i j * (a ^ 2 + b ^ 2) *
      μ.real (Function.support f ∩ Function.support g) := by
  have hpair : |∫ x, f x * g x ∂μ| ≤ 4 * bumpWeight i j * a * b *
      μ.real (Function.support f ∩ Function.support g) := by
    rcases le_total i j with hij | hji
    · rw [bumpWeight_ratio hij]
      exact hf.pair_le hg
    · rw [bumpWeight_comm, bumpWeight_ratio hji, inter_comm, mul_right_comm _ a b]
      simpa only [mul_comm] using hg.pair_le hf
  refine hpair.trans (mul_le_mul_of_nonneg_right ?_ measureReal_nonneg)
  have h := mul_nonneg (bumpWeight_nonneg i j) (sq_nonneg (a - b))
  linarith

/-- Integrate the overlap count on one fixed support. -/
private theorem sum_inter_measure_le {S : Set (Point d)} (hS : MeasurableSet S)
    (hfin : μ S < ∞) (J : Finset (Point d)) (T : Point d → Set (Point d))
    (hT : ∀ V ∈ J, MeasurableSet (T V)) {N : ℕ}
    (hover : ∀ x, (J.filter (fun V => x ∈ T V)).card ≤ N) :
    ∑ V ∈ J, μ.real (S ∩ T V) ≤ N * μ.real S := by
  have hi (V) (hV : V ∈ J) : Integrable ((S ∩ T V).indicator (1 : Point d → ℝ)) μ :=
    (integrable_indicator_iff (hS.inter (hT V hV))).mpr
      (integrableOn_const ((measure_mono inter_subset_left).trans_lt hfin).ne)
  have hN : Integrable (S.indicator (fun _ => (N : ℝ))) μ :=
    (integrable_indicator_iff hS).mpr (integrableOn_const hfin.ne)
  calc
    _ = ∫ x, ∑ V ∈ J, (S ∩ T V).indicator (1 : Point d → ℝ) x ∂μ := by
      rw [integral_finsetSum J hi]
      exact Finset.sum_congr rfl fun V hV => (integral_indicator_one (hS.inter (hT V hV))).symm
    _ ≤ ∫ x, S.indicator (fun _ => (N : ℝ)) x ∂μ := by
      apply integral_mono (integrable_finsetSum J hi) hN
      intro x
      by_cases hx : x ∈ S
      · simp only [Set.indicator, mem_inter_iff, hx, true_and, Pi.one_apply,
          ite_true, Finset.sum_boole]
        exact_mod_cast hover x
      · simp [Set.indicator, hx]
    _ = _ := by rw [integral_indicator_const _ hS, smul_eq_mul, mul_comm]

private theorem integral_sum_mul_sum {α β : Type*}
    (I : Finset α) (J : Finset β) (F : α → Point d → ℝ) (G : β → Point d → ℝ)
    (hi : ∀ i ∈ I, ∀ j ∈ J, Integrable (fun x => F i x * G j x) μ) :
    Integrable (fun x => (∑ i ∈ I, F i x) * (∑ j ∈ J, G j x)) μ ∧
    (∫ x, (∑ i ∈ I, F i x) * (∑ j ∈ J, G j x) ∂μ) =
      ∑ i ∈ I, ∑ j ∈ J, ∫ x, F i x * G j x ∂μ := by
  have he : (fun x => (∑ i ∈ I, F i x) * (∑ j ∈ J, G j x)) =
      fun x => ∑ i ∈ I, ∑ j ∈ J, F i x * G j x := by
    funext x
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
  have h (i) (hi' : i ∈ I) : Integrable (fun x => ∑ j ∈ J, F i x * G j x) μ :=
    integrable_finsetSum J (hi i hi')
  rw [he, integral_finsetSum I h]
  exact ⟨integrable_finsetSum I h, Finset.sum_congr rfl fun i hi' => integral_finsetSum J (hi i hi')⟩

/-- Hypotheses for the active bumps in a single level. -/
structure CenteredBumpLevel (δ : Diff d) (μ : Measure (Point d)) (s A : ℝ)
    (N : ℕ) (i : ℤ) (J : Finset (Point d)) (a : Point d → ℝ)
    (g : Point d → Point d → ℝ) : Prop where
  bump : ∀ U ∈ J, CenteredBump δ μ U ((2 : ℝ) ^ (-i)) (a U) (g U)
  mass : ∀ U ∈ J, μ.real (Function.support (g U)) ≤ A * ((2 : ℝ) ^ (-i)) ^ s
  overlap : ∀ x, (J.filter (fun U => x ∈ Function.support (g U))).card ≤ N

namespace CenteredBumpLevel

variable {s A : ℝ} {N : ℕ} {i j : ℤ} {J K : Finset (Point d)}
    {u v : Point d → ℝ} {F G : Point d → Point d → ℝ}

private theorem row_le (hF : CenteredBumpLevel δ μ s A N i J u F)
    (hG : CenteredBumpLevel δ μ s A N j K v G) :
    ∑ U ∈ J, ∑ V ∈ K, u U ^ 2 * μ.real (Function.support (F U) ∩ Function.support (G V))
      ≤ N * A * ∑ U ∈ J, ((2 : ℝ) ^ (-i)) ^ s * u U ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun U hU => ?_
  rw [← Finset.mul_sum]
  have h := sum_inter_measure_le (hF.bump U hU).measurableSet (hF.bump U hU).finite K
    (fun V => Function.support (G V)) (fun V hV => (hG.bump V hV).measurableSet) hG.overlap
  calc
    _ ≤ u U ^ 2 * (N * (A * ((2 : ℝ) ^ (-i)) ^ s)) :=
      mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left (hF.mass U hU)
        (by positivity))) (sq_nonneg _)
    _ = _ := by ring

theorem integrable_mul (hF : CenteredBumpLevel δ μ s A N i J u F)
    (hG : CenteredBumpLevel δ μ s A N j K v G) :
    Integrable (fun x => (∑ U ∈ J, F U x) * (∑ V ∈ K, G V x)) μ :=
  (integral_sum_mul_sum J K F G fun U hU V hV =>
    (hF.bump U hU).integrable_mul (hG.bump V hV)).1

/-- Off-diagonal decay of the interaction of two entire levels. -/
theorem cross_le (hF : CenteredBumpLevel δ μ s A N i J u F)
    (hG : CenteredBumpLevel δ μ s A N j K v G) :
    |∫ x, (∑ U ∈ J, F U x) * (∑ V ∈ K, G V x) ∂μ| ≤
      2 * (N * A) * (bumpWeight i j *
        ((∑ U ∈ J, ((2 : ℝ) ^ (-i)) ^ s * u U ^ 2) +
          (∑ V ∈ K, ((2 : ℝ) ^ (-j)) ^ s * v V ^ 2))) := by
  rw [(integral_sum_mul_sum J K F G fun U hU V hV =>
    (hF.bump U hU).integrable_mul (hG.bump V hV)).2]
  let m := fun U V => μ.real (Function.support (F U) ∩ Function.support (G V))
  have hcol : ∑ U ∈ J, ∑ V ∈ K, v V ^ 2 * m U V ≤
      N * A * ∑ V ∈ K, ((2 : ℝ) ^ (-j)) ^ s * v V ^ 2 := by
    rw [Finset.sum_comm]
    refine le_trans (le_of_eq ?_) (hG.row_le hF)
    refine Finset.sum_congr rfl fun V _ => Finset.sum_congr rfl fun U _ => ?_
    unfold m
    rw [inter_comm]
  have hw := bumpWeight_nonneg i j
  calc
    _ ≤ ∑ U ∈ J, ∑ V ∈ K, 2 * bumpWeight i j * (u U ^ 2 + v V ^ 2) * m U V := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun U hU => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun V hV => ?_)
      exact (hF.bump U hU).dyadic_pair_le (hG.bump V hV)
    _ = 2 * bumpWeight i j * ((∑ U ∈ J, ∑ V ∈ K, u U ^ 2 * m U V) +
        (∑ U ∈ J, ∑ V ∈ K, v V ^ 2 * m U V)) := by
      simp only [mul_assoc, add_mul, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 2 * bumpWeight i j *
        (N * A * (∑ U ∈ J, ((2 : ℝ) ^ (-i)) ^ s * u U ^ 2) +
         N * A * (∑ V ∈ K, ((2 : ℝ) ^ (-j)) ^ s * v V ^ 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add (hF.row_le hG) hcol) (by positivity)
    _ = _ := by ring

end CenteredBumpLevel

theorem CenteredBumpLevel.sum_sq_le {s A : ℝ} {N : ℕ} (hA : 0 ≤ A)
    {I : Finset ℤ} {J : ℤ → Finset (Point d)} {a : ℤ → Point d → ℝ}
    {g : ℤ → Point d → Point d → ℝ}
    (h : ∀ i ∈ I, CenteredBumpLevel δ μ s A N i (J i) (a i) (g i)) :
    (∫ x, (∑ i ∈ I, ∑ U ∈ J i, g i U x) ^ 2 ∂μ) ≤
      16 * N * A * ∑ i ∈ I, ∑ U ∈ J i, ((2 : ℝ) ^ (-i)) ^ s * a i U ^ 2 := by
  let F := fun i x => ∑ U ∈ J i, g i U x
  let E := fun i => ∑ U ∈ J i, ((2 : ℝ) ^ (-i)) ^ s * a i U ^ 2
  have hE (i) (_hi : i ∈ I) : 0 ≤ E i := Finset.sum_nonneg fun _ _ => by positivity
  have he := (integral_sum_mul_sum I I F F fun i hi j hj =>
    (h i hi).integrable_mul (h j hj)).2
  simp only [sq (∑ i ∈ I, ∑ U ∈ J i, g i U _)]
  rw [he]
  calc
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, 2 * (N * A) * (bumpWeight i j * (E i + E j)) := by
      refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun j hj => ?_
      exact (le_abs_self _).trans ((h i hi).cross_le (h j hj))
    _ = 2 * (N * A) * (∑ i ∈ I, ∑ j ∈ I, bumpWeight i j * (E i + E j)) := by
      simp only [Finset.mul_sum]
    _ ≤ 2 * (N * A) * (8 * ∑ i ∈ I, E i) :=
      mul_le_mul_of_nonneg_left (bumpWeight_energy_le I E hE) (by positivity)
    _ = _ := by unfold E; ring

/-- Squared L² bound for a finite sum of centered bumps at dyadic scales.
Only the overlap of the given sets is needed. No measurability of the sets,
regularity of the measure, or triangle inequality for the gauge is required. -/
theorem centered_bump_sum {s A : ℝ} {N : ℕ}
    (δ : Diff d) (μ : Measure (Point d)) (I : Finset ℤ) (J : ℤ → Finset (Point d))
    (D : ℤ → Point d → Set (Point d)) (a : ℤ → Point d → ℝ)
    (g : ℤ → Point d → Point d → ℝ)
    (ha : ∀ i ∈ I, ∀ U ∈ J i, 0 ≤ a i U)
    (hm : ∀ i ∈ I, ∀ U ∈ J i, Measurable (g i U))
    (hsupp : ∀ i ∈ I, ∀ U ∈ J i, Function.support (g i U) ⊆ D i U)
    (hrad : ∀ i ∈ I, ∀ U ∈ J i, ∀ x ∈ D i U, gauge (δ U x) ≤ 2 * (2 : ℝ) ^ (-i))
    (hzero : ∀ i ∈ I, ∀ U ∈ J i, (∫ x, g i U x ∂μ) = 0)
    (hsize : ∀ i ∈ I, ∀ U ∈ J i, ∀ x, |g i U x| ≤ a i U)
    (hlip : ∀ i ∈ I, ∀ U ∈ J i, ∀ x y,
      |g i U x - g i U y| ≤ a i U / (2 : ℝ) ^ (-i) * gauge (δ x y))
    (hmass : ∀ i ∈ I, ∀ U ∈ J i, μ (D i U) ≤ ENNReal.ofReal (A * ((2 : ℝ) ^ (-i)) ^ s))
    (hover : ∀ i ∈ I, ∀ x, ((J i).filter (fun U => x ∈ D i U)).card ≤ N) :
    (∫ x, (∑ i ∈ I, ∑ U ∈ J i, g i U x) ^ 2 ∂μ) ≤
      16 * N * |A| * ∑ i ∈ I, ∑ U ∈ J i, ((2 : ℝ) ^ (-i)) ^ s * a i U ^ 2 := by
  apply CenteredBumpLevel.sum_sq_le (δ := δ) (abs_nonneg A)
  intro i hi
  have hmass' (U) (hU : U ∈ J i) : μ (Function.support (g i U)) ≤
      ENNReal.ofReal (|A| * ((2 : ℝ) ^ (-i)) ^ s) :=
    (measure_mono (hsupp i hi U hU)).trans ((hmass i hi U hU).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity))))
  constructor
  · intro U hU
    exact ⟨by positivity, ha i hi U hU, hm i hi U hU, (hmass' U hU).trans_lt ENNReal.ofReal_lt_top,
      hzero i hi U hU, hsize i hi U hU, hlip i hi U hU,
      fun x hx => hrad i hi U hU x (hsupp i hi U hU hx)⟩
  · intro U hU
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hmass' U hU)).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  · intro x
    refine le_trans (Finset.card_le_card ?_) (hover i hi x)
    intro U hU
    obtain ⟨hU, hx⟩ := Finset.mem_filter.mp hU
    exact Finset.mem_filter.mpr ⟨hU, hsupp i hi U hU hx⟩

end Parabolic
