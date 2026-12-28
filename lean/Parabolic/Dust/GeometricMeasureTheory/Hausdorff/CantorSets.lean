-- Adapted from https://github.com/sascha2718/lean-fractal-geometry/blob/2f3f2589cf364811ba240b2195a583cd2228f870/GeometricMeasureTheory/Hausdorff/CantorSets.lean
-- This third-party file retains Apache-2.0. See NOTICE and licenses/Apache-2.0.txt.
-- Modified to isolate measure estimates, use modules and update the uniform law API.
module
public import Mathlib

@[expose] public section

open _root_.MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal

noncomputable section

namespace GeometricMeasureTheory

/-- The construction interval with address `w`: the image of `[0, 1]` under the composition of the
maps `x ↦ a x` (letter `false`) and `x ↦ 1 - a + a x` (letter `true`) named by `w`. -/
def cantorInterval (a : ℝ) : List Bool → Set ℝ
  | [] => Icc 0 1
  | false :: w => (fun x => a * x) '' cantorInterval a w
  | true :: w => (fun x => 1 - a + a * x) '' cantorInterval a w

@[simp] theorem cantorInterval_nil (a : ℝ) : cantorInterval a [] = Icc 0 1 := rfl

/-- Level `n` is the union of the intervals indexed by the `2^n` words of length `n`.
Each interval has length `|a|^n`. -/
def cantorLevel (a : ℝ) (n : ℕ) : Set ℝ :=
  ⋃ (w : List Bool) (_ : w.length = n), cantorInterval a w

/-- The symmetric Cantor set with ratio `a`. -/
def symmetricCantorSet (a : ℝ) : Set ℝ :=
  ⋂ n, cantorLevel a n

/-! ## Construction intervals, levels and the Cantor set -/

section IntervalAPI

variable {a : ℝ}

/-- The similarity for the letter `b`: `x ↦ a x` for `false` and `x ↦ 1 - a + a x` for `true`. -/
def cantorMap (a : ℝ) : Bool → ℝ → ℝ
  | false, x => a * x
  | true, x => 1 - a + a * x

/-- The image of zero under the maps for `w`. For `0 ≤ a` this is the left endpoint. -/
def cantorLeft (a : ℝ) : List Bool → ℝ
  | [] => 0
  | b :: w => cantorMap a b (cantorLeft a w)

/-- The recursion for construction intervals: the first letter is applied last. -/
theorem cantorInterval_cons (a : ℝ) (b : Bool) (w : List Bool) :
    cantorInterval a (b :: w) = cantorMap a b '' cantorInterval a w := by
  cases b <;> rfl

/-- For `0 ≤ a ≤ 1` both similarities map `[0, 1]` into itself. -/
theorem cantorMap_mem_Icc (ha₀ : 0 ≤ a) (ha : a ≤ 1) (b : Bool) {x : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) : cantorMap a b x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := hx
  cases b <;> simp only [cantorMap, mem_Icc] <;> constructor <;> nlinarith

/-- The construction interval with address `w` is `[p, p + a^n]`, where `p = cantorLeft a w` and
`n` is the length of `w`. -/
theorem cantorInterval_eq_Icc (ha : 0 ≤ a) (w : List Bool) :
    cantorInterval a w = Icc (cantorLeft a w) (cantorLeft a w + a ^ w.length) := by
  induction w with
  | nil => simp [cantorLeft]
  | cons b w ih =>
    have hle : cantorLeft a w ≤ cantorLeft a w + a ^ w.length :=
      le_add_of_nonneg_right (pow_nonneg ha _)
    rw [cantorInterval_cons, ih]
    cases b
    · show (fun x => a * x) '' _ =
        Icc (a * cantorLeft a w) (a * cantorLeft a w + a ^ (w.length + 1))
      rw [image_mul_left_Icc ha hle, mul_add, ← pow_succ']
    · show (fun x => 1 - a + a * x) '' _ =
        Icc (1 - a + a * cantorLeft a w) (1 - a + a * cantorLeft a w + a ^ (w.length + 1))
      have hcomp : (fun x => 1 - a + a * x) = (fun x => 1 - a + x) ∘ (fun x => a * x) := rfl
      rw [hcomp, image_comp, image_mul_left_Icc ha hle, image_const_add_Icc, mul_add, ← pow_succ',
        add_assoc]

/-- Construction intervals are closed. -/
theorem isClosed_cantorInterval (ha : 0 ≤ a) (w : List Bool) : IsClosed (cantorInterval a w) := by
  rw [cantorInterval_eq_Icc ha]
  exact isClosed_Icc

/-- Every construction interval lies in `[0, 1]`. -/
theorem cantorInterval_subset_Icc (ha₀ : 0 ≤ a) (ha : a ≤ 1) (w : List Bool) :
    cantorInterval a w ⊆ Icc 0 1 := by
  induction w with
  | nil => exact subset_rfl
  | cons b w ih =>
    rw [cantorInterval_cons]
    rintro _ ⟨x, hx, rfl⟩
    exact cantorMap_mem_Icc ha₀ ha b (ih hx)

/-- A construction interval of level `n` lies in the closed ball of radius `a^n` about each of its
points. -/
theorem cantorInterval_subset_closedBall (ha : 0 ≤ a) {w : List Bool} {x : ℝ}
    (hx : x ∈ cantorInterval a w) : cantorInterval a w ⊆ closedBall x (a ^ w.length) := by
  rw [cantorInterval_eq_Icc ha] at hx ⊢
  intro y hy
  rw [mem_closedBall, Real.dist_eq, abs_le]
  constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- The points of level `n` are the points of the construction intervals of level `n`. -/
theorem mem_cantorLevel {n : ℕ} {x : ℝ} :
    x ∈ cantorLevel a n ↔ ∃ w : List Bool, w.length = n ∧ x ∈ cantorInterval a w := by
  simp [cantorLevel]

/-- The level `0` is `[0, 1]`. -/
@[simp]
theorem cantorLevel_zero (a : ℝ) : cantorLevel a 0 = Icc 0 1 := by
  ext x
  simp [mem_cantorLevel]

/-- The level `n + 1` is the union of the images of level `n` under the two similarities. -/
theorem cantorLevel_succ (a : ℝ) (n : ℕ) :
    cantorLevel a (n + 1) =
      (fun x => a * x) '' cantorLevel a n ∪ (fun x => 1 - a + a * x) '' cantorLevel a n := by
  ext x
  simp only [mem_union, mem_image, mem_cantorLevel]
  constructor
  · rintro ⟨w, hw, hx⟩
    obtain ⟨b, v, rfl⟩ := List.exists_cons_of_length_eq_add_one hw
    have hv : v.length = n := by simpa using hw
    rw [cantorInterval_cons] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    cases b
    · exact Or.inl ⟨y, ⟨v, hv, hy⟩, rfl⟩
    · exact Or.inr ⟨y, ⟨v, hv, hy⟩, rfl⟩
  · rintro (⟨y, ⟨v, hv, hy⟩, rfl⟩ | ⟨y, ⟨v, hv, hy⟩, rfl⟩)
    · exact ⟨false :: v, by simp [hv], mem_image_of_mem _ hy⟩
    · exact ⟨true :: v, by simp [hv], mem_image_of_mem _ hy⟩

/-- Every level is closed, as a finite union of closed intervals. -/
theorem isClosed_cantorLevel (ha : 0 ≤ a) (n : ℕ) : IsClosed (cantorLevel a n) :=
  (List.finite_length_eq Bool n).isClosed_biUnion fun w _ => isClosed_cantorInterval ha w

/-- A point of the Cantor set lies in a construction interval of every level. -/
theorem mem_symmetricCantorSet {x : ℝ} :
    x ∈ symmetricCantorSet a ↔ ∀ n, ∃ w : List Bool, w.length = n ∧ x ∈ cantorInterval a w := by
  simp only [symmetricCantorSet, mem_iInter, mem_cantorLevel]

/-- The Cantor set lies in every level. -/
theorem symmetricCantorSet_subset_cantorLevel (n : ℕ) : symmetricCantorSet a ⊆ cantorLevel a n :=
  iInter_subset _ n

/-- The Cantor set lies in `[0, 1]`. -/
theorem symmetricCantorSet_subset_Icc (a : ℝ) : symmetricCantorSet a ⊆ Icc 0 1 := by
  simpa using symmetricCantorSet_subset_cantorLevel (a := a) 0

/-- The Cantor set is closed. -/
theorem isClosed_symmetricCantorSet (ha : 0 ≤ a) : IsClosed (symmetricCantorSet a) :=
  isClosed_iInter (isClosed_cantorLevel ha)

/-- At every level, the interval indexed by the all-`false` word contains `0`. -/
theorem zero_mem_cantorInterval_replicate (a : ℝ) (n : ℕ) :
    (0 : ℝ) ∈ cantorInterval a (List.replicate n false) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, cantorInterval_cons]
    exact ⟨0, ih, by simp [cantorMap]⟩

/-- At every level, the interval indexed by the all-`true` word contains `1`. -/
theorem one_mem_cantorInterval_replicate (a : ℝ) (n : ℕ) :
    (1 : ℝ) ∈ cantorInterval a (List.replicate n true) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, cantorInterval_cons]
    exact ⟨1, ih, by simp [cantorMap]⟩

/-- The point `0` lies in the Cantor set. -/
theorem zero_mem_symmetricCantorSet (a : ℝ) : (0 : ℝ) ∈ symmetricCantorSet a :=
  mem_symmetricCantorSet.2 fun n =>
    ⟨_, List.length_replicate, zero_mem_cantorInterval_replicate a n⟩

/-- The point `1` lies in the Cantor set. -/
theorem one_mem_symmetricCantorSet (a : ℝ) : (1 : ℝ) ∈ symmetricCantorSet a :=
  mem_symmetricCantorSet.2 fun n =>
    ⟨_, List.length_replicate, one_mem_cantorInterval_replicate a n⟩

/-- For `0 ≤ a`, points in the two respective images of `[0, 1]` are at least `1 - 2a` apart. -/
theorem one_sub_two_mul_le_abs_sub_cantorMap (ha₀ : 0 ≤ a) {b c : Bool} (hbc : b ≠ c) {x y : ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    1 - 2 * a ≤ |cantorMap a b x - cantorMap a c y| := by
  obtain ⟨hx0, hx1⟩ := hx
  obtain ⟨hy0, hy1⟩ := hy
  cases b <;> cases c
  · exact absurd rfl hbc
  · show 1 - 2 * a ≤ |a * x - (1 - a + a * y)|
    rw [abs_sub_comm]
    exact le_trans (by nlinarith) (le_abs_self _)
  · show 1 - 2 * a ≤ |1 - a + a * x - a * y|
    exact le_trans (by nlinarith) (le_abs_self _)
  · exact absurd rfl hbc

/-- Distinct construction intervals of level `n + 1` are separated by gaps of length at least
`(1 - 2a) a^n`. -/
theorem le_abs_sub_of_mem_cantorInterval (ha₀ : 0 ≤ a) (ha : a ≤ 1 / 2) {n : ℕ}
    {w v : List Bool} (hw : w.length = n + 1) (hv : v.length = n + 1) (hwv : w ≠ v) {x y : ℝ}
    (hx : x ∈ cantorInterval a w) (hy : y ∈ cantorInterval a v) :
    (1 - 2 * a) * a ^ n ≤ |x - y| := by
  have ha1 : a ≤ 1 := by linarith
  induction n using Nat.strong_induction_on generalizing w v x y with
  | _ n ih =>
    obtain ⟨b, w, rfl⟩ := List.exists_cons_of_length_eq_add_one hw
    obtain ⟨c, v, rfl⟩ := List.exists_cons_of_length_eq_add_one hv
    have hw' : w.length = n := by simpa using hw
    have hv' : v.length = n := by simpa using hv
    rw [cantorInterval_cons] at hx hy
    obtain ⟨x, hx, rfl⟩ := hx
    obtain ⟨y, hy, rfl⟩ := hy
    by_cases hbc : b = c
    · subst hbc
      have hwv' : w ≠ v := fun h => hwv (h ▸ rfl)
      cases n with
      | zero =>
        exact absurd ((List.length_eq_zero_iff.1 hw').trans (List.length_eq_zero_iff.1 hv').symm)
          hwv'
      | succ m =>
        have h := ih m (Nat.lt_succ_self m) hw' hv' hwv' hx hy
        have hsub : cantorMap a b x - cantorMap a b y = a * (x - y) := by
          cases b <;> simp only [cantorMap] <;> ring
        rw [hsub, abs_mul, abs_of_nonneg ha₀, pow_succ']
        calc (1 - 2 * a) * (a * a ^ m) = a * ((1 - 2 * a) * a ^ m) := by ring
          _ ≤ a * |x - y| := mul_le_mul_of_nonneg_left h ha₀
    · have h := one_sub_two_mul_le_abs_sub_cantorMap ha₀ hbc
        (cantorInterval_subset_Icc ha₀ ha1 w hx) (cantorInterval_subset_Icc ha₀ ha1 v hy)
      calc (1 - 2 * a) * a ^ n ≤ (1 - 2 * a) * 1 :=
            mul_le_mul_of_nonneg_left (pow_le_one₀ ha₀ ha1) (by linarith)
        _ = 1 - 2 * a := mul_one _
        _ ≤ _ := h

/-- Distinct construction intervals of the same level are disjoint. -/
theorem disjoint_cantorInterval (ha₀ : 0 < a) (ha : a < 1 / 2) {w v : List Bool}
    (hlen : w.length = v.length) (hwv : w ≠ v) :
    Disjoint (cantorInterval a w) (cantorInterval a v) := by
  rw [Set.disjoint_left]
  intro x hx hy
  cases hn : w.length with
  | zero =>
    exact hwv ((List.length_eq_zero_iff.1 hn).trans
      (List.length_eq_zero_iff.1 (hlen.symm.trans hn)).symm)
  | succ n =>
    have h := le_abs_sub_of_mem_cantorInterval ha₀.le ha.le hn (hlen.symm.trans hn) hwv hx hy
    rw [sub_self, abs_zero] at h
    have : 0 < (1 - 2 * a) * a ^ n := mul_pos (by linarith) (pow_pos ha₀ n)
    linarith

/-- A point lies in at most one construction interval of each level. -/
theorem eq_of_mem_cantorInterval (ha₀ : 0 < a) (ha : a < 1 / 2) {w v : List Bool}
    (hlen : w.length = v.length) {x : ℝ} (hw : x ∈ cantorInterval a w)
    (hv : x ∈ cantorInterval a v) : w = v := by
  by_contra h
  exact disjoint_left.1 (disjoint_cantorInterval ha₀ ha hlen h) hw hv

end IntervalAPI

variable {a : ℝ}

/-! ## The critical exponent -/

/-- The exponent `log 2 / log (1/a)` is positive for `0 < a < 1`. -/
theorem log_two_div_log_inv_pos (ha₀ : 0 < a) (ha : a < 1) : 0 < Real.log 2 / Real.log a⁻¹ :=
  div_pos (Real.log_pos one_lt_two) (Real.log_pos ((one_lt_inv₀ ha₀).2 ha))

/-- With `s = log 2 / log (1/a)`, `a^s = 1/2`. -/
theorem rpow_log_two_div_log_inv (ha₀ : 0 < a) (ha : a < 1) :
    a ^ (Real.log 2 / Real.log a⁻¹) = 2⁻¹ := by
  have hlog : Real.log a ≠ 0 := (Real.log_neg ha₀ ha).ne
  have h : Real.log a * (Real.log 2 / Real.log a⁻¹) = -Real.log 2 := by
    rw [Real.log_inv]
    field_simp
  rw [Real.rpow_def_of_pos ha₀, h, Real.exp_neg, Real.exp_log two_pos]

/-- With `s = log 2 / log (1/a)`, `(a^n)^s = 2^{-n}`. -/
theorem pow_rpow_log_two_div_log_inv (ha₀ : 0 < a) (ha : a < 1) (n : ℕ) :
    (a ^ n) ^ (Real.log 2 / Real.log a⁻¹) = 2⁻¹ ^ n := by
  rw [← Real.rpow_pow_comm ha₀.le, rpow_log_two_div_log_inv ha₀ ha]

/-! ## The Cantor upper bound -/

/-! ## The Cantor measure -/

/-- The binary series `ω ↦ ∑ⱼ ωⱼ (1 - a) a^j` takes values in the Cantor set for `0 ≤ a < 1`. -/
def cantorCode (a : ℝ) (ω : ℕ → Bool) : ℝ :=
  ∑' j, if ω j then (1 - a) * a ^ j else 0

/-- The terms of the coding series are non-negative. -/
theorem cantorCode_term_nonneg (ha₀ : 0 ≤ a) (ha : a ≤ 1) (ω : ℕ → Bool) (j : ℕ) :
    0 ≤ if ω j then (1 - a) * a ^ j else 0 := by
  split_ifs
  · exact mul_nonneg (by linarith) (pow_nonneg ha₀ j)
  · exact le_rfl

/-- The terms of the coding series are bounded by a geometric series. -/
theorem cantorCode_term_le (ha₀ : 0 ≤ a) (ha : a ≤ 1) (ω : ℕ → Bool) (j : ℕ) :
    (if ω j then (1 - a) * a ^ j else 0) ≤ (1 - a) * a ^ j := by
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (by linarith) (pow_nonneg ha₀ j)

/-- The coding series converges. -/
theorem summable_cantorCode (ha₀ : 0 ≤ a) (ha : a < 1) (ω : ℕ → Bool) :
    Summable fun j => if ω j then (1 - a) * a ^ j else 0 :=
  Summable.of_nonneg_of_le (cantorCode_term_nonneg ha₀ ha.le ω) (cantorCode_term_le ha₀ ha.le ω)
    ((summable_geometric_of_lt_one ha₀ ha).mul_left _)

/-- The coding map takes values in `[0, 1]`. -/
theorem cantorCode_mem_Icc (ha₀ : 0 ≤ a) (ha : a < 1) (ω : ℕ → Bool) :
    cantorCode a ω ∈ Icc (0 : ℝ) 1 := by
  refine ⟨tsum_nonneg (cantorCode_term_nonneg ha₀ ha.le ω), ?_⟩
  calc cantorCode a ω ≤ ∑' j : ℕ, (1 - a) * a ^ j :=
        Summable.tsum_le_tsum (cantorCode_term_le ha₀ ha.le ω) (summable_cantorCode ha₀ ha ω)
          ((summable_geometric_of_lt_one ha₀ ha).mul_left _)
    _ = 1 := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one ha₀ ha, mul_inv_cancel₀ (by linarith)]

/-- The coding map intertwines the shift with the similarity of the first letter. -/
theorem cantorCode_eq (ha₀ : 0 ≤ a) (ha : a < 1) (ω : ℕ → Bool) :
    cantorCode a ω = cantorMap a (ω 0) (cantorCode a fun j => ω (j + 1)) := by
  rw [cantorCode, (summable_cantorCode ha₀ ha ω).tsum_eq_zero_add, cantorCode]
  have h : ∀ j : ℕ, (if ω (j + 1) then (1 - a) * a ^ (j + 1) else 0) =
      a * (if ω (j + 1) then (1 - a) * a ^ j else 0) := by
    intro j
    split_ifs <;> ring
  simp_rw [h, tsum_mul_left]
  cases h0 : ω 0 <;> simp [cantorMap]

/-- The coding map sends the sequences starting with `w` into the construction interval `w`. -/
theorem cantorCode_mem_cantorInterval (ha₀ : 0 ≤ a) (ha : a < 1) (n : ℕ) (ω : ℕ → Bool) :
    cantorCode a ω ∈ cantorInterval a (List.ofFn fun i : Fin n => ω i) := by
  induction n generalizing ω with
  | zero => simpa using cantorCode_mem_Icc ha₀ ha ω
  | succ n ih =>
    rw [List.ofFn_succ, cantorInterval_cons, cantorCode_eq ha₀ ha]
    simp only [Fin.val_zero, Fin.val_succ]
    exact mem_image_of_mem _ (ih fun j => ω (j + 1))

/-- The coding map takes values in the Cantor set. -/
theorem cantorCode_mem_symmetricCantorSet (ha₀ : 0 ≤ a) (ha : a < 1) (ω : ℕ → Bool) :
    cantorCode a ω ∈ symmetricCantorSet a :=
  mem_symmetricCantorSet.2 fun n =>
    ⟨_, List.length_ofFn, cantorCode_mem_cantorInterval ha₀ ha n ω⟩

/-- The coding map is continuous. -/
theorem continuous_cantorCode (ha₀ : 0 ≤ a) (ha : a < 1) : Continuous (cantorCode a) := by
  show Continuous fun ω : ℕ → Bool => ∑' j, if ω j then (1 - a) * a ^ j else 0
  refine continuous_tsum (u := fun j => (1 - a) * a ^ j) (fun j => ?_)
    ((summable_geometric_of_lt_one ha₀ ha).mul_left _) (fun j ω => ?_)
  · exact (continuous_of_discreteTopology
      (f := fun b : Bool => if b then (1 - a) * a ^ j else 0)).comp (continuous_apply j)
  · rw [Real.norm_eq_abs, abs_of_nonneg (cantorCode_term_nonneg ha₀ ha.le ω j)]
    exact cantorCode_term_le ha₀ ha.le ω j

-- Modified for Mathlib v4.37.1 to use the uniform measure API.
def fairCoin : Measure Bool := Measure.uniformOfFinset Finset.univ

instance fairCoin_probability : IsProbabilityMeasure fairCoin := by
  constructor
  norm_num [fairCoin, Measure.uniformOfFinset_apply]
  exact ENNReal.div_self (by norm_num) (by simp)

/-- The product of fair coin measures on `ℕ → Bool`. -/
def cantorCoinMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ => fairCoin

/-- The product of fair coin measures is a probability measure. -/
instance : IsProbabilityMeasure cantorCoinMeasure := by
  unfold cantorCoinMeasure
  infer_instance

/-- The sequences starting with a word of length `n` have probability `2^{-n}`. -/
theorem cantorCoinMeasure_pi (w : List Bool) :
    cantorCoinMeasure (Set.pi (Finset.range w.length : Set ℕ) fun i => {w.getD i false}) =
      2⁻¹ ^ w.length := by
  rw [cantorCoinMeasure, Measure.infinitePi_pi _ (fun i _ => measurableSet_singleton _)]
  simp [fairCoin]

/-- The Cantor measure with ratio `a`: the image of the product of fair coin measures on
`ℕ → Bool` under the coding map `cantorCode a`. -/
def cantorMeasure (a : ℝ) : Measure ℝ :=
  cantorCoinMeasure.map (cantorCode a)

/-- The Cantor measure is a probability measure. -/
theorem isProbabilityMeasure_cantorMeasure (ha₀ : 0 ≤ a) (ha : a < 1) :
    IsProbabilityMeasure (cantorMeasure a) := by
  unfold cantorMeasure
  apply (Measure.isProbabilityMeasure_map_iff
    (continuous_cantorCode ha₀ ha).measurable.aemeasurable).mpr
  infer_instance

/-- The Cantor measure of a Borel set is the probability of its preimage under the coding map. -/
theorem cantorMeasure_apply (ha₀ : 0 ≤ a) (ha : a < 1) {E : Set ℝ} (hE : MeasurableSet E) :
    cantorMeasure a E = cantorCoinMeasure (cantorCode a ⁻¹' E) :=
  Measure.map_apply (continuous_cantorCode ha₀ ha).measurable hE

/-- The Cantor measure is concentrated on the Cantor set. -/
theorem cantorMeasure_compl_symmetricCantorSet (ha₀ : 0 ≤ a) (ha : a < 1) :
    cantorMeasure a (symmetricCantorSet a)ᶜ = 0 := by
  have h : cantorCode a ⁻¹' (symmetricCantorSet a)ᶜ = ∅ :=
    eq_empty_of_forall_notMem fun ω hω => hω (cantorCode_mem_symmetricCantorSet ha₀ ha ω)
  rw [cantorMeasure_apply ha₀ ha (isClosed_symmetricCantorSet ha₀).measurableSet.compl, h,
    measure_empty]

/-- The Cantor set has full Cantor measure. -/
theorem cantorMeasure_symmetricCantorSet (ha₀ : 0 ≤ a) (ha : a < 1) :
    cantorMeasure a (symmetricCantorSet a) = 1 := by
  have := isProbabilityMeasure_cantorMeasure ha₀ ha
  exact (prob_compl_eq_zero_iff (isClosed_symmetricCantorSet ha₀).measurableSet).1
    (cantorMeasure_compl_symmetricCantorSet ha₀ ha)

/-- A sequence starts with the word `w` if and only if it agrees with `w` letter by letter. -/
theorem ofFn_eq_iff_forall_getD {ω : ℕ → Bool} {w : List Bool} :
    (List.ofFn fun i : Fin w.length => ω i) = w ↔ ∀ i < w.length, ω i = w.getD i false := by
  constructor
  · intro h i hi
    conv_rhs => rw [← h]
    simp [hi]
  · intro h
    refine List.ext_getElem (by simp) fun i h1 h2 => ?_
    rw [List.getElem_ofFn, h i h2, List.getD_eq_getElem _ _ h2]

/-- For `0 < a < 1/2` the coding map sends exactly the sequences starting with `w` into the
construction interval `w`. -/
theorem cantorCode_preimage_cantorInterval (ha₀ : 0 < a) (ha : a < 1 / 2) (w : List Bool) :
    cantorCode a ⁻¹' cantorInterval a w =
      Set.pi (Finset.range w.length : Set ℕ) fun i => {w.getD i false} := by
  ext ω
  simp only [mem_preimage, Set.mem_pi, Finset.coe_range, mem_Iio, mem_singleton_iff]
  have hmem := cantorCode_mem_cantorInterval ha₀.le (by linarith) w.length ω
  rw [← ofFn_eq_iff_forall_getD]
  constructor
  · intro h
    exact eq_of_mem_cantorInterval ha₀ ha (by simp) hmem h
  · intro h
    rwa [h] at hmem

/-- Each construction interval of level `n` has Cantor measure `2^{-n}`. -/
theorem cantorMeasure_cantorInterval (ha₀ : 0 < a) (ha : a < 1 / 2) (w : List Bool) :
    cantorMeasure a (cantorInterval a w) = 2⁻¹ ^ w.length := by
  rw [cantorMeasure_apply ha₀.le (by linarith) (isClosed_cantorInterval ha₀.le w).measurableSet,
    cantorCode_preimage_cantorInterval ha₀ ha, cantorCoinMeasure_pi]

/-- A ball of radius `r` with `2r ≤ (1 - 2a) a^n` meets at most one construction interval of level
`n + 1`, so its Cantor measure is at most `2^{-(n+1)}`. -/
theorem cantorMeasure_ball_le_of_le (ha₀ : 0 < a) (ha : a < 1 / 2) {n : ℕ} (x : ℝ) {r : ℝ}
    (hr : 2 * r ≤ (1 - 2 * a) * a ^ n) : cantorMeasure a (ball x r) ≤ 2⁻¹ ^ (n + 1) := by
  set C := symmetricCantorSet a
  have hC := cantorMeasure_compl_symmetricCantorSet ha₀.le (by linarith : a < 1)
  calc cantorMeasure a (ball x r) ≤ cantorMeasure a (ball x r ∩ C ∪ Cᶜ) :=
        measure_mono fun z hz => by
          by_cases h : z ∈ C
          exacts [Or.inl ⟨hz, h⟩, Or.inr h]
    _ ≤ cantorMeasure a (ball x r ∩ C) + cantorMeasure a Cᶜ := measure_union_le _ _
    _ = cantorMeasure a (ball x r ∩ C) := by rw [hC, add_zero]
    _ ≤ 2⁻¹ ^ (n + 1) := ?_
  rcases (ball x r ∩ C).eq_empty_or_nonempty with h | ⟨y, hyb, hyC⟩
  · simp [h]
  obtain ⟨w, hw, hyw⟩ := mem_symmetricCantorSet.1 hyC (n + 1)
  calc cantorMeasure a (ball x r ∩ C) ≤ cantorMeasure a (cantorInterval a w) := measure_mono ?_
    _ = 2⁻¹ ^ (n + 1) := by rw [cantorMeasure_cantorInterval ha₀ ha, hw]
  rintro z ⟨hzb, hzC⟩
  obtain ⟨v, hv, hzv⟩ := mem_symmetricCantorSet.1 hzC (n + 1)
  by_contra hzw
  have hwv : w ≠ v := by
    rintro rfl
    exact hzw hzv
  have h1 := le_abs_sub_of_mem_cantorInterval ha₀.le ha.le hw hv hwv hyw hzv
  rw [mem_ball, Real.dist_eq] at hyb hzb
  have h2 : |y - z| < 2 * r := by
    calc |y - z| ≤ |y - x| + |x - z| := abs_sub_le y x z
      _ < r + r := by
        rw [abs_sub_comm x z]
        exact add_lt_add hyb hzb
      _ = 2 * r := by ring
  linarith

/-- The ball bound for the Cantor measure: `μ(B(x, r)) ≤ (2 / (1 - 2a))^s r^s` for every centre `x`
and every radius `r > 0`, where `s = log 2 / log (1/a)`. -/
theorem cantorMeasure_ball_le (ha₀ : 0 < a) (ha : a < 1 / 2) (x : ℝ) {r : ℝ} (hr : 0 < r) :
    cantorMeasure a (ball x r) ≤
      ENNReal.ofReal ((2 / (1 - 2 * a)) ^ (Real.log 2 / Real.log a⁻¹)) *
        ENNReal.ofReal r ^ (Real.log 2 / Real.log a⁻¹) := by
  have ha1 : a < 1 := by linarith
  have hs := log_two_div_log_inv_pos ha₀ ha1
  set s := Real.log 2 / Real.log a⁻¹ with hs_def
  have h12a : 0 < 1 - 2 * a := by linarith
  have hc0 : 0 < 2 / (1 - 2 * a) := div_pos two_pos h12a
  have := isProbabilityMeasure_cantorMeasure ha₀.le ha1
  rw [ENNReal.ofReal_rpow_of_pos hr, ← ENNReal.ofReal_mul (Real.rpow_nonneg hc0.le s),
    ← Real.mul_rpow hc0.le hr.le]
  have hcr : ∀ t : ℝ, (1 - 2 * a) * t < 2 * r → t ≤ 2 / (1 - 2 * a) * r := by
    intro t ht
    rw [div_mul_eq_mul_div, le_div_iff₀ h12a]
    linarith
  have hex : ∃ k : ℕ, (1 - 2 * a) * a ^ k < 2 * r := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < 2 * r / (1 - 2 * a) by positivity) ha1
    exact ⟨k, by rwa [lt_div_iff₀ h12a, mul_comm] at hk⟩
  classical
  rcases hk : Nat.find hex with _ | m
  · have h := Nat.find_spec hex
    rw [hk, pow_zero, mul_one] at h
    calc cantorMeasure a (ball x r) ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal ((2 / (1 - 2 * a) * r) ^ s) :=
        ENNReal.ofReal_le_ofReal (Real.one_le_rpow (hcr 1 (by linarith)) hs.le)
  · have h1 := Nat.find_spec hex
    rw [hk] at h1
    have h2 : 2 * r ≤ (1 - 2 * a) * a ^ m :=
      not_lt.1 (Nat.find_min hex (by rw [hk]; exact Nat.lt_succ_self m))
    calc cantorMeasure a (ball x r) ≤ 2⁻¹ ^ (m + 1) := cantorMeasure_ball_le_of_le ha₀ ha x h2
      _ = ENNReal.ofReal ((a ^ (m + 1)) ^ s) := by
        rw [pow_rpow_log_two_div_log_inv ha₀ ha1, ENNReal.ofReal_pow (by norm_num),
          ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
      _ ≤ ENNReal.ofReal ((2 / (1 - 2 * a) * r) ^ s) :=
        ENNReal.ofReal_le_ofReal
          (Real.rpow_le_rpow (pow_nonneg ha₀.le _) (hcr _ h1) hs.le)

/-- A ball about a point of a construction interval of level `n` with radius larger than `a^n`
contains that interval, so its Cantor measure is at least `2^{-n}`. -/
theorem cantorMeasure_ball_ge_of_mem (ha₀ : 0 < a) (ha : a < 1 / 2) {w : List Bool} {x r : ℝ}
    (hx : x ∈ cantorInterval a w) (hr : a ^ w.length < r) :
    2⁻¹ ^ w.length ≤ cantorMeasure a (ball x r) := by
  rw [← cantorMeasure_cantorInterval ha₀ ha w]
  exact measure_mono
    ((cantorInterval_subset_closedBall ha₀.le hx).trans (closedBall_subset_ball hr))

/-- The lower ball bound for the Cantor measure: `r^s ≤ 2 μ(B(x, r))` for every `x` in the Cantor
set and `0 < r ≤ 1`, where `s = log 2 / log (1/a)`. -/
theorem rpow_le_two_mul_cantorMeasure_ball (ha₀ : 0 < a) (ha : a < 1 / 2) {x : ℝ}
    (hx : x ∈ symmetricCantorSet a) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ENNReal.ofReal r ^ (Real.log 2 / Real.log a⁻¹) ≤ 2 * cantorMeasure a (ball x r) := by
  have ha1 : a < 1 := by linarith
  have hs := log_two_div_log_inv_pos ha₀ ha1
  set s := Real.log 2 / Real.log a⁻¹ with hs_def
  have hex : ∃ k : ℕ, a ^ k < r := exists_pow_lt_of_lt_one hr ha1
  classical
  rcases hk : Nat.find hex with _ | m
  · have h := Nat.find_spec hex
    rw [hk, pow_zero] at h
    linarith
  · have h1 := Nat.find_spec hex
    rw [hk] at h1
    have h2 : r ≤ a ^ m := not_lt.1 (Nat.find_min hex (by rw [hk]; exact Nat.lt_succ_self m))
    obtain ⟨w, hw, hxw⟩ := mem_symmetricCantorSet.1 hx (m + 1)
    have hmass := cantorMeasure_ball_ge_of_mem ha₀ ha hxw (by rwa [hw])
    rw [hw] at hmass
    have h2inv : (2 : ℝ≥0∞) * 2⁻¹ = 1 := ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top
    calc ENNReal.ofReal r ^ s = ENNReal.ofReal (r ^ s) := ENNReal.ofReal_rpow_of_pos hr
      _ ≤ ENNReal.ofReal ((a ^ m) ^ s) :=
        ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hr.le h2 hs.le)
      _ = 2⁻¹ ^ m := by
        rw [pow_rpow_log_two_div_log_inv ha₀ ha1, ENNReal.ofReal_pow (by norm_num),
          ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
      _ = 2 * 2⁻¹ * 2⁻¹ ^ m := by rw [h2inv, one_mul]
      _ = 2 * 2⁻¹ ^ (m + 1) := by ring
      _ ≤ 2 * cantorMeasure a (ball x r) := by gcongr

end GeometricMeasureTheory
