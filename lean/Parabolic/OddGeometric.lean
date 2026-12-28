-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddAlgebra
public import Parabolic.OddPrimitive
public import Parabolic.OddRaw
public import Parabolic.BumpSum

@[expose] public section
noncomputable section
namespace Parabolic.Odd

variable {d : ℕ} {I : Finset ℤ} {i : ℤ} {H F : ℤ → Point d → ℝ} {B : ℝ}

/-- A geometric combination of unit profiles, with the same coordinates in every term. -/
def geometricMix (J : Finset ℤ) (H : ℤ → Point d → ℝ) (i : ℤ) (z : Point d) : ℝ :=
  ∑ j ∈ J, bumpWeight i j * H j z

/-- The antisymmetric combination uses the current and coarser levels. -/
def antiMix (I : Finset ℤ) (H : ℤ → Point d → ℝ) (i : ℤ) : Point d → ℝ :=
  geometricMix (I.filter fun j => j ≤ i) H i

/-- The symmetric combination uses the current and finer levels. -/
def symmMix (I : Finset ℤ) (H : ℤ → Point d → ℝ) (i : ℤ) : Point d → ℝ :=
  geometricMix (I.filter fun j => i ≤ j) H i

theorem mix_weight_pos (i j : ℤ) : 0 < bumpWeight i j := by
  unfold bumpWeight
  positivity

theorem mix_weight_le {J : Finset ℤ} (h : (∀ j ∈ J, j ≤ i) ∨ (∀ j ∈ J, i ≤ j)) :
    ∑ j ∈ J, |bumpWeight i j| ≤ 2 := by
  have hinj : Set.InjOn (fun j => (i - j).natAbs) (↑J : Set ℤ) := by
    intro j hj k hk he
    dsimp at he
    rcases h with h | h <;> have := h j hj <;> have := h k hk <;> omega
  simp_rw [abs_of_nonneg (bumpWeight_nonneg _ _), bumpWeight]
  rw [← Finset.sum_image hinj]
  exact (summable_geometric_two.sum_le_tsum _ (fun _ _ => by positivity)).trans_eq
    tsum_geometric_two

theorem antiMix_block (hB : 0 ≤ B) (h : ∀ j ∈ I, SmoothBlock B (H j)) (i : ℤ) :
    SmoothBlock (2 * B) (antiMix I H i) :=
  SmoothBlock.linear_combination hB (fun j hj => h j (Finset.mem_filter.mp hj).1)
    (mix_weight_le (.inl fun _ hj => (Finset.mem_filter.mp hj).2))

theorem symmMix_block (hB : 0 ≤ B) (h : ∀ j ∈ I, SmoothBlock B (H j)) (i : ℤ) :
    SmoothBlock (2 * B) (symmMix I H i) :=
  SmoothBlock.linear_combination hB (fun j hj => h j (Finset.mem_filter.mp hj).1)
    (mix_weight_le (.inr fun _ hj => (Finset.mem_filter.mp hj).2))

theorem geometricMix_zero {z : Point d} (hz : ∀ j ∈ I, H j z = 0) (i : ℤ) :
    geometricMix I H i z = 0 :=
  Finset.sum_eq_zero fun j hj => by rw [hz j hj, mul_zero]

theorem antiMix_zero {z : Point d} (hz : ∀ j ∈ I, H j z = 0) (i : ℤ) :
    antiMix I H i z = 0 :=
  geometricMix_zero (fun j hj => hz j (Finset.mem_filter.mp hj).1) i

theorem symmMix_zero {z : Point d} (hz : ∀ j ∈ I, H j z = 0) (i : ℤ) :
    symmMix I H i z = 0 :=
  geometricMix_zero (fun j hj => hz j (Finset.mem_filter.mp hj).1) i

theorem antiMix_tsupport {S : Set (Point d)} (hS : IsClosed S)
    (h : ∀ j ∈ I, Function.support (H j) ⊆ S) (i : ℤ) :
    tsupport (antiMix I H i) ⊆ S := by
  refine closure_minimal ?_ hS
  intro z hz
  by_contra hn
  exact hz (antiMix_zero (fun j hj => by_contra fun hne => hn (h j hj hne)) i)

theorem symmMix_tsupport {S : Set (Point d)} (hS : IsClosed S)
    (h : ∀ j ∈ I, Function.support (H j) ⊆ S) (i : ℤ) :
    tsupport (symmMix I H i) ⊆ S := by
  refine closure_minimal ?_ hS
  intro z hz
  by_contra hn
  exact hz (symmMix_zero (fun j hj => by_contra fun hne => hn (h j hj hne)) i)

theorem geometricMix_spatialOdd (ho : ∀ j ∈ I, spatialOdd (H j)) (i : ℤ) :
    spatialOdd (geometricMix I H i) := by
  intro x t
  rw [geometricMix, geometricMix, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j hj => by rw [ho j hj, mul_neg]

theorem antiMix_spatialOdd (ho : ∀ j ∈ I, spatialOdd (H j)) (i : ℤ) :
    spatialOdd (antiMix I H i) :=
  geometricMix_spatialOdd (fun j hj => ho j (Finset.mem_filter.mp hj).1) i

theorem symmMix_spatialOdd (ho : ∀ j ∈ I, spatialOdd (H j)) (i : ℤ) :
    spatialOdd (symmMix I H i) :=
  geometricMix_spatialOdd (fun j hj => ho j (Finset.mem_filter.mp hj).1) i

theorem geometricMix_odd (h : ∀ j ∈ I, ∀ z, H j (-z) = -H j z) (i : ℤ) (z : Point d) :
    geometricMix I H i (-z) = -geometricMix I H i z := by
  rw [geometricMix, geometricMix, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j hj => by rw [h j hj, mul_neg]

theorem antiMix_odd (h : ∀ j ∈ I, ∀ z, H j (-z) = -H j z) (i : ℤ) (z : Point d) :
    antiMix I H i (-z) = -antiMix I H i z :=
  geometricMix_odd (fun j hj => h j (Finset.mem_filter.mp hj).1) i z

theorem symmMix_odd (h : ∀ j ∈ I, ∀ z, H j (-z) = -H j z) (i : ℤ) (z : Point d) :
    symmMix I H i (-z) = -symmMix I H i z :=
  geometricMix_odd (fun j hj => h j (Finset.mem_filter.mp hj).1) i z

theorem symmMix_even (h : ∀ j ∈ I, ∀ z, H j (-z) = H j z) (i : ℤ) (z : Point d) :
    symmMix I H i (-z) = symmMix I H i z :=
  Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_filter.mp hj).1]

/-! Recurrences and endpoint values of the two combinations. -/

theorem antiMix_step (hi : i ∈ I) (H : ℤ → Point d → ℝ) (z : Point d) :
    antiMix I H i z = H i z + 1 / 2 * antiMix I H (i - 1) z := by
  have he : I.filter (fun j => j ≤ i) = insert i (I.filter fun j => j ≤ i - 1) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hj, hj'⟩
      exact or_iff_not_imp_left.mpr fun hn => ⟨hj, by omega⟩
    · rintro (rfl | ⟨hj, hj'⟩)
      · exact ⟨hi, le_rfl⟩
      · exact ⟨hj, by omega⟩
  unfold antiMix geometricMix
  rw [he, Finset.sum_insert (by simp), show bumpWeight i i = 1 by simp [bumpWeight],
    one_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have h := (Finset.mem_filter.mp hj).2
  rw [bumpWeight, bumpWeight,
    show (i - j).natAbs = (i - 1 - j).natAbs + 1 by omega, pow_succ]
  ring

theorem symmMix_step (hi : i ∈ I) (H : ℤ → Point d → ℝ) (z : Point d) :
    symmMix I H i z = H i z + 1 / 2 * symmMix I H (i + 1) z := by
  have he : I.filter (fun j => i ≤ j) = insert i (I.filter fun j => i + 1 ≤ j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨hj, hj'⟩
      exact or_iff_not_imp_left.mpr fun hn => ⟨hj, by omega⟩
    · rintro (rfl | ⟨hj, hj'⟩)
      · exact ⟨hi, le_rfl⟩
      · exact ⟨hj, by omega⟩
  unfold symmMix geometricMix
  rw [he, Finset.sum_insert (by simp), show bumpWeight i i = 1 by simp [bumpWeight],
    one_mul, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have h := (Finset.mem_filter.mp hj).2
  rw [bumpWeight, bumpWeight,
    show (i - j).natAbs = (i + 1 - j).natAbs + 1 by omega, pow_succ]
  ring

theorem antiMix_before (a b : ℤ) (H : ℤ → Point d → ℝ) (z : Point d) :
    antiMix (Finset.Ico a b) H (a - 1) z = 0 := by
  unfold antiMix geometricMix
  apply Finset.sum_eq_zero
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_Ico] at hj
  omega

theorem symmMix_after (a b : ℤ) (H : ℤ → Point d → ℝ) (z : Point d) :
    symmMix (Finset.Ico a b) H b z = 0 := by
  unfold symmMix geometricMix
  apply Finset.sum_eq_zero
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_Ico] at hj
  omega

private theorem telescope_int {a b : ℤ} (hab : a ≤ b) (f : ℤ → ℝ) :
    ∑ i ∈ Finset.Ico a b, (f (i + 1) - f i) = f b - f a := by
  have hs : ∑ i ∈ Finset.Ico a b, f (i + 1) = ∑ i ∈ Finset.Ioc a b, f i := by
    refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i hi
      simp only [Finset.mem_Ico, Finset.mem_Ioc] at *
      omega
    · intro i _ j _ he
      omega
    · intro i hi
      refine ⟨i - 1, ?_, by omega⟩
      simp only [Finset.mem_Ico, Finset.mem_Ioc] at *
      omega
  have he : insert a (Finset.Ioc a b) = insert b (Finset.Ico a b) := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_Ioc, Finset.mem_Ico]
    omega
  have h := congrArg (fun J : Finset ℤ => ∑ i ∈ J, f i) he
  simp only [Finset.sum_insert (show a ∉ Finset.Ioc a b by simp),
    Finset.sum_insert (show b ∉ Finset.Ico a b by simp)] at h
  rw [Finset.sum_sub_distrib, hs]
  linarith

/-! Physical dilations of the two cancellations. -/

private theorem dilated_cancel_shift (s t : ℝ) {r u : ℝ} (hr : 0 < r) (hu : 0 < u)
    (ht : u ^ (t - 1) = 1 / 2 * u ^ s) (G : Point d → ℝ) (z : Point d) :
    dilated s r (cancel t u G) z =
      dilated s r G z - 1 / 2 * dilated s (r / u) G z := by
  have he : scale u (scale r⁻¹ z) = scale (u / r) z := by
    simp [scale, div_eq_mul_inv, smul_smul, mul_pow, mul_assoc]
  unfold dilated cancel
  rw [ht, he, inv_div, Real.div_rpow hr.le hu.le, Real.rpow_neg hu.le, div_inv_eq_mul]
  ring

theorem dilated_cancel_two (s : ℝ) (i : ℤ) (G : Point d → ℝ) (z : Point d) :
    dilated s (dyadicRadius i) (cancel s 2 G) z =
      dilated s (dyadicRadius i) G z - 1 / 2 * dilated s (dyadicRadius (i + 1)) G z := by
  have he : dyadicRadius (i + 1) = dyadicRadius i / 2 := by
    rw [dyadicRadius, dyadicRadius, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      zpow_neg_one, div_eq_mul_inv]
  rw [he]
  refine dilated_cancel_shift s s (dyadic_pos i) (by norm_num) ?_ G z
  rw [Real.rpow_sub_one (by norm_num : (2 : ℝ) ≠ 0)]
  ring

theorem dilated_cancel_half (s : ℝ) (i : ℤ) (G : Point d → ℝ) (z : Point d) :
    dilated s (dyadicRadius i) (cancel (s + 2) (1 / 2) G) z =
      dilated s (dyadicRadius i) G z - 1 / 2 * dilated s (dyadicRadius (i - 1)) G z := by
  have he : dyadicRadius (i - 1) = dyadicRadius i / (1 / 2) := by
    rw [dyadicRadius, dyadicRadius, show -(i - 1) = -i + 1 by omega,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one]
    ring
  rw [he]
  refine dilated_cancel_shift s (s + 2) (dyadic_pos i) (by norm_num) ?_ G z
  rw [show s + 2 - 1 = 1 + s by ring, Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2),
    Real.rpow_one]

/-- The antisymmetric shift leaves just the last combination at the next finer scale. -/
theorem anti_shift (s : ℝ) {a b : ℤ} (hab : a < b)
    (H : ℤ → Point d → ℝ) (z : Point d) :
    (∑ i ∈ Finset.Ico a b, dilated s (dyadicRadius i) (H i) z) =
      (∑ i ∈ Finset.Ico a b, dilated s (dyadicRadius i)
        (cancel s 2 (antiMix (Finset.Ico a b) H i)) z) +
      1 / 2 * dilated s (dyadicRadius b) (antiMix (Finset.Ico a b) H (b - 1)) z := by
  let G := antiMix (Finset.Ico a b) H
  let T := fun i : ℤ => 1 / 2 * dilated s (dyadicRadius i) (G (i - 1)) z
  have hstep (i : ℤ) (hi : i ∈ Finset.Ico a b) :
      dilated s (dyadicRadius i) (H i) z -
        dilated s (dyadicRadius i) (cancel s 2 (G i)) z = T (i + 1) - T i := by
    rw [dilated_cancel_two]
    simp only [T, add_sub_cancel_right, dilated, G, antiMix_step hi H]
    ring
  have hzero : T a = 0 := by simp [T, dilated, G, antiMix_before]
  have h := (Finset.sum_congr rfl hstep).trans (telescope_int hab.le T)
  rw [Finset.sum_sub_distrib, hzero, sub_zero] at h
  exact sub_eq_iff_eq_add'.mp h

/-- The symmetric shift leaves just the first combination at the preceding coarser scale. -/
theorem symm_shift (s : ℝ) {a b : ℤ} (hab : a < b)
    (H : ℤ → Point d → ℝ) (z : Point d) :
    (∑ i ∈ Finset.Ico a b, dilated s (dyadicRadius i) (H i) z) =
      (∑ i ∈ Finset.Ico a b, dilated s (dyadicRadius i)
        (cancel (s + 2) (1 / 2) (symmMix (Finset.Ico a b) H i)) z) +
      1 / 2 * dilated s (dyadicRadius (a - 1)) (symmMix (Finset.Ico a b) H a) z := by
  let G := symmMix (Finset.Ico a b) H
  let T := fun i : ℤ => 1 / 2 * dilated s (dyadicRadius (i - 1)) (G i) z
  have hstep (i : ℤ) (hi : i ∈ Finset.Ico a b) :
      dilated s (dyadicRadius i) (cancel (s + 2) (1 / 2) (G i)) z -
        dilated s (dyadicRadius i) (H i) z = T (i + 1) - T i := by
    rw [dilated_cancel_half]
    simp only [T, add_sub_cancel_right, dilated, G, symmMix_step hi H]
    ring
  have hzero : T b = 0 := by simp [T, dilated, G, symmMix_after]
  have h := (Finset.sum_congr rfl hstep).trans (telescope_int hab.le T)
  rw [Finset.sum_sub_distrib, hzero, zero_sub] at h
  have h' := congrArg Neg.neg h
  rw [neg_sub, neg_neg] at h'
  exact sub_eq_iff_eq_add'.mp h'

/-! Time derivatives of finite primitive combinations. -/

theorem geometricMix_hasDerivAt
    (hd : ∀ j ∈ I, ∀ x t, HasDerivAt (fun u => F j (x, u)) (H j (x, t)) t)
    (i : ℤ) (x : Space d) (t : ℝ) :
    HasDerivAt (fun u => geometricMix I F i (x, u)) (geometricMix I H i (x, t)) t :=
  HasDerivAt.fun_sum (u := I) (A := fun j u => bumpWeight i j * F j (x, u))
    (A' := fun j => bumpWeight i j * H j (x, t))
    (fun j hj => (hd j hj x t).const_mul (bumpWeight i j))

theorem symmMix_hasDerivAt
    (hd : ∀ j ∈ I, ∀ x t, HasDerivAt (fun u => F j (x, u)) (H j (x, t)) t)
    (i : ℤ) (x : Space d) (t : ℝ) :
    HasDerivAt (fun u => symmMix I F i (x, u)) (symmMix I H i (x, t)) t :=
  geometricMix_hasDerivAt (fun j hj => hd j (Finset.mem_filter.mp hj).1) i x t

theorem cancel_hasDerivAt {P G : Point d → ℝ} (s : ℝ) {a : ℝ} (ha : 0 < a)
    (hd : ∀ x t, HasDerivAt (fun u => P (x, u)) (G (x, t)) t) (x : Space d) (t : ℝ) :
    HasDerivAt (fun u => cancel s a P (x, u)) (cancel (s + 2) a G (x, t)) t := by
  have h := ((hd (a • x) (a ^ 2 * t)).comp t
    ((hasDerivAt_id' t).const_mul (a ^ 2))).const_mul (a ^ (s - 1))
  have he : a ^ (s - 1) * a ^ 2 = a ^ (s + 2 - 1) := by
    rw [← Real.rpow_two, ← Real.rpow_add ha, show s - 1 + 2 = s + 2 - 1 by ring]
  change HasDerivAt (fun u => a ^ (s - 1) * P (scale a (x, u)))
    (a ^ (s - 1) * (G (scale a (x, t)) * (a ^ 2 * 1))) t at h
  rw [mul_one, mul_comm (G _), ← mul_assoc, he] at h
  exact (hd x t).sub h

/-- The symmetric kernel is the time derivative of the cancelled primitive. -/
theorem cancel_symmMix_hasDerivAt (s : ℝ)
    (hd : ∀ j ∈ I, ∀ x t, HasDerivAt (fun u => F j (x, u)) (H j (x, t)) t)
    (i : ℤ) (x : Space d) (t : ℝ) :
    HasDerivAt (fun u => cancel s (1 / 2) (symmMix I F i) (x, u))
      (cancel (s + 2) (1 / 2) (symmMix I H i) (x, t)) t :=
  cancel_hasDerivAt s (by norm_num) (symmMix_hasDerivAt hd i) x t

/-! Uniform bounds for the profiles in the two transformed sums. -/

theorem antiMix_cancel_bounds (s : ℝ) (hB : 0 < B) :
    ∃ A : ℝ, 0 < A ∧ ∀ {d : ℕ} (I : Finset ℤ) (H : ℤ → Point d → ℝ),
      (∀ j ∈ I, SmoothBlock B (H j)) → (∀ j ∈ I, spatialOdd (H j)) →
      (∀ j ∈ I, ∀ z, H j (-z) = -H j z) →
      (∀ j ∈ I, ∀ z, 2 ≤ gauge z → H j z = 0) →
      ∀ i : ℤ, let G := cancel s 2 (antiMix I H i)
        SmoothBlock A G ∧ spatialOdd G ∧ (∀ z, G (-z) = -G z) ∧
        (∀ z, 4 ≤ gauge z → G z = 0) := by
  obtain ⟨A, hA, hc⟩ := exists_cancel_bound (show 0 < 2 * B by positivity) s
    (show (0 : ℝ) < 2 by norm_num)
  refine ⟨A, hA, ?_⟩
  intro d I H hh ho hp hz i
  exact ⟨hc (antiMix_block hB.le hh i), (antiMix_spatialOdd ho i).cancel s 2,
    cancel_odd (antiMix_odd hp i) s 2,
    cancel_two_vanish (fun z h => antiMix_zero (fun j hj => hz j hj z h) i) s⟩

/-- Construct the component primitives once. The same constant controls
the cancelled combinations of the primitives and of their time derivatives. -/
theorem symmMix_cancel_bounds (d : ℕ) (s : ℝ) (hB : 0 < B) :
    ∃ A : ℝ, 0 < A ∧ ∀ (I : Finset ℤ) (H : ℤ → Point d → ℝ),
      (∀ j ∈ I, SmoothBlock B (H j)) → (∀ j ∈ I, spatialOdd (H j)) →
      (∀ j ∈ I, ∀ z, H j (-z) = H j z) →
      (∀ j ∈ I, ∀ z, 2 ≤ gauge z → H j z = 0) →
      ∃ F : ℤ → Point d → ℝ, ∀ i : ℤ,
        let P := cancel s (1 / 2) (symmMix I F i)
        let G := cancel (s + 2) (1 / 2) (symmMix I H i)
        SmoothBlock A P ∧ spatialOdd P ∧ (∀ z, P (-z) = -P z) ∧
        (∀ z, 4 ≤ gauge z → P z = 0) ∧
        SmoothBlock A G ∧ spatialOdd G ∧ (∀ z, G (-z) = G z) ∧
        (∀ z, 4 ≤ gauge z → G z = 0) ∧
        ∀ x t, HasDerivAt (fun u => P (x, u)) (G (x, t)) t := by
  obtain ⟨C, hC, hprim⟩ := odd_primitive d hB
  obtain ⟨A, hA, hc⟩ := exists_cancel_bound (show 0 < 2 * C by positivity) s
    (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨D, hD, hd⟩ := exists_cancel_bound (show 0 < 2 * B by positivity) (s + 2)
    (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨max A D, hA.trans_le (le_max_left _ _), ?_⟩
  intro I H hh ho hp hz
  choose! F hf hfo hfp hfz hder using
    fun j hj => hprim (H j) (hh j hj) (ho j hj) (hp j hj) (hz j hj)
  refine ⟨F, ?_⟩
  intro i
  exact ⟨(hc (symmMix_block hC.le hf i)).mono (le_max_left _ _),
    (symmMix_spatialOdd hfo i).cancel s _, cancel_odd (symmMix_odd hfp i) s _,
    cancel_half_vanish (fun z h => symmMix_zero (fun j hj => hfz j hj z h) i) s,
    (hd (symmMix_block hB.le hh i)).mono (le_max_right _ _),
    (symmMix_spatialOdd ho i).cancel (s + 2) _, cancel_even (symmMix_even hp i) (s + 2) _,
    cancel_half_vanish (fun z h => symmMix_zero (fun j hj => hz j hj z h) i) (s + 2),
    cancel_symmMix_hasDerivAt s hder i⟩

/-- In particular the endpoint profiles in the two shift identities retain
the original closed annulus and vanish on both of its boundary spheres. -/
theorem raw_mix_bounds (d : ℕ) (s : ℝ) (B : ℕ → ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ K : Point d → ℝ, OddClass s B K →
      ∀ (I : Finset ℤ) (i : ℤ),
        let H := fun j => raw s (dyadicRadius j) K
        let P := antiMix I (fun j => anti (H j)) i
        let G := symmMix I (fun j => symm (H j)) i
        SmoothBlock A P ∧ spatialOdd P ∧ (∀ z, P (-z) = -P z) ∧
        (∀ z, gauge z ≤ 1 / 2 ∨ 2 ≤ gauge z → P z = 0) ∧
        SmoothBlock A G ∧ spatialOdd G ∧ (∀ z, G (-z) = G z) ∧
        (∀ z, gauge z ≤ 1 / 2 ∨ 2 ≤ gauge z → G z = 0) := by
  obtain ⟨A, hA, hraw⟩ := raw_bounds d s B
  refine ⟨2 * A, by positivity, ?_⟩
  intro K hK I i H P G
  have hb (j : ℤ) : SmoothBlock A (H j) := (hraw K hK _ (dyadic_pos j)).1
  have ho (j : ℤ) : spatialOdd (H j) := (hraw K hK _ (dyadic_pos j)).2.1
  have hz (j : ℤ) (z : Point d) : gauge z ≤ 1 / 2 ∨ 2 ≤ gauge z → H j z = 0 :=
    raw_zero s _ K z
  refine ⟨antiMix_block hA.le (fun j _ => (hb j).anti) i,
    antiMix_spatialOdd (fun j _ => (ho j).anti) i,
    antiMix_odd (fun j _ => anti_neg (H j)) i, ?_,
    symmMix_block hA.le (fun j _ => (hb j).symm) i,
    symmMix_spatialOdd (fun j _ => (ho j).symm) i,
    symmMix_even (fun j _ => symm_neg (H j)) i, ?_⟩
  · intro z h
    refine antiMix_zero (I := I) (H := fun j => anti (H j)) (z := z) ?_ i
    intro j _
    rw [anti, hz j z h, hz j (-z) (by rwa [gauge_neg]), sub_zero, zero_div]
  · intro z h
    refine symmMix_zero (I := I) (H := fun j => symm (H j)) (z := z) ?_ i
    intro j _
    rw [symm, hz j z h, hz j (-z) (by rwa [gauge_neg]), add_zero, zero_div]

end Parabolic.Odd
