-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddSelected
public import Parabolic.OddGeometric
public import Parabolic.DisjointMass
public import Parabolic.HOddMass

@[expose] public section
open MeasureTheory Set
open scoped Classical
noncomputable section
namespace Parabolic.Odd.Heis

variable {n : ℕ}

/-- Level-l centers in the closed twelve-fold ball about U at level h. -/
def near (J : ℤ → Finset (Point (n+n))) (h l : ℤ) (U : Point (n+n)) : Finset (Point (n+n)) :=
  (J l).filter fun W => gauge ((groupDiff n) U W) ≤ 12 * dyadicRadius h

def charge (s : ℝ) (J : ℤ → Finset (Point (n+n))) (e : ℤ → Point (n+n) → ℝ)
    (h j : ℤ) (U : Point (n+n)) : ℝ :=
  dyadicRadius j / dyadicRadius h *
    ∑ l ∈ Finset.Icc h j, ∑ W ∈ near J h l U, dyadicRadius l ^ s * e l W

def budget (s : ℝ) (J : ℤ → Finset (Point (n+n))) (e : ℤ → Point (n+n) → ℝ)
    (I : Finset ℤ) (h : ℤ) (U : Point (n+n)) : ℝ :=
  ∑ j ∈ I.filter (fun j => h ≤ j), charge s J e h j U

variable {s C : ℝ} {J : ℤ → Finset (Point (n+n))}
  {e : ℤ → Point (n+n) → ℝ} {I : Finset ℤ} {h l : ℤ}

theorem charge_nonneg {j : ℤ}
    (hc : ∀ i ∈ Finset.Icc h j, i ∈ I) (he : ∀ i ∈ I, ∀ U ∈ J i, 0 ≤ e i U)
    (s : ℝ) (U : Point (n+n)) : 0 ≤ charge s J e h j U := by
  apply mul_nonneg (div_nonneg (dyadic_pos j).le (dyadic_pos h).le)
  refine Finset.sum_nonneg fun i hi => Finset.sum_nonneg fun W hW => ?_
  exact mul_nonneg (Real.rpow_nonneg (dyadic_pos i).le _)
    (he i (hc i hi) W (Finset.mem_filter.mp hW).1)

variable {a b : ℤ}

theorem budget_nonneg (hh : h ∈ Finset.Ico a b)
    (he : ∀ i ∈ Finset.Ico a b, ∀ U ∈ J i, 0 ≤ e i U) (s : ℝ) (U : Point (n+n)) :
    0 ≤ budget s J e (Finset.Ico a b) h U := by
  refine Finset.sum_nonneg fun j hj => charge_nonneg (I := Finset.Ico a b) ?_ he s U
  intro i hi
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc] at hh hj hi ⊢
  omega

/-! First sum in j. Both the row sums and the column sums of the resulting
triangular array are bounded by four, independently of the interval. -/

private def levelWeight (I : Finset ℤ) (h l : ℤ) : ℝ :=
  ∑ j ∈ I.filter (fun j => l ≤ j), bumpWeight h j

private theorem levelWeight_nonneg (I : Finset ℤ) (h l : ℤ) : 0 ≤ levelWeight I h l :=
  Finset.sum_nonneg fun _ _ => bumpWeight_nonneg _ _

private theorem half_sum_le {S : Finset ℤ} {i : ℤ}
    (hS : (∀ j ∈ S, j ≤ i) ∨ (∀ j ∈ S, i ≤ j)) :
    ∑ j ∈ S, bumpWeight i j ≤ 2 := by
  have hu := mix_weight_le hS
  simp_rw [abs_of_nonneg (bumpWeight_nonneg _ _)] at hu
  exact hu

private theorem levelWeight_le (I : Finset ℤ) (hl : h ≤ l) :
    levelWeight I h l ≤ 2 * bumpWeight h l := by
  let T := I.filter fun j => l ≤ j
  have ht (j : ℤ) (hj : j ∈ T) : l ≤ j := (Finset.mem_filter.mp hj).2
  calc
    _ = ∑ j ∈ T, bumpWeight l j * bumpWeight h l := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hlj := ht j hj
      rw [bumpWeight, bumpWeight, bumpWeight, ← pow_add]
      congr 1
      omega
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (half_sum_le (.inr ht)) (bumpWeight_nonneg _ _)

private theorem levelWeight_row (I : Finset ℤ) (h : ℤ) :
    ∑ l ∈ I.filter (fun l => h ≤ l), levelWeight I h l ≤ 4 := by
  have ht (l) (hl : l ∈ I.filter (fun l => h ≤ l)) := (Finset.mem_filter.mp hl).2
  refine (Finset.sum_le_sum fun l hl => levelWeight_le I (ht l hl)).trans ?_
  rw [← Finset.mul_sum]
  linarith only [half_sum_le (.inr ht)]

private theorem levelWeight_col (I : Finset ℤ) (l : ℤ) :
    ∑ h ∈ I.filter (fun h => h ≤ l), levelWeight I h l ≤ 4 := by
  have ht (h) (hh : h ∈ I.filter (fun h => h ≤ l)) := (Finset.mem_filter.mp hh).2
  refine (Finset.sum_le_sum fun h hh => levelWeight_le I (ht h hh)).trans ?_
  simp_rw [bumpWeight_comm _ l]
  rw [← Finset.mul_sum]
  linarith only [half_sum_le (.inl ht)]

private theorem budget_eq (s : ℝ) (J : ℤ → Finset (Point (n+n))) (e : ℤ → Point (n+n) → ℝ)
    (hh : h ∈ Finset.Ico a b) (U : Point (n+n)) :
    budget s J e (Finset.Ico a b) h U =
      ∑ l ∈ (Finset.Ico a b).filter (fun l => h ≤ l), levelWeight (Finset.Ico a b) h l *
        ∑ W ∈ near J h l U, dyadicRadius l ^ s * e l W := by
  let I := Finset.Ico a b
  let X := fun l => ∑ W ∈ near J h l U, dyadicRadius l ^ s * e l W
  calc
    _ = ∑ j ∈ I.filter (fun j => h ≤ j), ∑ l ∈ Finset.Icc h j, bumpWeight h j * X l := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [charge, ← Finset.mul_sum, bumpWeight_ratio (Finset.mem_filter.mp hj).2]
      rfl
    _ = ∑ l ∈ I.filter (fun l => h ≤ l), ∑ j ∈ I.filter (fun j => l ≤ j),
        bumpWeight h j * X l := by
      apply Finset.sum_comm'
      intro j l
      simp only [I, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico] at hh ⊢
      omega
    _ = _ := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_mul]
      rfl

/-! Weighted Cauchy first on the centers of a level, then on the levels. -/

private theorem weighted_sq {α β : Type*} (S : Finset α) (T : α → Finset β)
    (w m : α → ℝ) (f : α → β → ℝ) (hw : ∀ i, 0 ≤ w i) (hm : ∀ i, 0 ≤ m i) :
    (∑ i ∈ S, w i * ∑ x ∈ T i, m i * f i x) ^ 2 ≤
      (∑ i ∈ S, w i * ∑ _x ∈ T i, m i) *
        ∑ i ∈ S, w i * ∑ x ∈ T i, m i * (f i x) ^ 2 := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (fun i _ => mul_nonneg (hw i) (Finset.sum_nonneg fun _ _ => hm i))
    (fun i _ => mul_nonneg (hw i)
      (Finset.sum_nonneg fun x _ => mul_nonneg (hm i) (sq_nonneg _))) ?_
  intro i _
  rw [mul_pow, mul_mul_mul_comm (w i) _ (w i), ← sq]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (T i) (fun _ _ => hm i)
    (fun _ _ => mul_nonneg (hm i) (sq_nonneg _)) ?_
  intro x _
  exact le_of_eq (by ring)

private theorem mass_pos (s : ℝ) (i : ℤ) : 0 < dyadicRadius i ^ s :=
  Real.rpow_pos_of_pos (dyadic_pos i) s

private theorem budget_row_sq {P : ℝ} (hP : 0 ≤ P) (hh : h ∈ Finset.Ico a b)
    (U : Point (n+n))
    (hm : ∀ l ∈ Finset.Ico a b, h ≤ l →
      (∑ _W ∈ near J h l U, dyadicRadius l ^ s) ≤ P * dyadicRadius h ^ s)
    (e : ℤ → Point (n+n) → ℝ) :
    dyadicRadius h ^ (-s) * budget s J e (Finset.Ico a b) h U ^ 2 ≤
      4 * P * ∑ l ∈ (Finset.Ico a b).filter (fun l => h ≤ l),
        levelWeight (Finset.Ico a b) h l *
          ∑ W ∈ near J h l U, dyadicRadius l ^ s * (e l W) ^ 2 := by
  let I := Finset.Ico a b
  let T := I.filter fun l => h ≤ l
  let E := ∑ l ∈ T, levelWeight I h l *
    ∑ W ∈ near J h l U, dyadicRadius l ^ s * (e l W) ^ 2
  have hE : 0 ≤ E := Finset.sum_nonneg fun l _ =>
    mul_nonneg (levelWeight_nonneg _ _ _) (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (mass_pos s l).le (sq_nonneg _))
  have hmass : (∑ l ∈ T, levelWeight I h l * ∑ _W ∈ near J h l U, dyadicRadius l ^ s)
      ≤ 4 * (P * dyadicRadius h ^ s) := by
    calc
      _ ≤ ∑ l ∈ T, levelWeight I h l * (P * dyadicRadius h ^ s) := by
        refine Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_left ?_
          (levelWeight_nonneg _ _ _)
        exact hm l (Finset.mem_filter.mp hl).1 (Finset.mem_filter.mp hl).2
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (levelWeight_row I h)
          (mul_nonneg hP (mass_pos s h).le)
  rw [budget_eq s J e hh]
  have hcs := weighted_sq T (fun l => near J h l U) (levelWeight I h)
    (fun l => dyadicRadius l ^ s) e (levelWeight_nonneg I h) (fun l => (mass_pos s l).le)
  calc
    _ ≤ dyadicRadius h ^ (-s) * (4 * (P * dyadicRadius h ^ s) * E) :=
      mul_le_mul_of_nonneg_left (hcs.trans (mul_le_mul_of_nonneg_right hmass hE))
        (mass_pos (-s) h).le
    _ = 4 * P * E := by
      rw [Real.rpow_neg (dyadic_pos h).le]
      have hp := mass_pos s h
      field_simp

/-! Packing in the two directions. -/

/-- Fine centers near a support point have total mass at most a constant
times the mass scale of the coarse level. -/
theorem near_mass_bound (n : ℕ) (hs : 0 < s) (hC : 0 < C) :
    ∃ P : ℝ, 0 < P ∧ ∀ μ : Measure (Point (n+n)), ADR (groupDiff n) s C μ →
      ∀ (J : ℤ → Finset (Point (n+n))) (h l : ℤ), h ≤ l → Below (groupDiff n) μ (dyadicRadius l) →
      (∀ W ∈ J l, W ∈ μ.support) →
      (J l : Set (Point (n+n))).Pairwise (fun x y => dyadicRadius l ≤ gauge ((groupDiff n) x y)) →
      ∀ U ∈ μ.support,
        (∑ _W ∈ near J h l U, dyadicRadius l ^ s) ≤ P * dyadicRadius h ^ s := by
  obtain ⟨A, hA, hm⟩ := disjoint_mass (n := n) hs hC
  refine ⟨A * 12 ^ s, by positivity, ?_⟩
  intro μ hμ J h l hhl hD hJ hsep U hU
  have hr : dyadicRadius l ≤ dyadicRadius h :=
    zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (neg_le_neg hhl)
  have hr' : dyadicRadius l ≤ 12 * dyadicRadius h :=
    hr.trans (le_mul_of_one_le_left (dyadic_pos h).le (by norm_num))
  have hsub : (near J h l U : Set (Point (n+n))) ⊆
      μ.support ∩ closedBall (groupDiff n) U (12 * dyadicRadius h) := by
    intro W hW
    exact ⟨hJ W (Finset.mem_filter.mp hW).1, (Finset.mem_filter.mp hW).2⟩
  have hp := hm μ hμ U hU _ _ (dyadic_pos l) hr' hD _ hsub
    (hsep.mono fun _ hw => (Finset.mem_filter.mp hw).1)
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 12) (dyadic_pos h).le, ← mul_assoc] at hp
  rw [Finset.sum_const, nsmul_eq_mul]
  exact hp

private theorem near_sum_le {N : ℕ} (hN : ∀ W, (near J h h W).card ≤ N)
    (l : ℤ) (f : Point (n+n) → ℝ) (hf : ∀ W ∈ J l, 0 ≤ f W) :
    (∑ U ∈ J h, ∑ W ∈ near J h l U, f W) ≤ (N : ℝ) * ∑ W ∈ J l, f W := by
  calc
    _ = ∑ W ∈ J l, ∑ _U ∈ near J h h W, f W := by
      apply Finset.sum_comm'
      intro U W
      simp only [near, Finset.mem_filter, gauge_groupDiff_comm U W]
      tauto
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun W hW => ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hN W)) (hf W hW)

private theorem budget_level_sq {P : ℝ} {N : ℕ} (hP : 0 ≤ P)
    (hh : h ∈ Finset.Ico a b)
    (hm : ∀ U ∈ J h, ∀ l ∈ Finset.Ico a b, h ≤ l →
      (∑ _W ∈ near J h l U, dyadicRadius l ^ s) ≤ P * dyadicRadius h ^ s)
    (hN : ∀ W, (near J h h W).card ≤ N) (e : ℤ → Point (n+n) → ℝ) :
    (∑ U ∈ J h, dyadicRadius h ^ (-s) * budget s J e (Finset.Ico a b) h U ^ 2) ≤
      4 * P * N * ∑ l ∈ (Finset.Ico a b).filter (fun l => h ≤ l),
        levelWeight (Finset.Ico a b) h l * ∑ W ∈ J l, dyadicRadius l ^ s * (e l W) ^ 2 := by
  refine (Finset.sum_le_sum fun U hU => budget_row_sq hP hh U (hm U hU) e).trans ?_
  rw [← Finset.mul_sum, mul_assoc (4 * P) (N : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [← Finset.mul_sum, mul_left_comm (N : ℝ)]
  refine mul_le_mul_of_nonneg_left (near_sum_le hN l _ ?_) (levelWeight_nonneg _ _ _)
  exact fun W _ => mul_nonneg (mass_pos s l).le (sq_nonneg (e l W))

private theorem levelWeight_sum (I : Finset ℤ) (E : ℤ → ℝ) (hE : ∀ l ∈ I, 0 ≤ E l) :
    (∑ h ∈ I, ∑ l ∈ I.filter (fun l => h ≤ l), levelWeight I h l * E l) ≤
      4 * ∑ l ∈ I, E l := by
  calc
    _ = ∑ l ∈ I, ∑ h ∈ I.filter (fun h => h ≤ l), levelWeight I h l * E l := by
      apply Finset.sum_comm'
      intro h l
      simp only [Finset.mem_filter]
      tauto
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun l hl => ?_
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (levelWeight_col I l) (hE l hl)

/-- The squared budgets are controlled by the original squared errors.
No nonnegativity of the errors is needed. -/
theorem budget_energy (n : ℕ) (hs : 0 < s) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ μ : Measure (Point (n+n)), ADR (groupDiff n) s C μ →
      ∀ (a b : ℤ) (J : ℤ → Finset (Point (n+n))) (e : ℤ → Point (n+n) → ℝ),
      (∀ i ∈ Finset.Ico a b, Below (groupDiff n) μ (dyadicRadius i)) →
      (∀ i ∈ Finset.Ico a b, ∀ U ∈ J i, U ∈ μ.support) →
      (∀ i ∈ Finset.Ico a b, (J i : Set (Point (n+n))).Pairwise
        (fun x y => dyadicRadius i ≤ gauge ((groupDiff n) x y))) →
      (∑ h ∈ Finset.Ico a b, ∑ U ∈ J h,
        dyadicRadius h ^ (-s) * budget s J e (Finset.Ico a b) h U ^ 2) ≤
        D * ∑ l ∈ Finset.Ico a b, ∑ W ∈ J l, dyadicRadius l ^ s * (e l W) ^ 2 := by
  obtain ⟨P, hP, hm⟩ := near_mass_bound n hs hC
  obtain ⟨N, hN⟩ := (group_homogeneous n).separated_overlap gauge_groupDiff_comm
    (show (0 : ℝ) < 12 by norm_num)
  let K := 4 * P * ((N + 1 : ℕ) : ℝ)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K * 4, by positivity, ?_⟩
  intro μ hμ a b J e hD hJ hsep
  let I := Finset.Ico a b
  let E := fun l => ∑ W ∈ J l, dyadicRadius l ^ s * (e l W) ^ 2
  have hE (l) (_ : l ∈ I) : 0 ≤ E l :=
    Finset.sum_nonneg fun W _ => mul_nonneg (mass_pos s l).le (sq_nonneg _)
  calc
    _ ≤ ∑ h ∈ I, K * ∑ l ∈ I.filter (fun l => h ≤ l), levelWeight I h l * E l := by
      refine Finset.sum_le_sum fun h hh => ?_
      have hov (W : Point (n+n)) : (near J h h W).card ≤ N + 1 :=
        (hN _ (dyadic_pos h) (J h) (hsep h hh) W).trans (Nat.le_succ N)
      exact budget_level_sq hP.le hh
        (fun U hU l hl hhl => hm μ hμ J h l hhl (hD l hl) (hJ l hl) (hsep l hl)
          U (hJ h hh U hU)) hov e
    _ ≤ _ := by
      rw [← Finset.mul_sum, mul_assoc K]
      exact mul_le_mul_of_nonneg_left (levelWeight_sum I E hE) hK.le

/-- Weighted Cauchy on one level uses its actual total mass and its share
of the energy over the whole interval. -/
private theorem single_level_sq (s : ℝ) (J : ℤ → Finset (Point (n+n)))
    (e : ℤ → Point (n+n) → ℝ) (hh : h ∈ I) :
    (∑ U ∈ J h, |budget s J e I h U|) ^ 2 ≤
      ((J h).card * dyadicRadius h ^ s) *
        ∑ i ∈ I, ∑ U ∈ J i, dyadicRadius i ^ (-s) * budget s J e I i U ^ 2 := by
  have hnn (i : ℤ) (U : Point (n+n)) :
      0 ≤ dyadicRadius i ^ (-s) * budget s J e I i U ^ 2 :=
    mul_nonneg (mass_pos (-s) i).le (sq_nonneg _)
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (J h)
    (r := fun U => |budget s J e I h U|) (f := fun _ => dyadicRadius h ^ s)
    (g := fun U => dyadicRadius h ^ (-s) * budget s J e I h U ^ 2)
    (fun _ _ => (mass_pos s h).le) (fun U _ => hnn h U) (by
      intro U _
      rw [sq_abs, ← mul_assoc, ← Real.rpow_add (dyadic_pos h), add_neg_cancel,
        Real.rpow_zero, one_mul])
  rw [Finset.sum_const, nsmul_eq_mul] at hcs
  exact hcs.trans (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun U _ => hnn i U) hh)
    (mul_nonneg (Nat.cast_nonneg _) (mass_pos s h).le))

/-- At the coarsest level only the centers on that level need to lie in
the prescribed ball. The constant is uniform over all the nets. -/
theorem budget_coarse_abs (n : ℕ) (hs : 0 < s) (hC : 0 < C) (A : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ μ : Measure (Point (n+n)), ADR (groupDiff n) s C μ →
      ∀ a b : ℤ, a < b → ∀ (J : ℤ → Finset (Point (n+n))) (e : ℤ → Point (n+n) → ℝ),
      (∀ i ∈ Finset.Ico a b, Below (groupDiff n) μ (dyadicRadius i)) →
      (∀ i ∈ Finset.Ico a b, ∀ U ∈ J i, U ∈ μ.support) →
      (∀ i ∈ Finset.Ico a b, (J i : Set (Point (n+n))).Pairwise
        (fun x y => dyadicRadius i ≤ gauge ((groupDiff n) x y))) →
      ∀ p ∈ μ.support, ∀ R : ℝ, dyadicRadius a ≤ R →
      (∀ U ∈ J a, U ∈ closedBall (groupDiff n) p R) →
      (∑ l ∈ Finset.Ico a b, ∑ W ∈ J l, dyadicRadius l ^ s * (e l W) ^ 2) ≤ A * R ^ s →
      (∑ U ∈ J a, |budget s J e (Finset.Ico a b) a U|) ≤ K * R ^ s := by
  obtain ⟨D, hD, henergy⟩ := budget_energy n hs hC
  obtain ⟨P, hP, hmass⟩ := disjoint_mass (n := n) hs hC
  refine ⟨Real.sqrt (P * (D * |A|)) + 1, by positivity, ?_⟩
  intro μ hμ a b hab J e hdiam hJ hsep p hp R hr hball he
  have ha : a ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨le_rfl, hab⟩
  have hR := (dyadic_pos a).trans_le hr
  have hm := hmass μ hμ p hp R _ (dyadic_pos a) hr (hdiam a ha) (J a)
    (fun U hU => ⟨hJ a ha U hU, hball U hU⟩) (hsep a ha)
  have hb := (henergy μ hμ a b J e hdiam hJ hsep).trans
    (mul_le_mul_of_nonneg_left
      (he.trans (mul_le_mul_of_nonneg_right (le_abs_self A) (by positivity))) hD.le)
  have hsq : (∑ U ∈ J a, |budget s J e (Finset.Ico a b) a U|) ^ 2 ≤
      P * (D * |A|) * (R ^ s) ^ 2 := by
    refine (single_level_sq s J e ha).trans ?_
    refine (mul_le_mul hm hb ?_ (by positivity)).trans_eq (by ring)
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun U _ =>
      mul_nonneg (mass_pos (-s) i).le (sq_nonneg _)
  have h := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _),
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (by positivity))

theorem budget_coarse (n : ℕ) (hs : 0 < s) (hC : 0 < C) (A : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ μ : Measure (Point (n+n)), ADR (groupDiff n) s C μ →
      ∀ a b : ℤ, a < b → ∀ (J : ℤ → Finset (Point (n+n))) (e : ℤ → Point (n+n) → ℝ),
      (∀ i ∈ Finset.Ico a b, Below (groupDiff n) μ (dyadicRadius i)) →
      (∀ i ∈ Finset.Ico a b, ∀ U ∈ J i, U ∈ μ.support) →
      (∀ i ∈ Finset.Ico a b, (J i : Set (Point (n+n))).Pairwise
        (fun x y => dyadicRadius i ≤ gauge ((groupDiff n) x y))) →
      ∀ p ∈ μ.support, ∀ R : ℝ, dyadicRadius a ≤ R →
      (∀ U ∈ J a, U ∈ closedBall (groupDiff n) p R) →
      (∑ l ∈ Finset.Ico a b, ∑ W ∈ J l, dyadicRadius l ^ s * (e l W) ^ 2) ≤ A * R ^ s →
      (∑ U ∈ J a, budget s J e (Finset.Ico a b) a U) ≤ K * R ^ s := by
  obtain ⟨K, hK, h⟩ := budget_coarse_abs n hs hC A
  refine ⟨K, hK, ?_⟩
  intro μ hμ a b hab J e hdiam hJ hsep p hp R hr hball he
  exact (Finset.sum_le_sum fun _ _ => le_abs_self _).trans
    (h μ hμ a b hab J e hdiam hJ hsep p hp R hr hball he)

end Parabolic.Odd.Heis
