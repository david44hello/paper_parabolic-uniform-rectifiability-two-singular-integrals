-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.BumpSum

@[expose] public section
open scoped RealInnerProductSpace Classical
noncomputable section
namespace Parabolic
namespace ScaleGram

/-- Summable decay after taking the square root of the row estimate. -/
theorem sum_sqrt_weight (I : Finset ℤ) (i : ℤ) :
    ∑ j ∈ I, Real.sqrt (bumpWeight i j) ≤ 8 := by
  have hhalf (J : Finset ℤ) (hinj : Set.InjOn (fun j => (i - j).natAbs) (↑J : Set ℤ)) :
      ∑ j ∈ J, Real.sqrt (bumpWeight i j) ≤ 4 := by
    calc
      _ ≤ ∑ j ∈ J, (3/4 : ℝ) ^ (i-j).natAbs := by
        refine Finset.sum_le_sum fun j _ => Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
        rw [bumpWeight, pow_right_comm]
        exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ 4 := by
        rw [← Finset.sum_image hinj]
        refine ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
          (by norm_num)).sum_le_tsum _ (fun _ _ => by positivity)).trans_eq ?_
        rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
        norm_num
  rw [← Finset.sum_filter_add_sum_filter_not I (fun j => j ≤ i)]
  refine (add_le_add (hhalf _ ?_) (hhalf _ ?_)).trans (by norm_num)
  all_goals
    intro j hj k hk he
    simp only [Finset.mem_coe, Finset.mem_filter] at hj hk
    dsimp at he
    omega

theorem energy_le (I : Finset ℤ) (u : ℤ → ℝ) (hu : ∀ i ∈ I, 0 ≤ u i) :
    ∑ i ∈ I, ∑ j ∈ I, Real.sqrt (bumpWeight i j) * (u i + u j) ≤
      16 * ∑ i ∈ I, u i := by
  have hr : ∑ i ∈ I, ∑ j ∈ I, Real.sqrt (bumpWeight i j) * u i ≤
      8 * ∑ i ∈ I, u i := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (sum_sqrt_weight I i) (hu i hi)
  have hc : ∑ i ∈ I, ∑ j ∈ I, Real.sqrt (bumpWeight i j) * u j ≤
      8 * ∑ i ∈ I, u i := by
    rw [Finset.sum_comm]
    simpa only [bumpWeight_comm] using hr
  simp only [mul_add, Finset.sum_add_distrib]
  linarith

/-- A matrix with bounded squared row sums and at most N nonzeros in
each column. Cauchy–Schwarz counts a column coefficient only where
the corresponding matrix entry is nonzero. -/
theorem matrix_sq_le {α β : Type*} {S : Finset α} {T : Finset β}
    {m : α → β → ℝ} {D : ℝ} {N : ℕ}
    (hrow : ∀ q ∈ S, ∑ p ∈ T, (m q p)^2 ≤ D)
    (hcol : ∀ p ∈ T, (S.filter (fun q => m q p ≠ 0)).card ≤ N)
    (a : α → ℝ) (b : β → ℝ) :
    (∑ q ∈ S, ∑ p ∈ T, a q * (b p * m q p))^2 ≤
      (D * ∑ q ∈ S, (a q)^2) * ((N:ℝ) * ∑ p ∈ T, (b p)^2) := by
  let u := fun z : α × β => a z.1 * m z.1 z.2
  let v := fun z : α × β => if m z.1 z.2 ≠ 0 then b z.2 else 0
  have he : (∑ q ∈ S, ∑ p ∈ T, a q * (b p * m q p)) = ∑ z ∈ S ×ˢ T, u z * v z := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
    by_cases h : m q p = 0
    · simp [u,v,h]
    · simp only [u,v,ite_eq_left h]
      ring
  have hu : ∑ z ∈ S ×ˢ T, u z ^ 2 ≤ D * ∑ q ∈ S, (a q)^2 := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq => ?_
    simp only [u,mul_pow]
    rw [← Finset.mul_sum, mul_comm D]
    exact mul_le_mul_of_nonneg_left (hrow q hq) (sq_nonneg _)
  have hv : ∑ z ∈ S ×ˢ T, v z ^ 2 ≤ (N:ℝ) * ∑ p ∈ T, (b p)^2 := by
    rw [Finset.sum_product, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp => ?_
    calc
      _ = ∑ _q ∈ S.filter (fun q => m q p ≠ 0), (b p)^2 := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun q _ => ?_
        by_cases h : m q p = 0 <;> simp [v,h]
      _ = ((S.filter fun q => m q p ≠ 0).card : ℝ) * (b p)^2 := by simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcol p hp) (sq_nonneg _)
  rw [he]
  exact (Finset.sum_mul_sq_le_sq_mul_sq (S ×ˢ T) u v).trans
    (mul_le_mul hu hv (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hu))

end ScaleGram

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {ι : Type*}
  {I : Finset ℤ} {J : ℤ → Finset ι} {g : ℤ → ι → E} {A : ℝ} {N : ℕ}

/-- Row energy and column overlap for each ordered pair of levels.
The two conditions are required only in the coarse-to-fine order. -/
def ScaleGram (I : Finset ℤ) (J : ℤ → Finset ι) (g : ℤ → ι → E) (A : ℝ) (N : ℕ) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, i ≤ j →
    (∀ Q ∈ J i, ∑ P ∈ J j, ⟪g i Q, g j P⟫^2 ≤ A * bumpWeight i j) ∧
    (∀ P ∈ J j, ((J i).filter fun Q => ⟪g i Q, g j P⟫ ≠ 0).card ≤ N)

namespace ScaleGram

/-- Trade the product of two level energies for their arithmetic mean. -/
private theorem cross_of_sq {x w U V : ℝ} (hA : 0 ≤ A) (hw : 0 ≤ w)
    (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hx : x^2 ≤ (A*w*U) * ((N:ℝ)*V)) :
    x ≤ Real.sqrt (A*N) / 2 * (Real.sqrt w * (U + V)) := by
  apply le_of_sq_le_sq _ (by positivity)
  refine hx.trans ?_
  rw [mul_pow, div_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hw]
  linarith only [mul_nonneg (show 0 ≤ A*(N:ℝ)*w by positivity) (sq_nonneg (U-V))]

theorem cross_le (h : ScaleGram I J g A N) (hA : 0 ≤ A)
    (a : ℤ → ι → ℝ) {i j : ℤ} (hi : i ∈ I) (hj : j ∈ I) (hij : i ≤ j) :
    ⟪∑ Q ∈ J i, a i Q • g i Q, ∑ P ∈ J j, a j P • g j P⟫ ≤
      Real.sqrt (A*N) / 2 * (Real.sqrt (bumpWeight i j) *
        ((∑ Q ∈ J i, (a i Q)^2) + ∑ P ∈ J j, (a j P)^2)) := by
  obtain ⟨hr,hc⟩ := h i hi j hj hij
  apply cross_of_sq hA (bumpWeight_nonneg i j)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  simp_rw [sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  exact matrix_sq_le (m := fun Q P => ⟪g i Q, g j P⟫) hr hc (a i) (a j)

/-- Synthesis for arbitrary real coefficients, uniformly in the number of
levels, level cardinalities, and ambient dimension. -/
theorem synthesis (h : ScaleGram I J g A N) (hA : 0 ≤ A) (a : ℤ → ι → ℝ) :
    ‖∑ i ∈ I, ∑ Q ∈ J i, a i Q • g i Q‖^2 ≤
      8 * Real.sqrt (A*N) * ∑ i ∈ I, ∑ Q ∈ J i, (a i Q)^2 := by
  let F := fun i => ∑ Q ∈ J i, a i Q • g i Q
  let u := fun i => ∑ Q ∈ J i, (a i Q)^2
  have hu (i) (_ : i ∈ I) : 0 ≤ u i := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hb (i) (hi : i ∈ I) (j) (hj : j ∈ I) :
      ⟪F i,F j⟫ ≤ Real.sqrt (A*N) / 2 * (Real.sqrt (bumpWeight i j) * (u i + u j)) := by
    rcases le_total i j with hij | hji
    · exact h.cross_le hA a hi hj hij
    · rw [real_inner_comm, bumpWeight_comm i j, add_comm (u i)]
      exact h.cross_le hA a hj hi hji
  change ‖∑ i ∈ I, F i‖^2 ≤ 8 * Real.sqrt (A*N) * ∑ i ∈ I, u i
  calc
    _ = ∑ i ∈ I, ∑ j ∈ I, ⟪F i, F j⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      simp_rw [sum_inner, inner_sum]
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, Real.sqrt (A*N) / 2 *
        (Real.sqrt (bumpWeight i j) * (u i + u j)) :=
      Finset.sum_le_sum fun i hi => Finset.sum_le_sum (hb i hi)
    _ = Real.sqrt (A*N) / 2 *
        (∑ i ∈ I, ∑ j ∈ I, Real.sqrt (bumpWeight i j) * (u i + u j)) := by
      simp only [Finset.mul_sum]
    _ ≤ Real.sqrt (A*N) / 2 * (16 * ∑ i ∈ I, u i) :=
      mul_le_mul_of_nonneg_left (energy_le I u hu) (by positivity)
    _ = _ := by ring

end ScaleGram

/-- Pair f with the synthesis of its own coefficients. This version also
covers zero row energy or zero overlap, without dividing by either. -/
theorem ScaleGram.bessel (h : ScaleGram I J g A N) (hA : 0 ≤ A) (f : E) :
    (∑ i ∈ I, ∑ Q ∈ J i, ⟪f, g i Q⟫^2) ≤ 8 * Real.sqrt (A*N) * ‖f‖^2 := by
  let a := fun i Q => ⟪f, g i Q⟫
  let x := ∑ i ∈ I, ∑ Q ∈ J i, a i Q • g i Q
  let S := ∑ i ∈ I, ∑ Q ∈ J i, (a i Q)^2
  have hs : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he : ⟪f,x⟫ = S := by
    unfold x S
    simp only [inner_sum, real_inner_smul_right, a, sq]
  have hx : ‖x‖^2 ≤ 8 * Real.sqrt (A*N) * S := h.synthesis hA a
  change S ≤ 8 * Real.sqrt (A*N) * ‖f‖^2
  rcases hs.eq_or_lt with hz | hp
  · rw [← hz]
    positivity
  apply (mul_le_mul_iff_of_pos_right hp).mp
  calc
    S * S = S^2 := (sq S).symm
    _ ≤ (‖f‖ * ‖x‖)^2 :=
      pow_le_pow_left₀ hs (he.symm.le.trans (real_inner_le_norm f x)) 2
    _ = ‖f‖^2 * ‖x‖^2 := mul_pow _ _ _
    _ ≤ ‖f‖^2 * (8 * Real.sqrt (A*N) * S) :=
      mul_le_mul_of_nonneg_left hx (sq_nonneg _)
    _ = _ := by ring

/-- Uniform finite-level Bessel bound. The positive constant is chosen
before the real inner product space, index type, and all finite families. -/
theorem scale_bessel (N : ℕ) {A : ℝ} (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧
      ∀ {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {κ : Type*}
        (I : Finset ℤ) (J : ℤ → Finset κ) (g : ℤ → κ → F),
      (∀ i ∈ I, ∀ j ∈ I, i ≤ j → ∀ Q ∈ J i,
        ∑ P ∈ J j, ⟪g i Q, g j P⟫^2 ≤ A * bumpWeight i j) →
      (∀ i ∈ I, ∀ j ∈ I, i ≤ j → ∀ P ∈ J j,
        ((J i).filter fun Q => ⟪g i Q, g j P⟫ ≠ 0).card ≤ N) →
      ∀ f : F, (∑ i ∈ I, ∑ Q ∈ J i, ⟪f, g i Q⟫^2) ≤ K * ‖f‖^2 := by
  refine ⟨8 * Real.sqrt (A * max 1 (N:ℝ)), by positivity, ?_⟩
  intro F _ _ κ I J g hr hc f
  have h : ScaleGram I J g A N := fun i hi j hj hij =>
    ⟨hr i hi j hj hij, hc i hi j hj hij⟩
  refine (h.bessel hA.le f).trans ?_
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hA.le)) (by norm_num)) (sq_nonneg _)

end Parabolic
