-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.TimeTent

@[expose] public section
noncomputable section
namespace Parabolic.TimeTent

/-- Mass in the 21 consecutive cells centered at j. -/
def W (m : ℤ → ℝ) (j : ℤ) : ℝ :=
  ∑ l ∈ Finset.Icc (j - 10) (j + 10), m l

private def D (m : ℤ → ℝ) (j : ℤ) : ℝ := cost (m j) (m (j + 1))

private def R (m : ℤ → ℝ) (j : ℤ) : ℝ :=
  (m j - m (j + 1)) ^ 2 / W m j

private theorem window_card (j : ℤ) : (Finset.Icc (j - 10) (j + 10)).card = 21 := by
  rw [Int.card_Icc]
  omega

variable {m : ℤ → ℝ}

private theorem W_nonnegative (hm : ∀ j, 0 ≤ m j) (j : ℤ) : 0 ≤ W m j :=
  Finset.sum_nonneg fun l _ => hm l

private theorem D_nonnegative (hm : ∀ j, 0 ≤ m j) (j : ℤ) : 0 ≤ D m j :=
  div_nonneg (sq_nonneg _) (add_nonneg (hm j) (hm _))

private theorem R_nonnegative (hm : ∀ j, 0 ≤ m j) (j : ℤ) : 0 ≤ R m j :=
  div_nonneg (sq_nonneg _) (W_nonnegative hm j)

/-- Young's inequality for the increment, charging the linear term
only to its left endpoint. -/
private theorem jump_bound {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    99 * |x - y| ≤ 2 * x + 2500 * cost x y := by
  rcases (add_nonneg hx hy).eq_or_lt with h | h
  · rw [show x = 0 by linarith, show y = 0 by linarith]
    simp [cost]
  have he : 100 * |x - y| - (x + y) ≤ 2500 * cost x y := by
    rw [cost, ← mul_div_assoc, le_div_iff₀ h]
    nlinarith only [sq_nonneg (50 * |x - y| - (x + y)), sq_abs (x - y)]
  linarith [neg_le_abs (x - y)]

/-- Telescope along a subinterval, then enlarge the sum of absolute
increments to the full window. -/
private theorem variation (m : ℤ → ℝ) {j a b : ℤ}
    (ha : j - 10 ≤ a) (hab : a ≤ b) (hb : b ≤ j + 10) :
    |m b - m a| ≤ W (fun l => |m l - m (l + 1)|) j := by
  let N := (b - a).toNat
  let f : ℕ → ℝ := fun n => m (a + (n : ℤ))
  have he : m b - m a = ∑ n ∈ Finset.range N, (f (n + 1) - f n) := by
    rw [Finset.sum_range_sub]
    have hn : a + (N : ℤ) = b := by unfold N; omega
    simp only [f, hn, Nat.cast_zero, add_zero]
  rw [he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold W
  refine Finset.sum_le_sum_of_injOn (fun n : ℕ => a + (n : ℤ)) ?_ ?_ ?_ ?_
  · intro n _ k _ h
    exact_mod_cast add_left_cancel h
  · intro l hl
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hl
    rw [Finset.mem_range] at hn
    rw [Finset.mem_Icc]
    unfold N at hn
    omega
  · intro n _
    simp only [f, Nat.cast_add, Nat.cast_one, ← add_assoc]
    exact le_of_eq (abs_sub_comm _ _)
  · exact fun _ _ _ => abs_nonneg _

private theorem window_bound (hm : ∀ j, 0 ≤ m j) (j : ℤ) :
    57 * W m j ≤ 2079 * m j + 52500 * W (D m) j := by
  let g := fun l : ℤ => |m l - m (l + 1)|
  have ht : 99 * W g j ≤ 2 * W m j + 2500 * W (D m) j := by
    simp only [W, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun l _ => jump_bound (hm l) (hm _)
  have hg : W m j ≤ 21 * (m j + W g j) := by
    calc
      _ ≤ ∑ _l ∈ Finset.Icc (j - 10) (j + 10), (m j + W g j) := by
        apply Finset.sum_le_sum
        intro l hl
        obtain ⟨hl₁, hl₂⟩ := Finset.mem_Icc.mp hl
        have hv : |m l - m j| ≤ W g j := by
          rcases le_total j l with h | h
          · exact variation m (by omega) h hl₂
          · rw [abs_sub_comm]
            exact variation m hl₁ h (by omega)
        exact sub_le_iff_le_add'.mp ((le_abs_self _).trans hv)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, window_card]; norm_num
  linarith

/-- Large windows force a small local cost relative to the variation
measured by the surrounding costs. -/
private theorem local_bound (hm : ∀ j, 0 ≤ m j) (j : ℤ) :
    D m j ≤ 50000 * R m j + 1 / 50 * W (D m) j := by
  have hx := hm j
  have hy := hm (j + 1)
  have hr := R_nonnegative hm j
  have hd := W_nonnegative (D_nonnegative hm) j
  rcases (add_nonneg hx hy).eq_or_lt with hz | hp
  · have he : D m j = 0 := by rw [D, cost, ← hz, div_zero]
    rw [he]
    positivity
  by_cases h : W m j ≤ 50000 * (m j + m (j + 1))
  · have hw : 0 < W m j := by
      have hle (l : ℤ) (hl : l ∈ Finset.Icc (j - 10) (j + 10)) : m l ≤ W m j :=
        Finset.single_le_sum (f := m) (fun i _ => hm i) hl
      have h₁ := hle j (by rw [Finset.mem_Icc]; omega)
      have h₂ := hle (j + 1) (by rw [Finset.mem_Icc]; omega)
      linarith
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    rw [D, cost, R, ← mul_div_assoc, div_le_div_iff₀ hp hw]
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq (by ring)
  · have hb : D m j ≤ m j + m (j + 1) := by
      rw [D, cost, div_le_iff₀ hp]
      nlinarith only [mul_nonneg hx hy]
    linarith only [window_bound hm j, hb, hp, hy, hr, not_le.mp h]

private theorem adjacent_summable (hf : (Function.support m).Finite) {f : ℤ → ℝ}
    (h0 : ∀ j, m j = 0 → m (j + 1) = 0 → f j = 0) : Summable f := by
  apply summable_of_hasFiniteSupport
  apply (hf.union (hf.image (fun j => j - 1))).subset
  intro j hj
  by_cases hx : m j = 0
  · have hy : m (j + 1) ≠ 0 := fun h => hj (h0 j hx h)
    exact Or.inr ⟨j + 1, hy, add_sub_cancel_right j 1⟩
  · exact Or.inl hx

/-- Each integer occurs in exactly 21 translated windows. -/
private theorem window_hasSum {f : ℤ → ℝ} (hf : Summable f) :
    HasSum (W f) (21 * ∑' j, f j) := by
  let I := Finset.Icc (-10 : ℤ) 10
  have he : W f = fun j => ∑ k ∈ I, f (j + k) := by
    funext j
    unfold W
    refine Finset.sum_nbij' (fun l => l - j) (fun k => j + k) ?_ ?_ ?_ ?_ ?_
    · intro l hl
      rw [Finset.mem_Icc] at hl
      unfold I
      rw [Finset.mem_Icc]
      omega
    · intro k hk
      unfold I at hk
      rw [Finset.mem_Icc] at hk
      rw [Finset.mem_Icc]
      omega
    · intro l _
      omega
    · intro k _
      omega
    · intro l _
      rw [add_sub_cancel]
  have hs := hasSum_sum (s := I) (f := fun k j => f (j + k)) (a := fun _ => ∑' j, f j)
    (fun k _ => (Equiv.addRight k).hasSum_iff.mpr hf.hasSum)
  have hI : I.card = 21 := by unfold I; rw [Int.card_Icc]; norm_num
  rw [he]
  simpa only [Finset.sum_const, nsmul_eq_mul, hI, Nat.cast_ofNat] using hs

/-- Replacing the adjacent mass denominator by the full window mass
costs a universal constant for any nonnegative finitely supported sequence. -/
theorem cost_le_window (m : ℤ → ℝ) (hm : ∀ j, 0 ≤ m j) (hf : (Function.support m).Finite) :
    (∑' j : ℤ, cost (m j) (m (j + 1))) ≤
      100000 * ∑' j : ℤ, (m j - m (j + 1)) ^ 2 / W m j := by
  have hd : Summable (D m) :=
    adjacent_summable hf (fun j hx hy => by simp [D, cost, hx, hy])
  have hr : Summable (R m) :=
    adjacent_summable hf (fun j hx hy => by simp [R, hx, hy])
  have h := hasSum_le (local_bound hm) hd.hasSum
    ((hr.hasSum.mul_left 50000).add ((window_hasSum hd).mul_left (1 / 50)))
  change (∑' j, D m j) ≤ 100000 * ∑' j, R m j
  have hn : 0 ≤ ∑' j, R m j := tsum_nonneg (R_nonnegative hm)
  linarith only [h, hn]

end Parabolic.TimeTent
