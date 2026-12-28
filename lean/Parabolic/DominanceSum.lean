-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Definitions

@[expose] public section
open Finset
namespace Parabolic

variable {n : ℕ} {β α Θ : ℕ → ℝ} {ρ M b a τ A : ℝ}

/-- Sum all discounted ancestor charges over a finite chain. For each
fixed ancestor the offsets of its descendants are distinct. -/
theorem dominance_convolution_le (β : ℕ → ℝ) (n : ℕ) (hρ : 0 < ρ) (hρ₁ : ρ < 1) :
    (∑ i ∈ range n, ∑ j ∈ range (i + 1), (ρ ^ 2) ^ (i - j) * (β j) ^ 2) ≤
      (1 - ρ ^ 2)⁻¹ * ∑ j ∈ range n, (β j) ^ 2 := by
  have hq : ρ ^ 2 < 1 := by nlinarith
  have he (i : ℕ) (hi : i ∈ range n) : range (i + 1) = (range n).filter (· ≤ i) := by
    ext j
    simp only [mem_range, mem_filter] at hi ⊢
    omega
  calc
    _ = ∑ i ∈ range n, ∑ j ∈ range n,
        if j ≤ i then (ρ ^ 2) ^ (i - j) * (β j) ^ 2 else 0 := by
      refine sum_congr rfl fun i hi => ?_
      rw [he i hi, sum_filter]
    _ ≤ _ := by
      rw [sum_comm, mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [← sum_filter, ← sum_mul]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have hinj : Set.InjOn (fun i => i - j) (↑((range n).filter (j ≤ ·)) : Set ℕ) := by
        intro i hi k hk hik
        simp only [mem_coe, mem_filter] at hi hk
        dsimp at hik
        omega
      rw [← sum_image hinj]
      exact ((summable_geometric_of_lt_one (sq_nonneg ρ) hq).sum_le_tsum _
        (fun _ _ => by positivity)).trans_eq (tsum_geometric_of_lt_one (sq_nonneg ρ) hq)

/-- A level is charged to the top, to a discounted ancestor, to one
of the detection terms, or to the large-beta count. -/
theorem dominance_charge {i : ℕ} (hρ : 0 < ρ) (hM : 1 < M)
    (hb : 0 < b) (ha : 0 < a) (hτ : 0 < τ) (hβ : 0 ≤ β i) (hA : β i ≤ A)
    (hdetect : 0 < β i → β i ≤ τ → M * ρ ^ i ≤ β i →
      (∀ j ≤ i, ρ ^ (i - j) * β j ≤ M * β i) → b * β i ≤ Θ i ∨ a ≤ α i) :
    (β i) ^ 2 ≤ M ^ 2 * (ρ ^ 2) ^ i +
      (M ^ 2)⁻¹ * (∑ j ∈ range (i + 1), (ρ ^ 2) ^ (i - j) * (β j) ^ 2) +
      ((Θ i) ^ 2 / b ^ 2 + τ ^ 2 / a ^ 2 * (α i) ^ 2 + (if τ < β i then A ^ 2 else 0)) := by
  have hM₀ := zero_lt_one.trans hM
  have htop : 0 ≤ M ^ 2 * (ρ ^ 2) ^ i := by positivity
  have hanc : 0 ≤ (M ^ 2)⁻¹ * (∑ j ∈ range (i + 1), (ρ ^ 2) ^ (i - j) * (β j) ^ 2) :=
    mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)
  by_cases hlarge : τ < β i
  · rw [ite_eq_left hlarge]
    exact le_add_of_nonneg_of_le (add_nonneg htop hanc)
      (le_add_of_nonneg_of_le (by positivity) (pow_le_pow_left₀ hβ hA 2))
  rw [ite_eq_right hlarge, add_zero]
  have hcost : 0 ≤ (Θ i) ^ 2 / b ^ 2 + τ ^ 2 / a ^ 2 * (α i) ^ 2 := by positivity
  by_cases hfirst : β i < M * ρ ^ i
  · have hs := pow_le_pow_left₀ hβ hfirst.le 2
    rw [mul_pow, pow_right_comm ρ] at hs
    exact le_add_of_le_of_nonneg (le_add_of_le_of_nonneg hs hanc) hcost
  by_cases hsecond : ∀ j ≤ i, ρ ^ (i - j) * β j ≤ M * β i
  · have hp : 0 < β i := lt_of_lt_of_le (by positivity) (not_lt.mp hfirst)
    refine le_add_of_nonneg_of_le (add_nonneg htop hanc) ?_
    rcases hdetect hp (not_lt.mp hlarge) (not_lt.mp hfirst) hsecond with ht | halpha
    · refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [le_div_iff₀ (by positivity), mul_comm, ← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg hb.le hβ) ht 2
    · refine le_add_of_nonneg_of_le (by positivity) ?_
      calc
        _ ≤ τ ^ 2 := pow_le_pow_left₀ hβ (not_lt.mp hlarge) 2
        _ = τ ^ 2 / a ^ 2 * a ^ 2 := (div_mul_cancel₀ _ (by positivity)).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le halpha 2) (by positivity)
  push Not at hsecond
  obtain ⟨j, hji, hj⟩ := hsecond
  have hs := pow_le_pow_left₀ (mul_nonneg hM₀.le hβ) hj.le 2
  rw [mul_pow, mul_pow, pow_right_comm ρ] at hs
  refine le_add_of_le_of_nonneg (le_add_of_nonneg_of_le htop ?_) hcost
  rw [le_inv_mul_iff₀ (sq_pos_of_pos hM₀)]
  exact hs.trans (single_le_sum (f := fun j => (ρ ^ 2) ^ (i - j) * (β j) ^ 2)
    (fun _ _ => by positivity) (mem_range.mpr (Nat.lt_succ_of_le hji)))

/-- Section 5.4, on the levels strictly before a stopping time n. The
discounted ancestor contribution is at most a quarter of the beta sum. -/
theorem dominance_sum (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hM : 1 < M)
    (hb : 0 < b) (ha : 0 < a) (hτ : 0 < τ)
    (hsmall : (M ^ 2)⁻¹ * (1 - ρ ^ 2)⁻¹ ≤ 1 / 4)
    (hβ : ∀ i < n, 0 ≤ β i) (hA : ∀ i < n, β i ≤ A)
    (hdetect : ∀ i < n, 0 < β i → β i ≤ τ → M * ρ ^ i ≤ β i →
      (∀ j ≤ i, ρ ^ (i - j) * β j ≤ M * β i) → b * β i ≤ Θ i ∨ a ≤ α i) :
    (3 / 4 : ℝ) * (∑ i ∈ range n, (β i) ^ 2) ≤ M ^ 2 / (1 - ρ ^ 2) +
      ∑ i ∈ range n, ((Θ i) ^ 2 / b ^ 2 + τ ^ 2 / a ^ 2 * (α i) ^ 2 +
        (if τ < β i then A ^ 2 else 0)) := by
  have hq : ρ ^ 2 < 1 := by nlinarith
  have htop : (∑ i ∈ range n, M ^ 2 * (ρ ^ 2) ^ i) ≤ M ^ 2 / (1 - ρ ^ 2) := by
    rw [← mul_sum, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left
      (((summable_geometric_of_lt_one (sq_nonneg ρ) hq).sum_le_tsum _
        (fun _ _ => by positivity)).trans_eq (tsum_geometric_of_lt_one (sq_nonneg ρ) hq))
      (sq_nonneg M)
  have hanc : (∑ i ∈ range n, (M ^ 2)⁻¹ *
      ∑ j ∈ range (i + 1), (ρ ^ 2) ^ (i - j) * (β j) ^ 2) ≤
      1 / 4 * ∑ i ∈ range n, (β i) ^ 2 := by
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left (dominance_convolution_le β n hρ hρ₁)
      (inv_nonneg.mpr (sq_nonneg M))).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsmall (sum_nonneg fun _ _ => sq_nonneg _)
  have hsum := sum_le_sum (s := range n) fun i hi =>
    dominance_charge hρ hM hb ha hτ (hβ i (mem_range.mp hi)) (hA i (mem_range.mp hi))
      (hdetect i (mem_range.mp hi))
  rw [sum_add_distrib, sum_add_distrib] at hsum
  linarith only [hsum, htop, hanc]

end Parabolic
