-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Dust.GeometricMeasureTheory.Hausdorff.CantorSets

@[expose] public section
open Set GeometricMeasureTheory
namespace Parabolic

private theorem cantorMap_mem_symmetricCantorSet {a : ℝ} (ha₀ : 0 ≤ a) (ha : a ≤ 1)
    (b : Bool) {x : ℝ} (hx : x ∈ symmetricCantorSet a) :
    cantorMap a b x ∈ symmetricCantorSet a := by
  rw [symmetricCantorSet, mem_iInter]
  intro n
  cases n with
  | zero =>
    rw [cantorLevel_zero]
    exact cantorMap_mem_Icc ha₀ ha b (symmetricCantorSet_subset_Icc a hx)
  | succ n =>
    rw [cantorLevel_succ]
    cases b with
    | false => exact Or.inl ⟨x, symmetricCantorSet_subset_cantorLevel n hx, rfl⟩
    | true => exact Or.inr ⟨x, symmetricCantorSet_subset_cantorLevel n hx, rfl⟩

theorem basicIntervalEndpoints (w : List Bool) :
    cantorLeft (1 / 4) w ∈ symmetricCantorSet (1 / 4) ∧
    cantorLeft (1 / 4) w + (1 / 4 : ℝ) ^ w.length ∈ symmetricCantorSet (1 / 4) := by
  have ha0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have ha1 : (1 / 4 : ℝ) ≤ 1 := by norm_num
  induction w with
  | nil =>
    simp only [cantorLeft, List.length_nil, pow_zero, zero_add]
    exact ⟨zero_mem_symmetricCantorSet (1 / 4), one_mem_symmetricCantorSet (1 / 4)⟩
  | cons b w ih =>
    refine ⟨cantorMap_mem_symmetricCantorSet ha0 ha1 b ih.1, ?_⟩
    have h : cantorLeft (1 / 4) (b :: w) + (1 / 4 : ℝ) ^ (b :: w).length =
        cantorMap (1 / 4) b (cantorLeft (1 / 4) w + (1 / 4 : ℝ) ^ w.length) := by
      cases b <;> simp only [cantorLeft, cantorMap, List.length_cons, pow_succ] <;> ring
    rw [h]
    exact cantorMap_mem_symmetricCantorSet ha0 ha1 b ih.2

theorem cornerScale {x r : ℝ} (hx : x ∈ symmetricCantorSet (1 / 4))
    (hr : 0 < r) (hr' : r < 1) :
    ∃ a l : ℝ, r / 64 ≤ l ∧ l ≤ r / 16 ∧ x ∈ Icc a (a + l) ∧
      a ∈ symmetricCantorSet (1 / 4) ∧ a + l ∈ symmetricCantorSet (1 / 4) := by
  classical
  have h_ex : ∃ n : ℕ, (1 / 4 : ℝ) ^ n ≤ r / 16 := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < r / 16 by positivity)
      (by norm_num : (1 / 4 : ℝ) < 1)
    exact ⟨n, hn.le⟩
  let n := Nat.find h_ex
  have hn_le : (1 / 4 : ℝ) ^ n ≤ r / 16 := Nat.find_spec h_ex
  have hn_pos : 0 < n := by
    by_contra h0
    have hzero : n = 0 := by omega
    rw [hzero, pow_zero] at hn_le
    linarith
  have hprev : ¬ (1 / 4 : ℝ) ^ (n - 1) ≤ r / 16 :=
    Nat.find_min h_ex (by omega : n - 1 < n)
  have hprev_lt : r / 16 < (1 / 4 : ℝ) ^ (n - 1) := lt_of_not_ge hprev
  have hpow_eq : (1 / 4 : ℝ) ^ n = (1 / 4 : ℝ) ^ (n - 1) * (1 / 4) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hn_ge : r / 64 ≤ (1 / 4 : ℝ) ^ n := by linarith
  obtain ⟨w, hw_len, hxw⟩ := (mem_symmetricCantorSet.mp hx) n
  have ha0 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  rw [cantorInterval_eq_Icc ha0 w] at hxw
  obtain ⟨hL, hR⟩ := basicIntervalEndpoints w
  refine ⟨cantorLeft (1 / 4) w, (1 / 4 : ℝ) ^ w.length, ?_, ?_, hxw, hL, hR⟩
  · rw [hw_len]
    exact hn_ge
  · rw [hw_len]
    exact hn_le
end Parabolic
