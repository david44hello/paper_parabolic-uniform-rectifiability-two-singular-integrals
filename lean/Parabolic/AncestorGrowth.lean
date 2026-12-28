-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.DominantGrowth

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {s M Q δ R r : ℝ} {d k n : ℕ} {μ : Measure (Point d)} {p : Point d}

/-- The top scale reaches the entire comparison range. This estimate
does not involve a factor Q from rounding the target radius up. -/
theorem ancestor_depth_range (hQ : 2 ≤ Q) (hM : 1 < M) (hδ : 0 < δ) (hδ₁ : δ ≤ 1/4)
    (htop : M * (Q^n)^(-1/4 : ℝ) ≤ δ) : 16 * (δ⁻¹)^2 ≤ Q^n := by
  have hQ₀ : 0 < Q := lt_of_lt_of_le zero_lt_two hQ
  have hpow : (Q^n)^(-1/4 : ℝ) ≤ δ :=
    (le_mul_of_one_le_left (by positivity) hM.le).trans htop
  rw [show (-1/4 : ℝ) = -(1/4 : ℝ) by ring, Real.rpow_neg (by positivity)] at hpow
  have hinv : δ⁻¹ ≤ (Q^n)^(1/4 : ℝ) := by
    simpa only [inv_inv] using inv_anti₀ (by positivity) hpow
  have h4 : 4 ≤ δ⁻¹ := by simpa using inv_anti₀ hδ hδ₁
  have h16 : 16 ≤ (δ⁻¹)^2 :=
    (show (16 : ℝ) = 4^2 by norm_num).trans_le (pow_le_pow_left₀ (by norm_num) h4 2)
  calc
    _ ≤ (δ⁻¹)^2 * (δ⁻¹)^2 := mul_le_mul_of_nonneg_right h16 (sq_nonneg _)
    _ = (δ⁻¹)^4 := by ring
    _ ≤ ((Q^n)^(1/4 : ℝ))^4 := pow_le_pow_left₀ (by positivity) hinv 4
    _ = _ := by
      rw [← Real.rpow_mul_natCast (by positivity)]
      norm_num

theorem ancestor_depth (hQ : 2 ≤ Q) (n : ℕ) (hM : 1 < M) (hδ : 0 < δ) (hδ₁ : δ ≤ 1/4)
    (htop : M * (Q^n)^(-1/4 : ℝ) ≤ δ) : 2 * (δ⁻¹)^2 ≤ Q^n :=
  (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 16) (sq_nonneg _)).trans
    (ancestor_depth_range hQ hM hδ hδ₁ htop)

/-- The least ancestor reaching 2R occurs by level n. Only its predecessor
is used to control the overshoot, even for arbitrarily large Q. -/
theorem first_ancestor_index (hQ : 2 ≤ Q) (hR : 1 ≤ R) (hn : 2*R ≤ Q^n) :
    ∃ i ≤ n, 2*R ≤ Q^i ∧ Q^i < 2*R*Q ∧ ∀ j < i, Q^j < 2*R := by
  have hex : ∃ i : ℕ, 2*R ≤ Q^i := ⟨n, hn⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hn, Nat.find_spec hex, ?_,
    fun j hj => lt_of_not_ge (Nat.find_min hex hj)⟩
  cases hi : Nat.find hex with
  | zero =>
    have h := Nat.find_spec hex
    rw [hi, pow_zero] at h
    linarith
  | succ j =>
    have hj : Q^j < 2*R := lt_of_not_ge (Nat.find_min hex (by omega : j < Nat.find hex))
    rw [pow_succ]
    exact mul_lt_mul_of_pos_right hj (zero_lt_two.trans_le hQ)

/-- The first sufficiently large ancestor contains the target ball:
the displacement of its center and the target radius each use at most
half of the ancestor radius. -/
theorem exists_geometric_ancestor (hQ : 2 ≤ Q) (hM : 1 < M) (hr : 0 < r)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1/4) (htop : M * (Q^n)^(-1/4 : ℝ) ≤ δ)
    (y : ℕ → Point d) (hy : ∀ i ≤ n, gauge (par (y i) p) ≤ r * Q^i / 2)
    (hβ : ∀ i ≤ n, betaSq par μ s k (y i) (r * Q^i) ≤
      ENNReal.ofReal (M^2 * δ^2 * (Q^i)^(1/2 : ℝ)))
    (hR : 1 ≤ R) (hRδ : R ≤ 4*(δ⁻¹)^2) :
    ∃ i ≤ n, 2*R ≤ Q^i ∧ Q^i ≤ 2*R/(1/Q) ∧
      ball par p (r*R) ⊆ ball par (y i) (r * Q^i) ∧
      betaSq par μ s k (y i) (r * Q^i) ≤
        ENNReal.ofReal (M^2 * δ^2 * (Q^i)^(1/2 : ℝ)) := by
  have hn : 2*R ≤ Q^n := by
    linarith only [hRδ, ancestor_depth_range hQ hM hδ hδ₁ htop, sq_nonneg δ⁻¹]
  obtain ⟨i, hi, hlo, hhi, _⟩ := first_ancestor_index hQ hR hn
  refine ⟨i, hi, hlo, ?_, ?_, hβ i hi⟩
  · rw [div_div_eq_mul_div, div_one]
    exact hhi.le
  · intro q hq
    have hq' : gauge (par p q) < r*R := hq
    exact (par_triangle (y i) p q).trans_lt (by
      linarith only [hy i hi, mul_le_mul_of_nonneg_left hlo hr.le, hq'])

/-- Uniform normalized beta growth for ancestor scales Q^i with ratio 1/Q.
The constant depends only on s, M and Q. -/
theorem geometric_dominant_growth (hs : 0 < s) (hM : 1 < M) (hQ : 2 ≤ Q) :
    ∃ A : ℝ, 0 < A ∧ ∀ (d k : ℕ) (μ : Measure (Point d)) (p : Point d) (r δ : ℝ)
      (n : ℕ) (y : ℕ → Point d), 0 < r → 0 < δ → δ ≤ 1/4 →
      M * (Q^n)^(-1/4 : ℝ) ≤ δ →
      (∀ i ≤ n, gauge (par (y i) p) ≤ r * Q^i / 2) →
      (∀ i ≤ n, betaSq par μ s k (y i) (r * Q^i) ≤
        ENNReal.ofReal (M^2 * δ^2 * (Q^i)^(1/2 : ℝ))) →
      ∀ R : ℝ, 1 ≤ R → R ≤ 4*(δ⁻¹)^2 →
        betaSq par (normalizeMeasure par s μ p r) s k 0 R ≤
          ENNReal.ofReal (A * δ^2 * R^(1/2 : ℝ)) := by
  have hQ₀ := zero_lt_two.trans_le hQ
  have hσ : 0 < 1/Q := one_div_pos.mpr hQ₀
  have hσ₁ : 1/Q < 1 := (div_lt_one hQ₀).mpr (one_lt_two.trans_le hQ)
  obtain ⟨A, hA, hg⟩ := dominant_growth hs hM hσ hσ₁
  refine ⟨A, hA, ?_⟩
  intro d k μ p r δ n y hr hδ hδ₁ htop hy hβ R hR hRδ
  obtain ⟨i, _, hlo, hhi, hsub, hfit⟩ :=
    exists_geometric_ancestor hQ hM hr hδ hδ₁ htop y hy hβ hR hRδ
  exact hg d k μ p r δ hr hδ hδ₁ R hR hRδ ⟨y i, Q^i, hlo, hhi, hsub, hfit⟩

end Parabolic
