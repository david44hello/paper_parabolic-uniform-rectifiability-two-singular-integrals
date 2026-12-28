-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Lattice
public import Parabolic.TreeBounds

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic
namespace Lattice

variable {d k : ℕ} {μ : Measure (Point d)} {S : Set (Point d)}
  {Q R c J s C h M : ℝ} (G : Lattice μ S Q R c J) {p : Point d}

/-- On each cell the indicator is one and the sampling center is fixed. -/
theorem beta_adapted (k : ℕ) (s h : ℝ) : G.toStopGrid.Adapted (G.beta k s h) := by
  intro i x hx y hy
  rw [beta, beta, indicator_of_mem (G.sub i x hx hy), indicator_of_mem hx,
    G.center_eq i x hx y hy]

private theorem beta_value (k : ℕ) (s h : ℝ) (i : ℕ) (hp : p ∈ S) :
    G.beta k s h i p =
      Real.sqrt (betaSq par μ s k (G.center i p) (h * (R / Q ^ i))).toReal := by
  rw [beta, indicator_of_mem hp]

private theorem beta_sq_real (k : ℕ) (s h : ℝ) (i : ℕ) (hp : p ∈ S) :
    (betaSq par μ s k (G.center i p) (h * (R / Q ^ i))).toReal =
      (G.beta k s h i p) ^ 2 := by
  rw [G.beta_value k s h i hp, Real.sq_sqrt ENNReal.toReal_nonneg]

private theorem beta_finite (hkd : k ≤ d) (hs : 0 < s) (hμ : ADR par s C μ)
    (i : ℕ) (hp : p ∈ S) {r : ℝ} (hr : 0 < r) :
    betaSq par μ s k (G.center i p) r ≠ ∞ := by
  obtain ⟨_, _, hbound⟩ := betaSq_uniform hkd hs hμ.positive
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    (hbound μ hμ _ (G.center_support i hp) r hr)

/-- A descendant center is in the ancestor cell, hence in the inner half
of the enlarged ancestor ball. -/
private theorem center_half (hQ : 0 < Q) (hR : 0 < R) (hh : 2 * J ≤ h)
    (hp : p ∈ S) {i j : ℕ} (hij : i ≤ j) :
    gauge (par (G.center i p) (G.center j p)) ≤ h * (R / Q ^ i) / 2 := by
  have hx := G.nest i j hij p hp (G.center_mem j p hp)
  have hd : gauge (par (G.center i p) (G.center j p)) < J * (R / Q ^ i) :=
    G.outer i p hp hx
  linarith only [hd, mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ R / Q ^ i)]

/-- The enlarged child ball lies in the enlarged parent ball. -/
theorem child_ball_subset (hQ : 2 ≤ Q) (hR : 0 < R) (hJ : 1 ≤ J) (hh : 2 * J ≤ h)
    (hp : p ∈ S) (i : ℕ) :
    ball par (G.center (i + 1) p) (h * (R / Q ^ (i + 1))) ⊆
      ball par (G.center i p) (h * (R / Q ^ i)) := by
  have hQ₀ := zero_lt_two.trans_le hQ
  have hh₀ : 0 < h := by linarith
  have he : h * (R / Q ^ (i + 1)) * Q = h * (R / Q ^ i) := by
    rw [pow_succ]
    field_simp
  have hhalf : h * (R / Q ^ (i + 1)) ≤ h * (R / Q ^ i) / 2 := by
    linarith only [he, mul_le_mul_of_nonneg_left hQ
      (by positivity : 0 ≤ h * (R / Q ^ (i + 1)))]
  intro z hz
  have hdist : gauge (par (G.center (i + 1) p) z) < h * (R / Q ^ (i + 1)) := hz
  exact (par_triangle (G.center i p) (G.center (i + 1) p) z).trans_lt
    ((add_lt_add_of_le_of_lt (G.center_half hQ₀ hR hh hp (Nat.le_succ i))
      (hdist.trans_le hhalf)).trans_eq (add_halves _))

/-- Adjacent generations cost the square root of the ratio of the
two moment normalizations. -/
theorem beta_child (hkd : k ≤ d) (hs : 0 < s) (hμ : ADR par s C μ)
    (hQ : 2 ≤ Q) (hR : 0 < R) (hJ : 1 ≤ J) (hh : 2 * J ≤ h)
    (hp : p ∈ S) (i : ℕ) :
    G.beta k s h (i + 1) p ≤ Real.sqrt (Q ^ (s + 2)) * G.beta k s h i p := by
  have hQ₀ := zero_lt_two.trans_le hQ
  have hh₀ : 0 < h := by linarith
  have hratio : h * (R / Q ^ i) / (h * (R / Q ^ (i + 1))) = Q := by
    rw [pow_succ]
    field_simp
  have hle := betaSq_le_of_ball_subset μ s k
    (by positivity : 0 < h * (R / Q ^ (i + 1))) (by positivity : 0 < h * (R / Q ^ i))
    (G.child_ball_subset hQ hR hJ hh hp i)
  rw [hratio] at hle
  have hf := G.beta_finite hkd hs hμ i hp (by positivity : 0 < h * (R / Q ^ i))
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf) hle
  have hpow : 0 ≤ Q ^ (s + 2) := by positivity
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hpow] at hreal
  rw [G.beta_value k s h _ hp, G.beta_value k s h i hp]
  exact (Real.sqrt_le_sqrt hreal).trans_eq (Real.sqrt_mul hpow _)

private theorem discount_pow (hQ : 0 < Q) (l : ℕ) :
    (Q ^ l) ^ (-1 / 4 : ℝ) = (Q ^ (-1 / 4 : ℝ)) ^ l := by
  rw [← Real.rpow_natCast_mul hQ.le, ← Real.rpow_mul_natCast hQ.le, mul_comm (l : ℝ)]

/-- Squaring the discounted ancestor comparison changes the quarter
power in the coefficient to a half power in the squared moment. -/
private theorem ancestor_square (hQ : 0 < Q) {l : ℕ} {u δ : ℝ} (hu : 0 ≤ u)
    (hanc : (Q ^ (-1 / 4 : ℝ)) ^ l * u ≤ M * δ) :
    u ^ 2 ≤ M ^ 2 * δ ^ 2 * (Q ^ l) ^ (1 / 2 : ℝ) := by
  have hpow : 0 < Q ^ l := by positivity
  rw [← discount_pow hQ l, show (-1 / 4 : ℝ) = -(1 / 4) by ring, Real.rpow_neg hpow.le,
    inv_mul_le_iff₀ (by positivity)] at hanc
  refine (pow_le_pow_left₀ hu hanc 2).trans_eq ?_
  rw [mul_pow, mul_pow M, ← Real.rpow_mul_natCast hpow.le, mul_comm]
  norm_num

/-- Reverse the levels along the chain from i to i+t. The witness at
offset l has exactly Q^l times the enlarged radius of the last cell. -/
theorem dominant_ball (hkd : k ≤ d) (hs : 0 < s) (hμ : ADR par s C μ)
    (hQ : 2 ≤ Q) (hR : 0 < R) (hJ : 1 ≤ J) (hh : 2 * J ≤ h)
    (hD : Below par μ (h * R)) (hp : p ∈ S) (i t : ℕ)
    (htop : M * (Q ^ (-1 / 4 : ℝ)) ^ t ≤ G.beta k s h (i + t) p)
    (hanc : ∀ l ≤ t, (Q ^ (-1 / 4 : ℝ)) ^ (t - l) * G.beta k s h (i + l) p ≤
      M * G.beta k s h (i + t) p) :
    DominantBall μ k s M Q (G.center (i + t) p) (h * (R / Q ^ (i + t)))
      (G.beta k s h (i + t) p) := by
  have hQ₀ := zero_lt_two.trans_le hQ
  have hh₀ : 0 < h := by linarith
  let y (l : ℕ) := G.center (i + (t - l)) p
  have hscale (l : ℕ) (hl : l ≤ t) :
      h * (R / Q ^ (i + t)) * Q ^ l = h * (R / Q ^ (i + (t - l))) := by
    rw [show i + t = i + (t - l) + l by omega, pow_add]
    field_simp
  refine ⟨G.beta_sq_real k s h (i + t) hp, t, y, ?_, ?_, ?_, ?_⟩
  · apply hD.mono
    rw [hscale t le_rfl, Nat.sub_self, Nat.add_zero]
    exact mul_le_mul_of_nonneg_left
      (div_le_self hR.le (one_le_pow₀ (one_le_two.trans hQ))) hh₀.le
  · rw [discount_pow hQ₀]
    exact htop
  · intro l hl
    rw [hscale l hl]
    exact G.center_half hQ₀ hR hh hp (Nat.add_le_add_left (Nat.sub_le t l) i)
  · intro l hl
    have hle := hanc (t - l) (Nat.sub_le t l)
    rw [show t - (t - l) = l by omega] at hle
    have hpos : 0 ≤ G.beta k s h (i + (t - l)) p := by
      rw [G.beta_value k s h _ hp]
      exact Real.sqrt_nonneg _
    have hf := G.beta_finite hkd hs hμ (i + (t - l)) hp
      (by positivity : 0 < h * (R / Q ^ (i + (t - l))))
    unfold y
    rw [hscale l hl, ← ENNReal.ofReal_toReal hf, G.beta_sq_real k s h _ hp]
    exact ENNReal.ofReal_le_ofReal (ancestor_square hQ₀ hpos hle)

end Lattice
end Parabolic
