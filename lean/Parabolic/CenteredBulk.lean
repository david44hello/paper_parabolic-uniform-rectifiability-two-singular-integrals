-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.BulkPair

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d : ℕ}

/-- The symmetrized heat pairing with both variables restricted to the
ball of radius R about x. -/
def bulkPairAt (μ : Measure (Point d)) (s : ℝ) (g v : Point d → ℝ)
    (x : Point d) (R : ℝ) : ℝ :=
  let ρ := μ.restrict (ball par x R)
  (∫ z : Point d × Point d, (v z.1-v z.2) * (g z.1-g z.2) *
    heat s (par z.1 z.2) ∂ρ.prod ρ) / 2

/-- The same pairing with a scalar weight on the difference variable. -/
def weightedPairAt (μ : Measure (Point d)) (s : ℝ) (g v : Point d → ℝ)
    (x : Point d) (R : ℝ) (m : Point d → ℝ) : ℝ :=
  let ρ := μ.restrict (ball par x R)
  (∫ z : Point d × Point d, (v z.1-v z.2) * (g z.1-g z.2) *
    heat s (par z.1 z.2) * m (par z.1 z.2) ∂ρ.prod ρ) / 2

@[simp] theorem weightedPairAt_zero (μ : Measure (Point d)) (s : ℝ) (g v : Point d → ℝ)
    (R : ℝ) (m : Point d → ℝ) :
    weightedPairAt μ s g v 0 R m = weightedPair μ s g v R m := rfl

@[simp] theorem bulkPairAt_zero (μ : Measure (Point d)) (s : ℝ) (g v : Point d → ℝ)
    (R : ℝ) : bulkPairAt μ s g v 0 R = bulkPair μ s g v R := by
  simp only [bulkPairAt, bulkPair, weightedPair, mul_one]

/-- A ball about x lies in the origin ball of radius gauge (par 0 x) + R.
Restricting both factors preserves integrability of the signed pairing. -/
theorem heat_pair_integrable_at {s G R F L : ℝ} {μ : Measure (Point d)}
    {f g : Point d → ℝ} (hs : 0 < s) (hG : 0 < G) (hμ : μ.Regular)
    (hgrowth : ∀ y t, 0 < t → μ (ball par y t) ≤ ENNReal.ofReal (G * t^s))
    (x : Point d) (hR : 0 < R) (hf : Continuous f) (hg : Continuous g)
    (hF : 0 < F) (hL : 0 < L)
    (hlf : ∀ p q, |f p - f q| ≤ F * gauge (par p q))
    (hlg : ∀ p q, |g p - g q| ≤ L * gauge (par p q)) :
    let ρ := μ.restrict (ball par x R)
    Integrable (fun z : Point d × Point d =>
      (f z.1 - f z.2) * (g z.1 - g z.2) * heat s (par z.1 z.2)) (ρ.prod ρ) := by
  have hpos : 0 < gauge (par 0 x) + R := add_pos_of_nonneg_of_pos (gauge_nonneg _) hR
  have hsub : ball par x R ⊆ ball par 0 (gauge (par 0 x) + R) := by
    intro y hy
    exact (par_triangle 0 x y).trans_lt (add_lt_add_right (show gauge (par x y) < R from hy) _)
  have hle := Measure.restrict_mono_set μ hsub
  exact (heat_pair_integrable hs hG hμ hgrowth hpos hf hg hF hL hlf hlg).mono_measure
    (Measure.prod_mono hle hle)

end Parabolic
