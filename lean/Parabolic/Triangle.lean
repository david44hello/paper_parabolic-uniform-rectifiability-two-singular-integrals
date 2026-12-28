-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Geometry

@[expose] public section
open scoped RealInnerProductSpace
namespace Parabolic
variable {d : ℕ}

theorem gauge_add_le (x y : Point d) : gauge (x + y) ≤ gauge x + gauge y := by
  have hgauge_nonneg : ∀ z : Point d, 0 ≤ gauge z := fun z => by
    dsimp only [gauge]
    exact Real.sqrt_nonneg _
  have hgauge_sq : ∀ z : Point d, gauge z ^ 2 = Real.sqrt (‖z.1‖ ^ 4 + 16 * z.2 ^ 2) := fun z => by
    dsimp only [gauge]
    exact Real.sq_sqrt (Real.sqrt_nonneg _)
  have h2d : ∀ a₁ b₁ a₂ b₂ : ℝ,
      Real.sqrt ((a₁ + a₂) ^ 2 + (b₁ + b₂) ^ 2) ≤
        Real.sqrt (a₁ ^ 2 + b₁ ^ 2) + Real.sqrt (a₂ ^ 2 + b₂ ^ 2) := by
    intro a₁ b₁ a₂ b₂
    simpa only [Complex.norm_eq_sqrt_sq_add_sq, Complex.add_re, Complex.add_im] using
      norm_add_le (⟨a₁,b₁⟩ : ℂ) ⟨a₂,b₂⟩
  have hnorm : ‖x.1 + y.1‖ ^ 4 ≤ ((‖x.1‖ + ‖y.1‖) ^ 2) ^ 2 := by
    rw [← pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le x.1 y.1) 4
  have hc_nonneg : 0 ≤ 2 * ‖x.1‖ * ‖y.1‖ := by positivity
  have hspatial : 2 * ‖x.1‖ * ‖y.1‖ ≤ 2 * gauge x * gauge y := by
    have hxy : ‖x.1‖ * ‖y.1‖ ≤ gauge x * gauge y :=
      mul_le_mul (spatial_le_gauge x) (spatial_le_gauge y) (norm_nonneg _) (hgauge_nonneg x)
    linarith
  have htri1 := h2d (‖x.1‖ ^ 2 + ‖y.1‖ ^ 2) (4 * x.2 + 4 * y.2) (2 * ‖x.1‖ * ‖y.1‖) 0
  have htri2 := h2d (‖x.1‖ ^ 2) (4 * x.2) (‖y.1‖ ^ 2) (4 * y.2)
  have hsq : gauge (x + y) ^ 2 ≤ (gauge x + gauge y) ^ 2 := by
    calc gauge (x + y) ^ 2
        = Real.sqrt (‖(x + y).1‖ ^ 4 + 16 * (x + y).2 ^ 2) := hgauge_sq (x + y)
      _ = Real.sqrt (‖x.1 + y.1‖ ^ 4 + 16 * (x.2 + y.2) ^ 2) := rfl
      _ ≤ Real.sqrt (((‖x.1‖ + ‖y.1‖) ^ 2) ^ 2 + 16 * (x.2 + y.2) ^ 2) :=
          Real.sqrt_le_sqrt (by linarith [hnorm])
      _ = Real.sqrt ((‖x.1‖ ^ 2 + ‖y.1‖ ^ 2 + 2 * ‖x.1‖ * ‖y.1‖) ^ 2 +
            (4 * x.2 + 4 * y.2 + 0) ^ 2) := by
          congr 1; ring
      _ ≤ Real.sqrt ((‖x.1‖ ^ 2 + ‖y.1‖ ^ 2) ^ 2 + (4 * x.2 + 4 * y.2) ^ 2) +
            Real.sqrt ((2 * ‖x.1‖ * ‖y.1‖) ^ 2 + 0 ^ 2) := htri1
      _ = Real.sqrt ((‖x.1‖ ^ 2 + ‖y.1‖ ^ 2) ^ 2 + (4 * x.2 + 4 * y.2) ^ 2) +
            2 * ‖x.1‖ * ‖y.1‖ := by
          rw [show (2 * ‖x.1‖ * ‖y.1‖) ^ 2 + (0 : ℝ) ^ 2 = (2 * ‖x.1‖ * ‖y.1‖) ^ 2 by ring,
              Real.sqrt_sq hc_nonneg]
      _ ≤ (Real.sqrt ((‖x.1‖ ^ 2) ^ 2 + (4 * x.2) ^ 2) +
            Real.sqrt ((‖y.1‖ ^ 2) ^ 2 + (4 * y.2) ^ 2)) + 2 * ‖x.1‖ * ‖y.1‖ := by
          linarith [htri2]
      _ = Real.sqrt (‖x.1‖ ^ 4 + 16 * x.2 ^ 2) + Real.sqrt (‖y.1‖ ^ 4 + 16 * y.2 ^ 2) +
            2 * ‖x.1‖ * ‖y.1‖ := by
          have hxr : (‖x.1‖ ^ 2) ^ 2 + (4 * x.2) ^ 2 = ‖x.1‖ ^ 4 + 16 * x.2 ^ 2 := by ring
          have hyr : (‖y.1‖ ^ 2) ^ 2 + (4 * y.2) ^ 2 = ‖y.1‖ ^ 4 + 16 * y.2 ^ 2 := by ring
          rw [hxr, hyr]
      _ = gauge x ^ 2 + gauge y ^ 2 + 2 * ‖x.1‖ * ‖y.1‖ := by
          rw [← hgauge_sq x, ← hgauge_sq y]
      _ ≤ gauge x ^ 2 + gauge y ^ 2 + 2 * gauge x * gauge y := by
          linarith [hspatial]
      _ = (gauge x + gauge y) ^ 2 := by ring
  calc gauge (x + y)
      = Real.sqrt (gauge (x + y) ^ 2) := (Real.sqrt_sq (hgauge_nonneg (x + y))).symm
    _ ≤ Real.sqrt ((gauge x + gauge y) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = gauge x + gauge y := Real.sqrt_sq (add_nonneg (hgauge_nonneg x) (hgauge_nonneg y))

theorem par_triangle (x y z : Point d) :
    gauge (par x z) ≤ gauge (par x y) + gauge (par y z) := by
  have h : par x z = par x y + par y z := by
    change x - z = (x - y) + (y - z)
    abel
  rw [h]
  exact gauge_add_le (par x y) (par y z)
end Parabolic
