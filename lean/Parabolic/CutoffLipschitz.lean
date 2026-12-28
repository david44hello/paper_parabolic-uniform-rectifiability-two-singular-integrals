-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Zeta
public import Parabolic.BulkPair

@[expose] public section
open MeasureTheory
noncomputable section
namespace Parabolic

variable {d : ℕ}

/-- For the cutoff term in the product difference, evaluate v at an
endpoint in the support of the cutoff. No global bound on v is needed. -/
theorem cutoff_lipschitz {v : Point d → ℝ} {F h : ℝ} (hF : 0 < F) (hh : 0 < h)
    (hv : ∀ p q, |v p - v q| ≤ F * gauge (par p q)) :
    let χ := zetaTent par (0 : Point d) h
    ∃ L : ℝ, 0 < L ∧ ∀ p q, |χ p ^ 2 * v p - χ q ^ 2 * v q| ≤ L * gauge (par p q) := by
  intro χ
  let M := |v 0| + 2 * h * F
  have hM : 0 < M := by unfold M; positivity
  have hbound (p : Point d) (hp : χ p ≠ 0) : |v p| ≤ M := by
    have hx : gauge (par 0 p) ≤ 2 * h := zetaTent_support par 0 hh hp
    calc
      _ = |v 0 - (v 0 - v p)| := by rw [sub_sub_cancel]
      _ ≤ |v 0| + |v 0 - v p| := abs_sub _ _
      _ ≤ |v 0| + F * (2 * h) :=
        add_le_add le_rfl ((hv 0 p).trans (mul_le_mul_of_nonneg_left hx hF.le))
      _ = M := by unfold M; ring
  have hsq (p q : Point d) : |χ p ^ 2 - χ q ^ 2| ≤ 2 * (gauge (par p q) / h) := by
    have hp : χ p ∈ Set.Icc (0 : ℝ) 1 := zetaTent_bounds par 0 h p
    have hq : χ q ∈ Set.Icc (0 : ℝ) 1 := zetaTent_bounds par 0 h q
    rw [show χ p ^ 2 - χ q ^ 2 = (χ p + χ q) * (χ p - χ q) by ring,
      abs_mul, abs_of_nonneg (add_nonneg hp.1 hq.1)]
    exact mul_le_mul (by linarith only [hp.2, hq.2])
      (zetaTent_lip par_triangle gauge_par_comm 0 hh p q) (abs_nonneg _) zero_le_two
  let L := 2 * M / h + F
  have hL : 0 < L := by unfold L; positivity
  have step (p q : Point d) (hp : χ p ≠ 0) :
      |χ p ^ 2 * v p - χ q ^ 2 * v q| ≤ L * gauge (par p q) := by
    have hq : χ q ∈ Set.Icc (0 : ℝ) 1 := zetaTent_bounds par 0 h q
    have he : χ p ^ 2 * v p - χ q ^ 2 * v q =
        (χ p ^ 2 - χ q ^ 2) * v p + χ q ^ 2 * (v p - v q) := by ring
    rw [he]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (χ q))]
    calc
      _ ≤ 2 * (gauge (par p q) / h) * M + F * gauge (par p q) :=
        add_le_add (mul_le_mul (hsq p q) (hbound p hp) (abs_nonneg _)
          ((abs_nonneg _).trans (hsq p q)))
          ((mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hq.1 hq.2)).trans (hv p q))
      _ = _ := by unfold L; ring
  refine ⟨L, hL, ?_⟩
  intro p q
  by_cases hp : χ p = 0
  · by_cases hq : χ q = 0
    · simpa [hp, hq] using mul_nonneg hL.le (gauge_nonneg (par p q))
    · rw [abs_sub_comm, gauge_par_comm]
      exact step q p hq
  exact step p q hp

/-- A constant shift of the height cancels in every pair difference. -/
theorem outerPair_sub_const (μ : Measure (Point d)) (s : ℝ) (g v : Point d → ℝ)
    (m b : ℝ) :
    outerPair μ s g (fun p => v p - m) b = outerPair μ s g v b := by
  simp only [outerPair, weightedPair, sub_sub_sub_cancel_right]

end Parabolic
