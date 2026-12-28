-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.CanonicalBessel
public import Parabolic.ThetaTests

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ : Measure (Point d)} {s A L c W Q : ℝ}

/-- The lattice Bessel estimate with the scale ratio specialized to
1/Q. The origin of the level numbering may be moved freely. -/
def NetBudget (μ : Measure (Point d)) (s Q c W : ℝ) (F : ℝ → Point d → ℝ≥0∞) : Prop :=
  ∀ z ∈ μ.support, ∀ R : ℝ, 0 < R →
    ∀ r : ℝ, 0 < r → r ≤ R → Below par μ r → ∀ n : ℕ, ∀ J : ℕ → Finset (Point d),
    (∀ i < n, (↑(J i) : Set (Point d)) ⊆ μ.support ∩ closedBall par z R) →
    (∀ i < n, (↑(J i) : Set (Point d)).Pairwise (fun y w => c*(r/Q^i) ≤ gauge (par y w))) →
    (∑ i ∈ Finset.range n, ∑ x ∈ J i, F (r/Q^i) x) ≤ ENNReal.ofReal (W*R^s)

theorem NetBudget.finite {F : ℝ → Point d → ℝ≥0∞} (hn : NetBudget μ s Q c W F)
    {x : Point d} (hx : x ∈ μ.support) {r : ℝ} (hr : 0 < r) (hd : Below par μ r) :
    F r x < ∞ := by
  have ht := hn x hx r hr r hr le_rfl hd 1 (fun _ => {x})
    (by
      intro i _ y hy
      have he : y = x := Finset.mem_singleton.mp hy
      subst y
      refine ⟨hx,?_⟩
      change gauge (par x x) ≤ r
      simpa [par] using hr.le)
    (by intro i _; simp)
  simp only [Finset.sum_range_one,pow_zero,div_one,Finset.sum_singleton] at ht
  exact ht.trans_lt ENNReal.ofReal_lt_top

end Parabolic
