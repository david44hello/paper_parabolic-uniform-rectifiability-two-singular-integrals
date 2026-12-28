-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddGrid
public import Parabolic.OddPacket
public import Parabolic.OddLocalAnti
public import Parabolic.OddBumpError
public import Parabolic.HOddGrid
public import Parabolic.HOddLocalAnti
public import Parabolic.HOddBumpError

@[expose] public section
open MeasureTheory Set
noncomputable section
namespace Parabolic.Odd.Heis

/-- The fine part is a sum of centered bumps and errors quadratic in the
grid coefficients. Both contributions are controlled by the grid energy. -/
theorem fine_l1 (n k N : ℕ) {s A B C P Q : ℝ} (hs : s = (k : ℝ) + 2)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hP : 0 < P) (hQ : 0 < Q) :
    ∃ D : ℝ, 0 < D ∧ ∀ μ : Measure (Point (n+n)), ADR (groupDiff n) s C μ →
      ∀ p ∈ μ.support, ∀ R : ℝ, 0 < R → ∀ (I : Finset ℤ) (G : LocalGrid μ k s A B N p R I),
      ∀ χ : Point (n+n) → ℝ, Test (R / 16) Q χ →
      ∀ H : ℤ → Point (n+n) → ℝ, (∀ i ∈ I, Response k s P (H i)) →
        let f := fun i x => χ x * conv μ (dilated s (dyadicRadius i) (H i)) x
        let F := fun x => ∑ i ∈ I, ∑ U ∈ G.J i,
          recentered (fun y => G.θ i U y * f i y) (∫ y, G.θ i U y * f i y ∂μ)
            (normalizedZeta (groupDiff n) μ U (dyadicRadius i)) x
        Integrable F μ ∧ (∫ x in ball (groupDiff n) p (R / 16), |F x| ∂μ) ≤ D * R ^ s := by
  have hs₀ : 0 < s := by rw [hs]; positivity
  let K := max P (4 * B * Q)
  have hK : 0 < K := hP.trans_le (le_max_left _ _)
  obtain ⟨T, hT, hlocal⟩ := local_anti n k hs hC hA hK
  obtain ⟨D, hD, hsum⟩ := bump_error n hs₀ hC hT
    (by positivity : 0 < A * ((N : ℝ) + 1)) N
  refine ⟨D, hD, ?_⟩
  intro μ hμ p hp R hR I G χ hχ H hH f F
  let v := fun i U => recentered (fun y => G.θ i U y * f i y)
    (∫ y, G.θ i U y * f i y ∂μ) (normalizedZeta (groupDiff n) μ U (dyadicRadius i))
  refine hsum μ hμ p hp R hR I G.J G.overlap G.e G.energy v ?_
  intro i hi U hU
  have hr := dyadic_pos i
  have hχi : Test (dyadicRadius i) Q χ :=
    hχ.mono hr (by linarith [G.small i hi]) hQ.le le_rfl
  let η := fun y => G.θ i U y * χ y
  have hη : Test (dyadicRadius i) K η :=
    ((G.test i hi U hU).mul hχi hr hB.le hQ.le).mono hr le_rfl
      (by positivity) (le_max_right _ _)
  have hsub : Function.support η ⊆ closedBall (groupDiff n) U (2 * dyadicRadius i) := by
    intro x hx
    apply G.slice hi hU
    intro hz
    exact hx (by simp [η, hz])
  obtain ⟨a, L, c, hfit⟩ := G.fits i hi U hU
  have hresp : Response k s K (H i) := (hH i hi).mono (le_max_left _ _)
  have hcell := hlocal μ hμ _ hr (G.below_one hi) U (G.centers i hi U hU).1
    (G.e i U) (G.nonneg i hi U hU) a L c hfit (H i) hresp.block hresp.vanish
    (hresp.plane _ hr a L) η hη hsub
  simpa only [v, f, η, ← mul_assoc] using hcell

end Parabolic.Odd.Heis
