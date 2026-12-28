-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddChain
public import Parabolic.OddFine
public import Parabolic.OddProjectionGrid
public import Parabolic.OddTransfers
public import Parabolic.OddCoarse
public import Parabolic.OddCoefficients
public import Parabolic.HOddChain
public import Parabolic.HOddFine
public import Parabolic.HOddProjectionGrid
public import Parabolic.HOddTransfers
public import Parabolic.HOddCoarse
public import Parabolic.HOddCoefficients

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic.Odd.Heis


/-- Antisymmetric testing. The local mean corrections are telescoped
through the same grids on which the pair discrepancies were measured. -/
theorem anti_l1 (n k N : ℕ) {s A B C P : ℝ} (hs : s = (k : ℝ) + 2)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hP : 0 < P) :
    ∃ D : ℝ, 0 < D ∧ ∀ μ : Measure (Point (n+n)), ADR (groupDiff n) s C μ →
      ∀ p ∈ μ.support, ∀ R : ℝ, 0 < R → ∀ a b : ℤ, a < b →
      LocalGrid μ k s A B N p R (Finset.Ico a b) → ∀ H : ℤ → Point (n+n) → ℝ,
      (∀ i ∈ Finset.Ico a b, Response k s P (H i) ∧ ∀ z, H i (-z) = -H i z) →
      let f := fun x => ∑ i ∈ Finset.Ico a b, conv μ (dilated s (dyadicRadius i) (H i)) x
      IntegrableOn f (ball (groupDiff n) p (R / 16)) μ ∧
        (∫ x in ball (groupDiff n) p (R / 16), |f x| ∂μ) ≤ D * R ^ s := by
  have hs₀ : 0 < s := by rw [hs]; positivity
  obtain ⟨Q,hQ,hcut⟩ := exists_cutoff n
  obtain ⟨D₁,hD₁,hfine⟩ := fine_l1 n k N hs hA hB hC hP hQ
  obtain ⟨T,hT,hpair⟩ := paired_charge n k N hs hC hA hB hP
    (by positivity : 0 < 4 * B * Q + 4 * (4 * B * B) * Q)
  obtain ⟨D₂,hD₂,hcoef⟩ := coefficient_bounds n k N hs₀ hA hB hC hQ hT
  obtain ⟨D₃,hD₃,hnext⟩ := transfer_l1 n k N hs₀ hA hB hC hD₂
  refine ⟨D₁ + D₂ + D₃, by positivity, ?_⟩
  intro μ hμ p hp R hR a b hab G H hH f
  obtain ⟨χ,hχ,_,hone,hzero⟩ := hcut p R hR
  let F := fun j x => χ x * conv μ (dilated s (dyadicRadius j) (H j)) x
  have hplanes (j : ℤ) (hj : j ∈ Finset.Ico a b) := (hH j hj).1
  obtain ⟨hi₁,h₁⟩ := hfine μ hμ p hp R hR _ G χ hχ H hplanes
  have htest (h) (hh : h ∈ Finset.Ico a b) (U) (hu : U ∈ G.J h)
      (hU : gauge ((groupDiff n) p U) ≤ R/2) (j) (hj : j ∈ Finset.Ico h b) :=
    let hj' := Finset.Ico_subset_Ico (Finset.mem_Ico.mp hh).1 le_rfl hj
    hpair μ hμ p R a b G h hh U hu hU j hj (H j) (hplanes j hj') (hH j hj').2
  obtain ⟨hm,hc⟩ := hcoef μ hμ p hp R hR a b hab G χ hχ hzero H htest
  obtain ⟨hi₂,h₂⟩ := coarse_l1 hs₀ hA hB hC hR hab G hμ (coarse μ G.θ F a b)
  obtain ⟨hi₃,h₃⟩ := hnext μ hμ p hp R hR a b hab G (coeff μ G.θ F b)
    (fun h hh U hu => (hc h hh U hu).2) (fun h hh U hu => (hc h hh U hu).1)
  have hdec := grid_decomposition G hab hR hμ hχ.continuous hzero hone hplanes
  rw [add_mul, add_mul]
  exact l1_three (F := f) hi₁.integrableOn hi₂.integrableOn hi₃.integrableOn h₁
    (h₂.trans hm) h₃ hdec


end Parabolic.Odd.Heis
