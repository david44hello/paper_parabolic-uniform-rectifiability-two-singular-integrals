-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.ProductOdd
public import Parabolic.SharpTime

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

/-- The product estimate in Hoffman–Jaye Theorem 7.1(A), restricted to
the regular products used here, follows from the two metric theorems
and reflection invariance of the spatial volume. -/
theorem direct_half {d k : ℕ} (hk : k < d) (ha : Inputs.AHPar d)
    (hu : Inputs.HLYYUniform d) :
    let s := (k:ℝ)+2
    ∃ (μ : Measure (Point d)) (C c P : ℝ),
      0 < C ∧ 0 < c ∧ 0 < P ∧ ADR par s C μ ∧ (∀ R, Below par μ R) ∧
      TimeCount μ (1/2) c ∧ Annular par μ (evenHeat s) P ∧
      (∀ (B : ℕ → ℝ) (K : Point d → ℝ), OddClass s B K →
        ∃ M : ℝ, 0 < M ∧ MaxBound par μ K M) ∧
      ∀ M : ℝ, ¬ Square par μ s k M := by
  intro s
  obtain ⟨γ,D,hγ,hne,hD,hg⟩ := half_time_exists
  obtain ⟨V,_,hV⟩ := exists_le_submodule_finrank_eq
    (show k + 1 ≤ d by omega) (⊥ : Submodule ℝ (Space d)) (by simp)
  obtain ⟨L⟩ : Nonempty (Space (k+1) →ₗᵢ[ℝ] Space d) := by
    rw [← hV]
    exact ⟨V.subtypeₗᵢ.comp (stdOrthonormalBasis ℝ V).repr.symm.toLinearIsometry⟩
  let μ := productModel par 0 L γ
  obtain ⟨hE,hdiam,C,hC,hμ⟩ := half_product hk L γ hγ hne hD hg
  obtain ⟨c,hc,hcount⟩ := half_count d k L γ hγ hne D hD hg μ hE
  have hs : 0 < s := by unfold s; positivity
  have hodd := odd_on_product ha hu L γ hγ hs hμ
  obtain ⟨P,hP,hheat⟩ := even_of_odd μ s hs hμ hodd
  exact ⟨μ,C,c,P,hC,hc,hP,hμ,hdiam,hcount,hheat,hodd,non_square_half L γ.support μ hμ hdiam hE⟩

end Parabolic
