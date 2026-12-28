-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.NormTest
public import Parabolic.Definitions

@[expose] public section
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Parabolic
variable {d : ℕ}

/-- On a fixed subset of finite positive measure, every sharp annulus has a point
of convergence where the test of a finite-measure indicator is uniformly small. -/
theorem Annular.small_value {δ : Diff d} {μ : Measure (Point d)}
    {K : Point d → ℝ} {M : ℝ} (hb : Annular δ μ K M) (hM : 0 < M)
    {A B : Set (Point d)} (hmA : MeasurableSet A) (hmB : MeasurableSet B)
    (hpos : 0 < μ A) (hfin : μ A ≠ ∞) (hB : μ B ≠ ∞) :
    ∃ L : ℝ, 0 < L ∧ ∀ a b : ℝ, 0 < a → a < b →
      ∃ p ∈ A ∩ μ.support,
        IntegrableOn (fun q => B.indicator (fun _ => (1:ℝ)) q • K (δ p q))
          {q | gauge (δ p q) ∈ Ioo a b} μ ∧
        integralOn δ μ K (B.indicator fun _ => 1) (Ioo a b) p < L := by
  have ha : 0 < (μ A).toReal := ENNReal.toReal_pos hpos.ne' hfin
  let T := M^2 * (μ B).toReal / (μ A).toReal
  let L := Real.sqrt T + 1
  have ht : 0 ≤ T := by unfold T; positivity
  have hl : 0 < L := by unfold L; positivity
  have hgt : M^2 * (μ B).toReal < L^2 * (μ A).toReal := by
    rw [← div_lt_iff₀ ha]
    change T < (Real.sqrt T + 1)^2
    nlinarith [Real.sq_sqrt ht, Real.sqrt_nonneg T]
  refine ⟨L,hl,?_⟩
  intro a b ha' hab
  have hf := memLp_indicator_const 2 hmB.nullMeasurableSet (1 : ℝ) (Or.inr hB)
  obtain ⟨hc,_,hu⟩ := hb a b ha' hab _ hf
  by_contra hnone
  refine hgt.not_ge (indicator_test μ hmA hmB hB hl.le hM.le ?_ hu)
  filter_upwards [hc,Measure.support_mem_ae (μ := μ)] with p hp hps
  intro hpA
  exact le_of_not_gt (fun h => hnone ⟨p,⟨hpA,hps⟩,hp,h⟩)
end Parabolic
