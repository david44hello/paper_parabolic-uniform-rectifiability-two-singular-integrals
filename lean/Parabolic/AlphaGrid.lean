-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Inputs.CaoGrid
public import Parabolic.GridAmbient
public import Parabolic.GridCoefficients
public import Parabolic.TreeBounds
public import Parabolic.GridCenters
public import Parabolic.StoppedEstimate

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

/-- Comparison of squared coefficients on the top transfers the packing
estimate on every finite subtree, with the same beta term. -/
theorem StopGrid.PlanePacking.of_sq_le {X : Type} [MeasurableSpace X] {S : Set X}
    {G : StopGrid S} {μ : Measure X} {β α γ : ℕ → X → ℝ} {D P : ℝ}
    (hp : G.PlanePacking μ β γ P) (hfin : μ S < ∞)
    (ha : G.Adapted α) (hg : G.Adapted γ)
    (hle : ∀ i, ∀ p ∈ S, (α i p) ^ 2 ≤ D ^ 2 * (γ i p) ^ 2) :
    G.PlanePacking μ β α (D ^ 2 * P) := by
  intro x hx i n E ht
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hp x hx i n E ht) (sq_nonneg D))
  unfold StopGrid.cost
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t ht' => ?_
  have hEt := ht.1 t (Finset.mem_range.mp ht')
  have hsub := hEt.2.1.trans (G.sub i x hx)
  rw [← integral_const_mul]
  refine setIntegral_mono_on ((ha.integrable_sq hfin (i + t)).mono_set hsub)
    (Integrable.const_mul ((hg.integrable_sq hfin (i + t)).mono_set hsub) _) hEt.1 ?_
  exact fun p hpt => hle (i + t) p (hsub hpt)

variable {d k : ℕ} {s C L D : ℝ}

namespace Lattice

variable {μ : Measure (Point d)} {S : Set (Point d)} {Q R c J h P : ℝ}
  (G : Lattice μ S Q R c J)

/-- Apply the comparison at each cell center. The cap ensures the upper
bound is finite even when the untruncated group error is infinite. -/
theorem alpha_sq_le_ambient (hQ : 2 ≤ Q) (hR : 0 < R) (hd : Below par μ R)
    (hD : 0 < D)
    (hcmp : ∀ p ∈ μ.support, ∀ r : ℝ, 0 < r → Below par μ r →
      alphaError μ k s p r L ≤ ENNReal.ofReal D *
        min 1 (groupAlpha (lifted μ) k s (subgroup d p) r (10 * L))) :
    ∀ i, ∀ p ∈ S, (G.alpha k s L i p) ^ 2 ≤ D ^ 2 * (G.ambient k s (10 * L) i p) ^ 2 := by
  intro i p hp
  have hq := one_le_two.trans hQ
  have hr : 0 < R / Q ^ i := div_pos hR (pow_pos (zero_lt_one.trans_le hq) _)
  have hb := hd.mono (div_le_self hR.le (one_le_pow₀ hq : 1 ≤ Q ^ i))
  have he := hcmp _ (G.center_support i hp) _ hr hb
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    ((min_le_left _ _).trans_lt ENNReal.one_lt_top).ne) he
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD.le] at hreal
  rw [alpha, ambient, indicator_of_mem hp, indicator_of_mem hp]
  exact (pow_le_pow_left₀ ENNReal.toReal_nonneg hreal 2).trans_eq (mul_pow _ _ 2)

/-- Transfer ambient packing to the intrinsic coefficients on a fixed grid. -/
theorem intrinsic_packing (hk : k < d) (hμ : ADR par s C μ)
    (hQ : 2 ≤ Q) (hR : 0 < R) (hd : Below par μ R) (hD : 0 < D)
    (hcmp : ∀ ν : Measure (Point d), ADR par s C ν →
      ∀ p ∈ ν.support, ∀ r : ℝ, 0 < r → Below par ν r →
        alphaError ν k s p r L ≤ ENNReal.ofReal D *
          min 1 (groupAlpha (lifted ν) k s (subgroup d p) r (10 * L)))
    (hp : G.toStopGrid.PlanePacking μ (G.liftedBeta k s h) (G.ambient k s (10 * L)) P) :
    G.toStopGrid.PlanePacking μ (G.beta k s h) (G.alpha k s L) (D ^ 2 * P) := by
  rw [G.liftedBeta_eq_beta hk.le] at hp
  exact hp.of_sq_le (G.top_lt_top hμ) (G.alpha_adapted k s L) (G.ambient_adapted k s (10 * L))
    (G.alpha_sq_le_ambient hQ hR hd hD (hcmp μ hμ))

end Lattice

/-- The intrinsic grid conclusion of Lemma 2.1. The ratio, geometric
constants, and beta enlargement are chosen before the alpha aperture. -/
theorem intrinsic_packing_of_comparison (hCao : Inputs.Cao31 d k) (hk : k < d)
    (hs : s = (k : ℝ) + 2) (hC : 0 < C)
    (hcmp : ∀ L : ℝ, 1 ≤ L → ∃ D : ℝ, 0 < D ∧
      ∀ μ : Measure (Point d), ADR par s C μ →
      ∀ p ∈ μ.support, ∀ r : ℝ, 0 < r → Below par μ r →
        alphaError μ k s p r L ≤ ENNReal.ofReal D *
          min 1 (groupAlpha (lifted μ) k s (subgroup d p) r (10 * L))) :
    ∃ Q c J h : ℝ, 2 ≤ Q ∧ 0 < c ∧ c ≤ 1 ∧ 1 ≤ J ∧ 10 * (1 + J) < h ∧
    ∀ L : ℝ, 1 ≤ L → ∃ P : ℝ, 0 < P ∧
    ∀ μ : Measure (Point d), ADR par s C μ →
    ∀ x ∈ μ.support, ∀ r : ℝ, 0 < r → Below par μ (Q * r) →
    ∃ R : ℝ, r ≤ R ∧ R ≤ Q * r ∧ ∃ I : Finset (Set (Point d)),
      (↑I : Set (Set (Point d))).PairwiseDisjoint id ∧
      μ.support ∩ ball par x r ⊆ ⋃ S ∈ I, S ∧
      ∀ S ∈ I, (S ∩ ball par x r).Nonempty ∧
        ∃ G : Lattice μ S Q R c J,
          G.toStopGrid.PlanePacking μ (G.beta k s h) (G.alpha k s L) P := by
  obtain ⟨Q, c, J, h, hQ, hc, hc', hJ, hh, hgrid⟩ := hCao (by omega) hk C hC
  rw [← hs] at hgrid
  refine ⟨Q, c, J, h, hQ, hc, hc', hJ, hh, ?_⟩
  intro L hL
  obtain ⟨D, hD, hcomp⟩ := hcmp L hL
  obtain ⟨P, hP, hcover⟩ := hgrid (10 * L) (by linarith)
  refine ⟨D ^ 2 * P, by positivity, ?_⟩
  intro μ hμ x hx r hr hdiam
  obtain ⟨R, hlo, hhi, I, hdis, hcov, hcells⟩ :=
    hcover μ hμ.lifted x hx r hr ((below_lifted μ _).mpr hdiam)
  refine ⟨R, hlo, hhi, I, hdis, hcov, ?_⟩
  intro S hS
  obtain ⟨hint, G, hp⟩ := hcells S hS
  exact ⟨hint, G, G.intrinsic_packing hk hμ hQ (hr.trans_le hlo) (hdiam.mono hhi) hD hcomp hp⟩

end Parabolic
