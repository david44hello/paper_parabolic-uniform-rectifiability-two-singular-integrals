-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.LatticeBessel
public import Parabolic.CanonicalHeat

@[expose] public section
open MeasureTheory Set
open scoped ENNReal Classical
noncomputable section
namespace Parabolic

variable {s C b A c M : ℝ}

/-- The lattice bound is uniform over all associated coordinate families.
The aperture may vary after the measure and the operators have been fixed. -/
theorem lattice_heat_bessel_of_associated (hs : 0 < s) (hC : 0 < C) (hb : 0 < b)
    (hA : 0 < A) (hc : 0 < c) (hc' : c ≤ 1) (hM : 0 < M) (d : ℕ) :
    ∃ W : ℝ → ℝ, (∀ L, 1 ≤ L → 0 < W L) ∧
      ∀ μ : Measure (Point d), ADR par s C μ → Spread μ b →
      ∀ (hμ : ∀ x t, 0 < t → μ (ball par x t) ≤ ENNReal.ofReal (A * t^s))
        (T : Fin d → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ),
      (∀ l, ‖T l‖ ≤ M ∧ Inputs.Associated par μ (fun w => evenHeat s w l) (T l)) →
      ∀ L : ℝ, 1 ≤ L → ∀ z ∈ μ.support, ∀ R : ℝ, 0 < R →
      ∀ (I : Finset ℤ) (J : ℤ → Finset (Point d)) (r : ℤ → ℝ),
        (∀ i, 0 < r i) → (∀ i j, i < j → 2*r j ≤ r i) →
        (∀ i ∈ I, r i ≤ R) → (∀ i ∈ I, Below par μ (r i)) →
        (∀ i ∈ I, (↑(J i) : Set (Point d)) ⊆ μ.support ∩ closedBall par z R) →
        (∀ i ∈ I, (↑(J i) : Set (Point d)).Pairwise (fun y z => c*r i ≤ gauge (par y z))) →
        (∑ i ∈ I, ∑ x ∈ J i, ballOscillation hμ T L (r i) x) ≤
          ENNReal.ofReal (W L * R^s) := by
  obtain ⟨B, hB, hk⟩ := evenHeat_par_standard d s
  have hap (L : ℝ) (hL : 1 ≤ L) : 1 ≤ 2*L/c := (le_div_iff₀ hc).mpr (by linarith)
  choose! w hw hpack using fun L (hL : 1 ≤ L) =>
    oscillation_packing hs hC hb (hap L hL) hA hB hM d
  refine ⟨fun L => ((d : ℝ) + 1) * w L, fun L hL => mul_pos (by positivity) (hw L hL), ?_⟩
  intro μ ha hsp hμ T hT L hL z hz R hR I J r hr hdec hle hd hsub hsep
  obtain ⟨m, hm, hround⟩ := lattice_rounding hc r hr hdec
  let F := Function.invFun m
  have hF : ∀ i, F (m i) = i := Function.leftInverse_invFun hm
  have hsmall (i) : dyadicRadius (m i) ≤ r i :=
    (hround i).1.trans (mul_le_of_le_one_left (hr i).le hc')
  have h₁ : ∀ n ∈ I.image m, dyadicRadius n ≤ R := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
    exact (hsmall i).trans (hle i hi)
  have h₂ : ∀ n ∈ I.image m, Below par μ (dyadicRadius n) := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
    exact (hd i hi).mono (hsmall i)
  have h₃ : ∀ n ∈ I.image m, (↑(J (F n)) : Set (Point d)) ⊆ μ.support ∩ closedBall par z R := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
    rw [hF]
    exact hsub i hi
  have h₄ : ∀ n ∈ I.image m, (↑(J (F n)) : Set (Point d)).Pairwise
      (fun y z => dyadicRadius n ≤ gauge (par y z)) := by
    intro n hn
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
    rw [hF]
    exact fun _ hx _ hy hne => (hround i).1.trans (hsep i hi hx hy hne)
  have hcoord (l : Fin d) :
      (∑ i ∈ I, ∑ x ∈ J i, oscillationMass hμ (T l) (2*L/c) (m i) x) ≤
        ENNReal.ofReal (w L * R^s) := by
    have h := hpack L hL μ ha hsp hμ _ (T l) (hk l) (hT l).2 (hT l).1
      z hz R hR (I.image m) (fun n => J (F n)) h₁ h₂ h₃ h₄
    rw [Finset.sum_image hm.injOn] at h
    simpa only [hF] using h
  calc
    _ ≤ ∑ i ∈ I, ∑ x ∈ J i, ∑ l : Fin d, oscillationMass hμ (T l) (2*L/c) (m i) x :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ =>
        ballOscillation_le hμ T x hc hc' (hr i) hL (hround i).1 (hround i).2
    _ = ∑ l : Fin d, ∑ i ∈ I, ∑ x ∈ J i, oscillationMass hμ (T l) (2*L/c) (m i) x := by
      rw [Finset.sum_comm (s := Finset.univ) (t := I)]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ ∑ _l : Fin d, ENNReal.ofReal (w L * R^s) := Finset.sum_le_sum fun l _ => hcoord l
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_assoc, ENNReal.ofReal_mul (by positivity : 0 ≤ (d : ℝ) + 1)]
      apply mul_le_mul_of_nonneg_right _ zero_le
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)

/-- Choose the canonical family once for all apertures L ≥ 1. The growth proof
is supplied by the caller and W is fixed before the measure is chosen. -/
theorem canonical_heat_bessel (hs : 0 < s) (hC : 0 < C) (hb : 0 < b)
    (hA : 0 < A) (hc : 0 < c) (hc' : c ≤ 1) (hM : 0 < M) (d : ℕ) :
    ∃ W : ℝ → ℝ, (∀ L, 1 ≤ L → 0 < W L) ∧
      ∀ μ : Measure (Point d), ADR par s C μ → Spread μ b → Annular par μ (evenHeat s) M →
      ∀ hμ : ∀ x t, 0 < t → μ (ball par x t) ≤ ENNReal.ofReal (A * t^s),
      ∃ T : Fin d → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ,
      (∀ l, ‖T l‖ ≤ M ∧ Canonical μ (fun w => evenHeat s w l) (T l)) ∧
      ∀ L : ℝ, 1 ≤ L → ∀ z ∈ μ.support, ∀ R : ℝ, 0 < R →
      ∀ (I : Finset ℤ) (J : ℤ → Finset (Point d)) (r : ℤ → ℝ),
        (∀ i, 0 < r i) → (∀ i j, i < j → 2*r j ≤ r i) →
        (∀ i ∈ I, r i ≤ R) → (∀ i ∈ I, Below par μ (r i)) →
        (∀ i ∈ I, (↑(J i) : Set (Point d)) ⊆ μ.support ∩ closedBall par z R) →
        (∀ i ∈ I, (↑(J i) : Set (Point d)).Pairwise (fun y z => c*r i ≤ gauge (par y z))) →
        (∑ i ∈ I, ∑ x ∈ J i, ballOscillation hμ T L (r i) x) ≤
          ENNReal.ofReal (W L * R^s) := by
  obtain ⟨W, hW, hw⟩ := lattice_heat_bessel_of_associated hs hC hb hA hc hc' hM d
  refine ⟨W, hW, ?_⟩
  intro μ ha hsp hop hμ
  obtain ⟨T, hT⟩ := hop.exists_canonical_heat hM
  exact ⟨T, hT, hw μ ha hsp hμ T (fun l => ⟨(hT l).1, (hT l).2.associated⟩)⟩

end Parabolic
