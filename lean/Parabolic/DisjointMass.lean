-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Growth
public import Parabolic.ScalarTest
public import Parabolic.Symmetrize
public import Parabolic.Sharp
public import Parabolic.BumpSum

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d : ℕ} {s C : ℝ}

/-- At a fixed scale the open half-radius balls are pairwise disjoint,
including when the separation is attained. -/
theorem separated_half_balls {r : ℝ} {J : Finset (Point d)}
    (hsep : (J : Set (Point d)).Pairwise (fun y z => r ≤ gauge (par y z))) :
    (J : Set (Point d)).PairwiseDisjoint (fun y => ball par y (r / 2)) := by
  intro y hy z hz hne
  refine Set.disjoint_left.mpr ?_
  intro q hq hq'
  have hyq : gauge (par y q) < r / 2 := hq
  have hqz : gauge (par q z) < r / 2 := (gauge_par_comm q z).trans_lt hq'
  exact (hsep hy hz hne).not_gt ((par_triangle y q z).trans_lt
    ((add_lt_add hyq hqz).trans_eq (add_halves r)))

/-- The mass of a separated family in a closed R-ball. Only the small
radius r has to be below the support diameter. -/
theorem disjoint_mass (hs : 0 < s) (hC : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      ∀ x ∈ μ.support, ∀ R r : ℝ, 0 < r → r ≤ R → Below par μ r →
      ∀ J : Finset (Point d), (J : Set (Point d)) ⊆ μ.support ∩ closedBall par x R →
        (J : Set (Point d)).Pairwise (fun y z => r ≤ gauge (par y z)) →
        (J.card : ℝ) * r ^ s ≤ A * R ^ s := by
  obtain ⟨G, hG, hg⟩ := (par_homogeneous (d := d)).upper_growth hs.le hC
  refine ⟨G * C * (3 : ℝ) ^ s, by positivity, ?_⟩
  intro μ hμ x hx R r hr hrR hD J hJ hsep
  have hR := hr.trans_le hrR
  have hsub : (⋃ y ∈ J, ball par y (r / 2)) ⊆ ball par x (3 / 2 * R) := by
    intro q hq
    obtain ⟨y, hy, hyq⟩ := mem_iUnion₂.mp hq
    have hxy : gauge (par x y) ≤ R := (hJ hy).2
    have hlt : gauge (par y q) < r / 2 := hyq
    exact (par_triangle x y q).trans_lt (by linarith only [hxy, hlt, hrR])
  have hu := hg μ hμ x hx (3 / 2 * R) (by positivity)
  have hmass : ENNReal.ofReal (J.card * ((r / 2) ^ s / C)) ≤
      ENNReal.ofReal (G * (3 / 2 * R) ^ s) := by
    calc
      _ = ∑ _y ∈ J, ENNReal.ofReal ((r / 2) ^ s / C) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_natCast]
      _ ≤ ∑ y ∈ J, μ (ball par y (r / 2)) := by
        exact Finset.sum_le_sum fun y hy =>
          (hμ.bounds y (hJ hy).1 _ (half_pos hr) (hD.mono (half_le_self hr.le))).1
      _ = μ (⋃ y ∈ J, ball par y (r / 2)) :=
        (measure_biUnion_finset (separated_half_balls hsep) (fun y _ => measurable_ball y _)).symm
      _ ≤ _ := (measure_mono hsub).trans hu
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmass
  calc
    _ = J.card * ((r / 2) ^ s / C) * (C * (2 : ℝ) ^ s) := by
      rw [Real.div_rpow hr.le (by norm_num)]
      field_simp
    _ ≤ G * (3 / 2 * R) ^ s * (C * (2 : ℝ) ^ s) :=
      mul_le_mul_of_nonneg_right hreal (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3 / 2) hR.le,
        Real.div_rpow (by norm_num : (0 : ℝ) ≤ 3) (by norm_num)]
      field_simp

/-- A finite set of integer levels may have gaps. Measuring the offsets
from its least index embeds the squared weights into the series of ratio 1/4. -/
theorem dyadic_ratio_sq_sum {I : Finset ℤ} {R : ℝ}
    (hr : ∀ i ∈ I, dyadicRadius i ≤ R) :
    ∑ i ∈ I, (dyadicRadius i / R) ^ 2 ≤ 4 / 3 := by
  rcases I.eq_empty_or_nonempty with hI | hI
  · norm_num [hI]
  let m := I.min' hI
  have hm : m ∈ I := I.min'_mem hI
  have hmin (i) (hi : i ∈ I) : m ≤ i := I.min'_le i hi
  have hp (i) : 0 < dyadicRadius i := by unfold dyadicRadius; positivity
  have hR : 0 < R := (hp m).trans_le (hr m hm)
  have hinj : Set.InjOn (fun i => (m - i).natAbs) (I : Set ℤ) := by
    intro i hi j hj he
    have h₁ := hmin i hi
    have h₂ := hmin j hj
    dsimp at he
    omega
  have hq : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hq' : (1 : ℝ) / 4 < 1 := by norm_num
  calc
    _ ≤ ∑ i ∈ I, (1 / 4 : ℝ) ^ (m - i).natAbs := by
      refine Finset.sum_le_sum fun i hi => ?_
      calc
        _ ≤ (dyadicRadius i / dyadicRadius m) ^ 2 :=
          pow_le_pow_left₀ (div_nonneg (hp i).le hR.le)
            (div_le_div_of_nonneg_left (hp i).le (hp m) (hr m hm)) 2
        _ = _ := by
          unfold dyadicRadius
          rw [← bumpWeight_ratio (hmin i hi), bumpWeight, ← pow_mul, Nat.mul_comm, pow_mul]
          norm_num
    _ = ∑ k ∈ I.image (fun i => (m - i).natAbs), (1 / 4 : ℝ) ^ k :=
      (Finset.sum_image hinj).symm
    _ ≤ ∑' k : ℕ, (1 / 4 : ℝ) ^ k :=
      (summable_geometric_of_lt_one hq hq').sum_le_tsum _ (fun _ _ => by positivity)
    _ = _ := by rw [tsum_geometric_of_lt_one hq hq']; norm_num

/-- Summing separated families at all retained dyadic levels costs at most
4/3 times the single-scale constant, uniformly in the finite index set. -/
theorem disjoint_mass_dyadic (hs : 0 < s) (hC : 0 < C) :
    ∃ A' : ℝ, 0 < A' ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      ∀ x ∈ μ.support, ∀ R : ℝ, 0 < R → ∀ (I : Finset ℤ) (J : ℤ → Finset (Point d)),
      (∀ i ∈ I, dyadicRadius i ≤ R) →
      (∀ i ∈ I, Below par μ (dyadicRadius i)) →
      (∀ i ∈ I, (J i : Set (Point d)) ⊆ μ.support ∩ closedBall par x R) →
      (∀ i ∈ I, (J i : Set (Point d)).Pairwise
        (fun y z => dyadicRadius i ≤ gauge (par y z))) →
      (∑ i ∈ I, ∑ _y ∈ J i, (dyadicRadius i / R) ^ 2 * dyadicRadius i ^ s) ≤
        A' * R ^ s := by
  obtain ⟨A, hA, hmass⟩ := disjoint_mass (d := d) hs hC
  refine ⟨4 / 3 * A, by positivity, ?_⟩
  intro μ hμ x hx R hR I J hr hD hJ hsep
  calc
    _ ≤ ∑ i ∈ I, (dyadicRadius i / R) ^ 2 * (A * R ^ s) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hp : 0 < dyadicRadius i := by unfold dyadicRadius; positivity
      have h := hmass μ hμ x hx R _ hp (hr i hi) (hD i hi) (J i) (hJ i hi) (hsep i hi)
      rw [Finset.sum_const, nsmul_eq_mul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ ≤ 4 / 3 * (A * R ^ s) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (dyadic_ratio_sq_sum hr) (by positivity)
    _ = _ := (mul_assoc _ _ _).symm

end Parabolic
