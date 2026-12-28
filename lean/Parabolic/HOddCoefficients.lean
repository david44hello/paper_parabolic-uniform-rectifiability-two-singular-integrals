-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddGrid
public import Parabolic.OddChargeSum
public import Parabolic.OddProjections
public import Parabolic.OddPacket
public import Parabolic.HOddGrid
public import Parabolic.HOddChargeSum

@[expose] public section
open MeasureTheory Set
open scoped Classical
noncomputable section
namespace Parabolic.Odd.Heis

variable {n k N : ℕ} {s A B C Q T R : ℝ} {μ : Measure (Point (n+n))} {p : Point (n+n)}
  {a b h : ℤ} {χ : Point (n+n) → ℝ}

/-- Multiply a test supported at the center by the large cutoff. For centers
outside the testing region the resulting function vanishes identically. -/
private theorem cutoff_pair {X Y : ℝ} {U : Point (n+n)} {j : ℤ}
    (G : LocalGrid μ k s A B N p R (Finset.Ico a b))
    (hh : h ∈ Finset.Ico a b) (hj : j ∈ Finset.Ico h b)
    (hQ : 0 < Q) (hT : 0 < T) (hχ : Test (R / 16) Q χ)
    (hz : ∀ x, R / 8 ≤ gauge ((groupDiff n) p x) → χ x = 0)
    {ψ F : Point (n+n) → ℝ} (hψ : Test (dyadicRadius h) X ψ) (hX : 0 ≤ X)
    (hY : 4 * X * Q ≤ Y)
    (hsub : Function.support ψ ⊆ closedBall (groupDiff n) U (2 * dyadicRadius h))
    (hpair : gauge ((groupDiff n) p U) ≤ R / 2 → ∀ g : Point (n+n) → ℝ, Test (dyadicRadius h) Y g →
      Function.support g ⊆ closedBall (groupDiff n) U (2 * dyadicRadius h) →
      |∫ x, g x * F x ∂μ| ≤ T * charge s G.J G.e h j U) :
    |∫ x, ψ x * (χ x * F x) ∂μ| ≤ T * charge s G.J G.e h j U := by
  have hr := dyadic_pos h
  have hsmall := G.small h hh
  by_cases hnear : gauge ((groupDiff n) p U) ≤ R / 2
  · have hc := hχ.mono hr (by linarith) hQ.le le_rfl
    have ht := (hψ.mul hc hr hX hQ.le).mono hr le_rfl (by positivity) hY
    have hs : Function.support (fun x => ψ x * χ x) ⊆ closedBall (groupDiff n) U (2 * dyadicRadius h) :=
      fun _ hx => hsub (left_ne_zero_of_mul hx)
    simpa only [mul_assoc] using hpair hnear _ ht hs
  · have hzero : (fun x => ψ x * (χ x * F x)) = fun _ => 0 := by
      funext x
      by_cases hx : ψ x = 0
      · simp [hx]
      have hdist : gauge ((groupDiff n) U x) ≤ 2 * dyadicRadius h := hsub hx
      have ht := (group_triangle n) p x U
      rw [gauge_groupDiff_comm x U] at ht
      rw [hz x (by linarith only [ht, hnear, hdist, hsmall, hr]), zero_mul, mul_zero]
    rw [hzero, integral_zero, abs_zero]
    refine mul_nonneg hT.le (charge_nonneg ?_ G.nonneg s U)
    intro i hi
    simp only [Finset.mem_Icc, Finset.mem_Ico] at hh hj hi ⊢
    omega

/-- The two supports can meet only within six radii at the finer level. -/
private theorem adjacent_zero {I : Finset ℤ} (G : LocalGrid μ k s A B N p R I)
    (hh : h ∈ I) (hp : h - 1 ∈ I) {U V : Point (n+n)} (hU : U ∈ G.J h)
    (hV : V ∈ G.J (h - 1)) (hfar : 6 * dyadicRadius h < gauge ((groupDiff n) U V))
    (f : Point (n+n) → ℝ) :
    (∫ x, G.θ h U x * G.θ (h - 1) V x * f x ∂μ) = 0 := by
  have he : dyadicRadius (h - 1) = 2 * dyadicRadius h := by
    rw [dyadicRadius, dyadicRadius, show -(h - 1) = -h + 1 by omega,
      zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm]
  have hz (x : Point (n+n)) : G.θ h U x * G.θ (h - 1) V x = 0 := by
    by_contra hn
    have hu : gauge ((groupDiff n) U x) ≤ 2 * dyadicRadius h :=
      G.slice hh hU (left_ne_zero_of_mul hn)
    have hv : gauge ((groupDiff n) V x) ≤ 2 * dyadicRadius (h - 1) :=
      G.slice hp hV (right_ne_zero_of_mul hn)
    rw [he, gauge_groupDiff_comm V x] at hv
    linarith only [(group_triangle n) U x V, hu, hv, hfar]
  simp only [hz, zero_mul, integral_zero]

/-- One localized pairing bound controls the coarsest coefficients and
the sums over adjacent centers at every finer level. -/
theorem coefficient_bounds (n k N : ℕ) (hs : 0 < s) (_hA : 0 < A) (hB : 0 < B)
    (hC : 0 < C) (hQ : 0 < Q) (hT : 0 < T) :
    ∃ D : ℝ, 0 < D ∧ ∀ μ : Measure (Point (n+n)), ADR (groupDiff n) s C μ →
      ∀ p ∈ μ.support, ∀ R : ℝ, 0 < R → ∀ a b : ℤ, a < b →
      ∀ (G : LocalGrid μ k s A B N p R (Finset.Ico a b)) (χ : Point (n+n) → ℝ),
        Test (R / 16) Q χ → (∀ x, R / 8 ≤ gauge ((groupDiff n) p x) → χ x = 0) →
      ∀ H : ℤ → Point (n+n) → ℝ,
        (∀ h ∈ Finset.Ico a b, ∀ U ∈ G.J h, gauge ((groupDiff n) p U) ≤ R / 2 →
          ∀ j ∈ Finset.Ico h b, ∀ g : Point (n+n) → ℝ,
            Test (dyadicRadius h) (4 * B * Q + 4 * (4 * B * B) * Q) g →
            Function.support g ⊆ closedBall (groupDiff n) U (2 * dyadicRadius h) →
            |∫ x, g x * conv μ (dilated s (dyadicRadius j) (H j)) x ∂μ| ≤
              T * charge s G.J G.e h j U) →
        let f := fun j x => χ x * conv μ (dilated s (dyadicRadius j) (H j)) x
        (∑ U ∈ G.J a, |coarse μ G.θ f a b U|) ≤ D * R ^ s ∧
        ∀ h ∈ Finset.Ico (a + 1) b, ∀ U ∈ G.J h,
          (∑ V ∈ G.J (h - 1), |coeff μ G.θ f b h U V|) ≤
            D * budget s G.J G.e (Finset.Ico a b) h U ∧
          ∀ V ∈ G.J (h - 1), 6 * dyadicRadius h < gauge ((groupDiff n) U V) →
            coeff μ G.θ f b h U V = 0 := by
  obtain ⟨K, hK, hcoarse⟩ := budget_coarse n hs hC (A * ((N : ℝ) + 1))
  obtain ⟨L, hL, hadj⟩ := charge_sum n hs hT
  refine ⟨max (T * K) L, hL.trans_le (le_max_right _ _), ?_⟩
  intro μ hμ p hp R hR a b hab G χ hχ hz H hpair f
  let F := fun j => conv μ (dilated s (dyadicRadius j) (H j))
  let Y := 4 * B * Q + 4 * (4 * B * B) * Q
  have ha : a ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨le_rfl, hab⟩
  constructor
  · have hsum := hcoarse μ hμ a b hab G.J G.e (fun _ hi => G.below_one hi)
      (fun i hi U hU => (G.centers i hi U hU).1) G.sep p hp R
      (by linarith only [G.small a ha, hR]) (fun U hU => (G.centers a ha U hU).2) G.energy
    calc
      _ ≤ ∑ U ∈ G.J a, T * budget s G.J G.e (Finset.Ico a b) a U := by
        refine Finset.sum_le_sum fun U hU => ?_
        unfold coarse
        refine coarse_charge (f := fun j => ∫ x, G.θ a U x * f j x ∂μ) ?_
        intro j hj
        exact cutoff_pair (F := F j) (Y := Y) G ha hj hQ hT hχ hz (G.test a ha U hU)
          hB.le (le_add_of_nonneg_right (by positivity)) (G.slice ha hU)
          (fun hu => hpair a ha U hU hu j hj)
      _ ≤ T * K * R ^ s := by
        rw [← Finset.mul_sum, mul_assoc]
        exact mul_le_mul_of_nonneg_left hsum hT.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · intro h hmem U hU
    have hh : h ∈ Finset.Ico a b := by
      simp only [Finset.mem_Ico] at hmem ⊢
      omega
    have hprev : h - 1 ∈ Finset.Ico a b := by
      simp only [Finset.mem_Ico] at hmem ⊢
      omega
    let c := fun (j : ℤ) (V : Point (n+n)) =>
      ∫ x, G.θ h U x * G.θ (h - 1) V x * f j x ∂μ
    have hterm (j : ℤ) (hj : j ∈ Finset.Ico h b) (V : Point (n+n)) (hV : V ∈ G.J (h - 1)) :
        |c j V| ≤ T * charge s G.J G.e h j U ∧
          (6 * dyadicRadius h < gauge ((groupDiff n) U V) → c j V = 0) := by
      have hv := (G.test (h - 1) hprev V hV).mono (dyadic_pos h)
        (Retained.radius_anti (show h - 1 ≤ h by omega)) hB.le le_rfl
      have hψ := (G.test h hh U hU).mul hv (dyadic_pos h) hB.le hB.le
      exact ⟨cutoff_pair (F := F j) (Y := Y) G hh hj hQ hT hχ hz hψ (by positivity)
        (le_add_of_nonneg_left (by positivity))
        (fun _ hx => G.slice hh hU (left_ne_zero_of_mul hx))
        (fun hu => hpair h hh U hU hu j hj),
        fun hfar => adjacent_zero G hh hprev hU hV hfar (f j)⟩
    have hsum := hadj a b h hh G.J (G.sep _ hprev) G.e G.nonneg U c hterm
    refine ⟨hsum.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (budget_nonneg hh G.nonneg s U)), ?_⟩
    intro V hV hfar
    exact Finset.sum_eq_zero fun j hj => (hterm j hj V hV).2 hfar

end Parabolic.Odd.Heis
