-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddGrid
public import Parabolic.OddRetained
public import Parabolic.OddPacket
public import Parabolic.OddEndpoint
public import Parabolic.OddCoarse
public import Parabolic.HOddGrid
public import Parabolic.HOddRetained
public import Parabolic.HOddCoarse
public import Parabolic.HOddEndpoint

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic.Odd.Heis

variable {n k : ℕ} {s C M : ℝ}

private theorem measurable_local_sum (μ : Measure (Point (n+n))) [IsLocallyFiniteMeasure μ]
    (s : ℝ) {I : Finset ℤ} {H : ℤ → Point (n+n) → ℝ} {P : ℝ}
    (hb : ∀ i ∈ I, SmoothBlock P (H i)) :
    Measurable (fun x => ∑ i ∈ I, conv μ (dilated s (dyadicRadius i) (H i)) x) :=
  Finset.measurable_fun_sum I (f := fun i => conv μ (dilated s (dyadicRadius i) (H i)))
    (fun i hi => measurable_conv μ (continuous_dilated s _ (hb i hi).smooth.continuous))

/-- The error from shifting the interval costs at most the endpoint bound
times the mass of the testing ball. -/
private theorem transfer_local_sum {μ : Measure (Point (n+n))} {p : Point (n+n)}
    {R E D P Q : ℝ} {I : Finset ℤ} {H G : ℤ → Point (n+n) → ℝ}
    (hs : 0 < s) (hμ : ADR (groupDiff n) s C μ) (hp : p ∈ μ.support)
    (hR : 0 < R) (hD : Below (groupDiff n) μ (R / 2)) (hE : 0 < E)
    (hH : ∀ i ∈ I, SmoothBlock P (H i)) (hG : ∀ i ∈ I, SmoothBlock Q (G i))
    (herr : ∀ x ∈ μ.support,
      |(∑ i ∈ I, conv μ (dilated s (dyadicRadius i) (H i)) x) -
       (∑ i ∈ I, conv μ (dilated s (dyadicRadius i) (G i)) x)| ≤ E)
    (hlocal : let g := fun x => ∑ i ∈ I, conv μ (dilated s (dyadicRadius i) (G i)) x
              IntegrableOn g (ball (groupDiff n) p (R / 16)) μ ∧
                (∫ x in ball (groupDiff n) p (R / 16), |g x| ∂μ) ≤ D * R ^ s) :
    (∫ x in ball (groupDiff n) p (R / 16),
      |∑ i ∈ I, conv μ (dilated s (dyadicRadius i) (H i)) x| ∂μ) ≤ (D + E * C) * R ^ s := by
  have : μ.Regular := hμ.regular
  obtain ⟨hfin, _, hmass⟩ := hμ.real_bounds hp (by positivity : 0 < R / 16)
    (hD.mono (by linarith))
  have hmass' : μ.real (ball (groupDiff n) p (R / 16)) ≤ C * R ^ s :=
    hmass.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by linarith) hs.le) hμ.positive.le)
  have h := l1_transfer (measurable_local_sum μ s hH) (measurable_local_sum μ s hG)
    hlocal.1 herr hmass' (lt_top_iff_ne_top.mpr hfin) hE.le
  refine h.2.trans ((add_le_add hlocal.2 le_rfl).trans_eq ?_)
  ring

/-- The two local estimates on the cancelled profiles imply uniform operator
bounds for the original intervals of annular profiles. -/
theorem interval_of_local (ha : Inputs.AH123On n univ) (hb : Inputs.AH123AntiOn n univ)
    (hc : Inputs.CaoFits n k)
    (hk : k < n+n) (hs : s = (k : ℝ) + 2) (hC : 0 < C) (hM : 0 < M)
    (hanti : ∀ (N : ℕ) (A B P : ℝ), 0 < A → 0 < B → 0 < P →
      ∃ D : ℝ, 0 < D ∧ ∀ μ : Measure (Point (n+n)), ADR (groupDiff n) s C μ →
        ∀ p ∈ μ.support, ∀ R : ℝ, 0 < R → ∀ a b : ℤ, a < b →
        LocalGrid μ k s A B N p R (Finset.Ico a b) →
        ∀ H : ℤ → Point (n+n) → ℝ,
          (∀ i ∈ Finset.Ico a b, Response k s P (H i) ∧ ∀ z, H i (-z) = -H i z) →
          let f := fun x => ∑ i ∈ Finset.Ico a b, conv μ (dilated s (dyadicRadius i) (H i)) x
          IntegrableOn f (ball (groupDiff n) p (R / 16)) μ ∧
            (∫ x in ball (groupDiff n) p (R / 16), |f x| ∂μ) ≤ D * R ^ s)
    (hsymm : ∀ (N : ℕ) (A B P : ℝ), 0 < A → 0 < B → 0 < P →
      ∃ D : ℝ, 0 < D ∧ ∀ μ : Measure (Point (n+n)), ADR (groupDiff n) s C μ →
        ∀ p ∈ μ.support, ∀ R : ℝ, 0 < R → ∀ a b : ℤ, a < b →
        LocalGrid μ k s A B N p R (Finset.Ico a b) →
        ∀ F H : ℤ → Point (n+n) → ℝ,
          (∀ i ∈ Finset.Ico a b, Response k s P (F i) ∧ SmoothBlock P (H i) ∧
            (∀ z, 4 ≤ gauge z → H i z = 0) ∧
            ∀ x t, HasDerivAt (fun v => F i (x, v)) (H i (x, t)) t) →
          let f := fun x => ∑ i ∈ Finset.Ico a b, conv μ (dilated s (dyadicRadius i) (H i)) x
          IntegrableOn f (ball (groupDiff n) p (R / 16)) μ ∧
            (∫ x in ball (groupDiff n) p (R / 16), |f x| ∂μ) ≤ D * R ^ s) :
    Heis.IntervalBounds n k s C M := by
  have hs₀ : 0 < s := by rw [hs]; positivity
  obtain ⟨L, A, B, hL, hA, hB, N, hgrid⟩ := local_grid hc hk hs hC hM
  refine intervalBounds_of_smallTest ha hb hs₀ hC hL ?_
  intro U hU
  obtain ⟨P, hP, hodd⟩ := anti_response (n+n) k hs hU
  obtain ⟨Q, hQ, heven⟩ := symm_response (n+n) k hs hU
  obtain ⟨D₁, hD₁, ho⟩ := hanti N A B P hA hB hP
  obtain ⟨D₂, hD₂, he⟩ := hsymm N A B Q hA hB hQ
  obtain ⟨E, hE, hshift⟩ := shift_endpoint n hs₀ hC hU
  refine ⟨max (D₁ + E * C) (D₂ + E * C), by positivity, ?_⟩
  intro μ hμ hsq p hp R hR hD a b hab hr H hH hpar
  obtain ⟨G⟩ := hgrid μ hμ hsq p hp R hR hD (Finset.Ico a b) hr
  have hb (i : ℤ) (hi : i ∈ Finset.Ico a b) : SmoothBlock U (H i) := (hH i hi).1
  have hsp (i : ℤ) (hi : i ∈ Finset.Ico a b) : spatialOdd (H i) := (hH i hi).2.1
  have hz (i : ℤ) (hi : i ∈ Finset.Ico a b) (z : Point (n+n)) (hz : 2 ≤ gauge z) :
      H i z = 0 := (hH i hi).2.2 z (Or.inr hz)
  obtain ⟨W, hw, herr⟩ := hshift μ hμ a b hab H hH hpar
  rcases hw with ⟨hneg, rfl⟩ | ⟨hpos, rfl⟩
  · let K := fun i => cancel s 2 (antiMix (Finset.Ico a b) H i)
    have hresp := hodd (Finset.Ico a b) H hb hsp hneg hz
    have hloc := ho μ hμ p hp R hR a b hab G K (fun i _ => hresp i)
    exact (transfer_local_sum (G := K) (Q := P) (D := D₁) hs₀ hμ hp hR hD hE hb
      (fun i _ => (hresp i).1.block) herr hloc).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · let K := fun i => cancel (s + 2) (1 / 2) (symmMix (Finset.Ico a b) H i)
    obtain ⟨F, hresp⟩ := heven (Finset.Ico a b) H hb hsp hpos hz
    have hloc := he μ hμ p hp R hR a b hab G F K (fun i _ => hresp i)
    exact (transfer_local_sum (G := K) (Q := Q) (D := D₂) hs₀ hμ hp hR hD hE hb
      (fun i _ => (hresp i).2.1) herr hloc).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end Parabolic.Odd.Heis
