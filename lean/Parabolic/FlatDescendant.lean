-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.BetaControl
public import Parabolic.ScalarTest

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d : ℕ} {x y : Point d} {u R : ℝ}

/-- Test the doubled subball with a pure time displacement of gauge 2R.
This argument also works when the spatial dimension is zero. -/
private theorem flat_radius_le (hu : 0 < u) (hR : 0 < R)
    (hin : ball par y (2*u) ⊆ ball par x R) : u ≤ R := by
  by_contra! hlt
  let w : Point d := (0,R^2)
  have hw : gauge w = 2*R := by
    apply (pow_left_inj₀ (gauge_nonneg _) (by positivity) (by decide : 4 ≠ 0)).mp
    rw [gauge_fourth]
    simp only [w, norm_zero, zero_pow (by decide : 4 ≠ 0), zero_add]
    ring
  have hy : y ∈ ball par y (2*u) := by simp [ball, par, gauge_zero, hu]
  have hxy : gauge (par x y) < R := hin hy
  have hdist : gauge (par y (y-w)) = 2*R := by rw [par, sub_sub_cancel, hw]
  have hq : y-w ∈ ball par y (2*u) := hdist.trans_lt (by linarith)
  have hxq : gauge (par x (y-w)) < R := hin hq
  have htri := par_triangle y x (y-w)
  rw [gauge_par_comm y x, hdist] at htri
  linarith

/-- Flatness produces a descendant whose enlarged ball stays in the parent.
The same plane controls the beta numbers at every nearby center and at all
scales between r/Q and r. -/
theorem flat_descendant (d k : ℕ) {s C H b J Q : ℝ} {c : ℝ → ℝ}
    (hs : 0 < s) (hC : 0 < C) (hH : 0 < H) (hb : 0 < b) (hb₁ : b ≤ 1)
    (hJ : 0 < J) (hQ : 2 ≤ Q) (hc : ∀ ε : ℝ, 0 < ε → 0 < c ε)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ μ : Measure (Point d), ADR par s C μ → Flat μ k c →
      ∀ x ∈ μ.support, ∀ R : ℝ, 0 < R → Below par μ R →
        ∃ y ∈ μ.support ∩ ball par x (b*R), ∃ r : ℝ, τ*R ≤ r ∧ 0 < r ∧ r ≤ R ∧
          ball par y ((H+J)*r) ⊆ ball par x (b*R) ∧
          ∀ z : Point d, gauge (par z y) ≤ J*r → ∀ t : ℝ, 0 < t → t ≤ r → r ≤ Q*t →
            betaSq par μ s k z (H*t) ≤ ENNReal.ofReal (δ^2) := by
  obtain ⟨A,hA,hbeta⟩ := betaSq_flat_uniform d hs hC
  let α := δ / Real.sqrt A
  have hα : 0 < α := by unfold α; positivity
  have hcost : A * α^2 = δ^2 := by
    unfold α
    rw [div_pow, Real.sq_sqrt hA.le, mul_div_cancel₀ _ hA.ne']
  let D := max 1 (H+J)
  have hD₁ : 1 ≤ D := le_max_left _ _
  have hD : 0 < D := (add_pos hH hJ).trans_le (le_max_right _ _)
  have hQ₀ : 0 < Q := zero_lt_two.trans_le hQ
  let ε := α * H / (D * Q)
  have hε : 0 < ε := by unfold ε; positivity
  have hcε := hc ε hε
  refine ⟨c ε * b / D,by positivity,?_⟩
  intro μ hμ hflat x hx R hR hd
  have hbR := mul_pos hb hR
  have hsmall := mul_le_of_le_one_left hR.le hb₁
  obtain ⟨y,hy,u,hlo,hin,a,V,hV,e,he,hplane⟩ :=
    hflat.2 ε hε x hx (b*R) hbR (hd.mono hsmall)
  have hu : 0 < u := (mul_pos hcε hbR).trans_le hlo
  have hyx : y ∈ ball par x (b*R) := hin (by simp [ball, par, gauge_zero, hu])
  let r := u / D
  have hr : 0 < r := div_pos hu hD
  have hdr : D * r = u := mul_div_cancel₀ _ hD.ne'
  have hrR : r ≤ R := calc
    r ≤ D * r := le_mul_of_one_le_left hr.le hD₁
    _ = u := hdr
    _ ≤ b * R := flat_radius_le hu hbR hin
    _ ≤ R := hsmall
  have hlarge : (H+J)*r ≤ u :=
    (mul_le_mul_of_nonneg_right (le_max_right 1 (H+J)) hr.le).trans_eq hdr
  refine ⟨y,⟨hy,hyx⟩,r,?_,hr,hrR,?_,?_⟩
  · rw [div_mul_eq_mul_div, mul_assoc]
    exact div_le_div_of_nonneg_right hlo hD.le
  · intro q hq
    apply hin
    have hqu := (show gauge (par y q) < (H+J)*r from hq).trans_le hlarge
    exact hqu.trans (by linarith : u < 2*u)
  · intro z hz t ht htr hrt
    rw [← hcost]
    apply hbeta μ hμ z (H*t) (mul_pos hH ht) k a V hV α hα
    rintro q ⟨hq,hzq⟩
    have hyq : q ∈ ball par y u := by
      have hzy : gauge (par y z) ≤ J*r := by rwa [gauge_par_comm]
      refine (par_triangle y z q).trans_lt ?_
      refine (add_lt_add_of_le_of_lt hzy (show gauge (par z q) < H*t from hzq)).trans_le ?_
      exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left htr hH.le)).trans
        (by rwa [add_mul, add_comm] at hlarge)
    refine (hplane q ⟨hq,hyq⟩).trans (he.le.trans ?_)
    calc
      ε * u = ε * (D * r) := by rw [hdr]
      _ ≤ ε * (D * (Q * t)) := by gcongr
      _ = α * (H * t) := by
        rw [← mul_assoc D, ← mul_assoc ε, show ε * (D * Q) = α * H from
          div_mul_cancel₀ _ (mul_pos hD hQ₀).ne', mul_assoc]

end Parabolic
