-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.FlatDescendant

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

/-- The first scale at most r is within a factor Q of r. The depth bound
depends only on the uniform lower bound for the relative radius. -/
private theorem descendant_level {Q τ R r : ℝ} {m : ℕ}
    (hQ : 2 ≤ Q) (hτ : 0 < τ) (hm : 1/τ ≤ Q^m)
    (hR : 0 < R) (hr : 0 < r) (hlo : τ*R ≤ r) (hhi : r ≤ R) :
    ∃ i ≤ m, R / Q^i ≤ r ∧ r ≤ Q * (R / Q^i) := by
  have hQ₀ : 0 < Q := zero_lt_two.trans_le hQ
  have hratio : R / r ≤ Q^m := by
    refine le_trans ?_ hm
    rw [div_le_div_iff₀ hr hτ, one_mul, mul_comm R]
    exact hlo
  have hend : R / Q^m ≤ r := by
    rw [div_le_iff₀ (pow_pos hQ₀ m), mul_comm]
    exact (div_le_iff₀ hr).mp hratio
  have hex : ∃ i : ℕ, R / Q^i ≤ r := ⟨m,hend⟩
  refine ⟨Nat.find hex,Nat.find_min' hex hend,Nat.find_spec hex,?_⟩
  cases hi : Nat.find hex with
  | zero =>
    rw [pow_zero, div_one]
    exact hhi.trans (le_mul_of_one_le_left hR.le (one_le_two.trans hQ))
  | succ i =>
    have hprev : r < R / Q^i := lt_of_not_ge (Nat.find_min hex (by omega : i < Nat.find hex))
    refine hprev.le.trans_eq ?_
    rw [pow_succ]
    field_simp

/-- The same mass bound applies to every support center at any of the
first m levels, even when the initial radius is close to the diameter. -/
theorem descendant_mass_lower {d i m : ℕ} {s C b Q R : ℝ} {μ : Measure (Point d)}
    (hs : 0 < s) (hb : 0 < b) (hb₁ : b ≤ 1) (hQ : 2 ≤ Q)
    (hμ : ADR par s C μ) (hR : 0 < R) (hd : Below par μ R) (hi : i ≤ m)
    (z : Point d) (hz : z ∈ μ.support) :
    ENNReal.ofReal ((b / Q^m)^s / C * R^s) ≤ μ (ball par z (b * (R / Q^i))) := by
  have hQ₁ : 1 ≤ Q := one_le_two.trans hQ
  have hQ₀ := zero_lt_one.trans_le hQ₁
  have ht : 0 < R / Q^i := by positivity
  have hupper : b * (R / Q^i) ≤ R :=
    (mul_le_of_le_one_left ht.le hb₁).trans (div_le_self hR.le (one_le_pow₀ hQ₁))
  have hlower : b / Q^m * R ≤ b * (R / Q^i) := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hR.le (pow_pos hQ₀ i)
      (pow_le_pow_right₀ hQ₁ hi)) hb.le
  refine le_trans (ENNReal.ofReal_le_ofReal ?_)
    (hμ.bounds z hz _ (mul_pos hb ht) (hd.mono hupper)).1
  rw [div_mul_eq_mul_div, ← Real.mul_rpow (by positivity) hR.le]
  exact div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) hlower hs.le) hμ.positive.le

/-- A flat descendant at one of uniformly many geometric levels. Its
enlargement stays inside the parent, and all nearby centers have small beta
at the selected scale. The mass estimate is uniform over support centers. -/
theorem flat_descendant_scale (d k : ℕ) {s C H b J Q : ℝ} {c : ℝ → ℝ}
    (hs : 0 < s) (hC : 0 < C) (hH : 0 < H) (hb : 0 < b) (hb₁ : b ≤ 1)
    (hJ : 0 < J) (hQ : 2 ≤ Q) (hc : ∀ ε : ℝ, 0 < ε → 0 < c ε)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ m : ℕ, ∀ μ : Measure (Point d), ADR par s C μ → Flat μ k c →
      ∀ x ∈ μ.support, ∀ R : ℝ, 0 < R → Below par μ R →
        ∃ y ∈ μ.support ∩ ball par x (b*R), ∃ i ≤ m,
          let t := R / Q^i
          ball par y ((H+J)*t) ⊆ ball par x (b*R) ∧
          (∀ z : Point d, gauge (par z y) ≤ J*t →
            betaSq par μ s k z (H*t) ≤ ENNReal.ofReal (δ^2)) ∧
          ∀ z ∈ μ.support, ENNReal.ofReal ((b / Q^m)^s / C * R^s) ≤ μ (ball par z (b*t)) := by
  obtain ⟨τ,hτ,hflat⟩ := flat_descendant d k hs hC hH hb hb₁ hJ hQ hc δ hδ
  have hQ₁ : 1 < Q := one_lt_two.trans_le hQ
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (1 / τ) hQ₁
  refine ⟨m,?_⟩
  intro μ hμ hf x hx R hR hd
  obtain ⟨y,hy,r,hlo,hr,hhi,hin,hbeta⟩ := hflat μ hμ hf x hx R hR hd
  obtain ⟨i,hi,htr,hrt⟩ := descendant_level hQ hτ hm.le hR hr hlo hhi
  refine ⟨y,hy,i,hi,?_,?_,descendant_mass_lower hs hb hb₁ hQ hμ hR hd hi⟩
  · intro q hq
    apply hin
    exact (show gauge (par y q) < (H+J)*(R / Q^i) from hq).trans_le
      (mul_le_mul_of_nonneg_left htr (add_pos hH hJ).le)
  · intro z hz
    have hQ₀ := zero_lt_one.trans hQ₁
    exact hbeta z (hz.trans (mul_le_mul_of_nonneg_left htr hJ.le)) _
      (div_pos hR (pow_pos hQ₀ i)) htr hrt

end Parabolic
