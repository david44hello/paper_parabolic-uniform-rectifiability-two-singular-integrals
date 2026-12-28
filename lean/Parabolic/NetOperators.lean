-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.NetBudget

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {s C b A c M Q : ℝ}

/-- Extend the net lengths to all integer levels while retaining the
factor of two required by the lattice Bessel inequality. -/
private theorem net_length_separation (hQ : 2 ≤ Q) {r : ℝ} (hr : 0 < r)
    (i j : ℤ) (hij : i < j) : 2 * (r / Q ^ j) ≤ r / Q ^ i := by
  have hQ1 := one_le_two.trans hQ
  have hQ0 := zero_lt_one.trans_le hQ1
  have hp : 2 * Q ^ i ≤ Q ^ j := by
    calc
      _ ≤ Q * Q ^ i := mul_le_mul_of_nonneg_right hQ (by positivity)
      _ = Q ^ (1 + i) := (zpow_one_add₀ hQ0.ne' i).symm
      _ ≤ _ := zpow_le_zpow_right₀ hQ1 (by omega)
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity),
    mul_comm (2 : ℝ) r, mul_assoc]
  exact mul_le_mul_of_nonneg_left hp hr.le

/-- The aperture budget is fixed before the measure, and the canonical
operators are chosen once for all apertures and all finite nets. -/
theorem net_operators (hs : 0 < s) (hC : 0 < C) (hb : 0 < b)
    (hA : 0 < A) (hc : 0 < c) (hc' : c ≤ 1) (hM : 0 < M) (hQ : 2 ≤ Q) (d : ℕ) :
    ∃ W : ℝ → ℝ, (∀ L, 1 ≤ L → 0 < W L) ∧
      ∀ μ : Measure (Point d), ADR par s C μ → Spread μ b → Annular par μ (evenHeat s) M →
      ∀ hμ : ∀ x t, 0 < t → μ (ball par x t) ≤ ENNReal.ofReal (A * t ^ s),
      ∃ T : Fin d → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ,
        (∀ l, ‖T l‖ ≤ M ∧ Canonical μ (fun w => evenHeat s w l) (T l)) ∧
        ∀ L : ℝ, 1 ≤ L → NetBudget μ s Q c (W L) (thetaMass hμ T L) := by
  obtain ⟨W, hW, hchoose⟩ := canonical_heat_bessel hs hC hb hA hc hc' hM d
  refine ⟨W, hW, ?_⟩
  intro μ hadr hsp hann hμ
  obtain ⟨T, hT, hpack⟩ := hchoose μ hadr hsp hann hμ
  refine ⟨T, hT, ?_⟩
  intro L hL z hz R hR r hr hrR hd n net hsub hsep
  let I := (Finset.range n).image (fun i : ℕ => (i : ℤ))
  let J := fun i : ℤ => net i.toNat
  let len := fun i : ℤ => r / Q ^ i
  have hQ1 := one_le_two.trans hQ
  have hQ0 := zero_lt_one.trans_le hQ1
  have hpos (i) : 0 < len i := by unfold len; positivity
  have hlen (i : ℕ) : len i = r / Q ^ i := by simp [len]
  have hJ (i : ℕ) : J i = net i := by simp [J]
  have hsmall : ∀ i ∈ I, len i ≤ r := by
    intro i hi
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hi
    rw [hlen]
    exact div_le_self hr.le (one_le_pow₀ hQ1)
  have hsub' : ∀ i ∈ I, (↑(J i) : Set (Point d)) ⊆ μ.support ∩ closedBall par z R := by
    intro i hi
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hi
    rw [hJ]
    exact hsub m (Finset.mem_range.mp hm)
  have hsep' : ∀ i ∈ I, (↑(J i) : Set (Point d)).Pairwise
      (fun y w => c * len i ≤ gauge (par y w)) := by
    intro i hi
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hi
    rw [hJ, hlen]
    exact hsep m (Finset.mem_range.mp hm)
  have hsum := hpack L hL z hz R hR I J len hpos (net_length_separation hQ hr)
    (fun i hi => (hsmall i hi).trans hrR) (fun i hi => hd.mono (hsmall i hi)) hsub' hsep'
  have hinj : Function.Injective (fun i : ℕ => (i : ℤ)) := by
    intro i j hij
    change (i : ℤ) = (j : ℤ) at hij
    exact_mod_cast hij
  unfold I at hsum
  rw [Finset.sum_image hinj.injOn] at hsum
  simp only [hJ, hlen] at hsum
  refine le_trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => ?_) hsum
  exact thetaMass_le_ballOscillation hμ T L (by positivity) x

end Parabolic
