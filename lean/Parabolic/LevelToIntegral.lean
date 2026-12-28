-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Lattice

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d k : ℕ} {μ : Measure (Point d)} {S : Set (Point d)}
  {Q R c J h s C : ℝ} {p : Point d}

/-- The least index at which the radius is at most r locates r in a
half-open interval, including when r itself is a level radius. -/
private theorem level_interval_cover (hQ : 2 ≤ Q) :
    Ioo (0 : ℝ) R ⊆ ⋃ i : ℕ, Ico (R / Q^(i+1)) (R / Q^i) := by
  intro r hr
  have hQ₀ := zero_lt_two.trans_le hQ
  have hex : ∃ n : ℕ, R / Q^n ≤ r := by
    obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (R/r) (one_lt_two.trans_le hQ)
    refine ⟨n,?_⟩
    rw [div_le_iff₀ (pow_pos hQ₀ n), mul_comm]
    exact (div_le_iff₀ hr.1).mp hn.le
  have hmin := Nat.find_spec hex
  cases hi : Nat.find hex with
  | zero =>
    rw [hi, pow_zero, div_one] at hmin
    exact (hr.2.not_ge hmin).elim
  | succ i =>
    rw [hi] at hmin
    exact mem_iUnion.mpr ⟨i,hmin,lt_of_not_ge (Nat.find_min hex (by omega : i < Nat.find hex))⟩

private theorem level_radius_step (hQ : 0 < Q) (R : ℝ) (i : ℕ) :
    R / Q^i = Q * (R / Q^(i+1)) := by
  rw [pow_succ, div_mul_eq_div_div, mul_div_cancel₀ _ hQ.ne']

/-- A constant majorant on one level interval controls the integral with
density 1/r, without requiring measurability of the function being bounded. -/
private theorem level_interval_bound {l u : ℝ} (hl : 0 < l) (hu : u = Q*l)
    {F : ℝ → ℝ≥0∞} {A : ℝ≥0∞} (hb : ∀ r ∈ Ico l u, F r ≤ A) :
    (∫⁻ r in Ico l u, F r / ENNReal.ofReal r) ≤ A * ENNReal.ofReal Q := by
  calc
    _ ≤ ∫⁻ _r in Ico l u, A / ENNReal.ofReal l := by
      refine setLIntegral_mono' measurableSet_Ico fun r hr => ?_
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul' (hb r hr) (ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal hr.1))
    _ ≤ A / ENNReal.ofReal l * ENNReal.ofReal u := by
      rw [setLIntegral_const, Real.volume_Ico]
      exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (sub_le_self _ hl.le)) zero_le
    _ = A * ENNReal.ofReal Q := by
      rw [div_eq_mul_inv, mul_assoc, ← ENNReal.ofReal_inv_of_pos hl,
        ← ENNReal.ofReal_mul (inv_pos.mpr hl).le, hu, mul_comm Q l, inv_mul_cancel_left₀ hl.ne']

/-- Each intermediate radius uses the enlarged ball at its level center. -/
theorem Lattice.betaSq_le_level (G : Lattice μ S Q R c J) (hQ : 2 ≤ Q)
    (hR : 0 < R) (hJ : 1 ≤ J) (hh : J + 1 ≤ h) (hs : 0 < s) (hk : k ≤ d)
    (hμ : ADR par s C μ) (hp : p ∈ S) (i : ℕ) (r : ℝ)
    (hr : r ∈ Ico (R / Q^(i+1)) (R / Q^i)) :
    betaSq par μ s k p r ≤ ENNReal.ofReal ((h*Q)^(s+2)) *
      ENNReal.ofReal ((G.beta k s h i p)^2) := by
  have hQ₀ := zero_lt_two.trans_le hQ
  have hh₀ : 0 < h := by linarith
  have ht : 0 < R / Q^i := by positivity
  have hr₀ : 0 < r := lt_of_lt_of_le (by positivity : 0 < R / Q^(i+1)) hr.1
  have hsub : ball par p r ⊆ ball par (G.center i p) (h * (R / Q^i)) := by
    intro q hq
    have hc : gauge (par (G.center i p) p) < J * (R / Q^i) :=
      G.outer i p hp (G.mem i p hp)
    have hpq := (show gauge (par p q) < r from hq).trans hr.2
    refine (par_triangle (G.center i p) p q).trans_lt ((add_lt_add hc hpq).trans_le ?_)
    simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right hh ht.le
  have hratio : h * (R / Q^i) / r ≤ h * Q := by
    rw [div_le_iff₀ hr₀, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((level_radius_step hQ₀ R i).trans_le
      (mul_le_mul_of_nonneg_left hr.1 hQ₀.le)) hh₀.le
  obtain ⟨A,_,hA⟩ := betaSq_uniform hk hs hμ.positive
  have hfin := (hA μ hμ _ (G.center_support i hp) _ (mul_pos hh₀ ht)).trans_lt
    ENNReal.ofReal_lt_top
  rw [Lattice.beta, indicator_of_mem hp, Real.sq_sqrt ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hfin.ne]
  refine (betaSq_le_of_ball_subset μ s k hr₀ (mul_pos hh₀ ht) hsub).trans ?_
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow (by positivity) hratio (by positivity))) zero_le

/-- Pointwise passage from the lattice sum to the integral over all radii. -/
theorem level_to_integral (hQ : 2 ≤ Q) (hR : 0 < R) (hJ : 1 ≤ J) (hh : J + 1 ≤ h)
    (hs : 0 < s) (hk : k ≤ d) (hμ : ADR par s C μ) (G : Lattice μ S Q R c J)
    (hp : p ∈ S) :
    (∫⁻ r in Ioo (0:ℝ) R, betaSq par μ s k p r / ENNReal.ofReal r) ≤
      ENNReal.ofReal ((h*Q)^(s+2)*Q) * ∑' i : ℕ, ENNReal.ofReal ((G.beta k s h i p)^2) := by
  let U := fun i : ℕ => Ico (R / Q^(i+1)) (R / Q^i)
  have hQ₀ := zero_lt_two.trans_le hQ
  have hh₀ : 0 < h := by linarith
  refine (lintegral_mono_set (level_interval_cover hQ)).trans ?_
  rw [← ENNReal.tsum_mul_left]
  refine (lintegral_iUnion_le U _).trans (tsum_le_tsum fun i => ?_)
  refine (level_interval_bound (by positivity : 0 < R / Q^(i+1))
    (level_radius_step hQ₀ R i) (G.betaSq_le_level hQ hR hJ hh hs hk hμ hp i)).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (h*Q)^(s+2))]
  exact mul_right_comm _ _ _

end Parabolic
