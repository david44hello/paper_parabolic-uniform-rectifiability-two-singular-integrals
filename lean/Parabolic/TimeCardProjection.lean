-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.TimeCard
public import Parabolic.Net
public import Parabolic.ProjectionLimit

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d : ℕ}

/-- As long as the intervals around the selected times have insufficient
total length to cover the projection, another separated point can be added. -/
private theorem exists_time_separated_of_volume {E : Set (Point d)}
    {δ : ℝ} (hδ : 0 < δ) (n : ℕ)
    (hvol : ∀ k : ℕ, k < n →
      ENNReal.ofReal ((k : ℝ) * (2 * δ)) < volume (Prod.snd '' E)) :
    ∃ S : Finset (Point d), (↑S : Set (Point d)) ⊆ E ∧ S.card = n ∧
      (↑S : Set (Point d)).Pairwise (fun x y => δ ≤ |x.2 - y.2|) := by
  classical
  induction n with
  | zero =>
    exact ⟨∅, by simp, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨S, hS, hcard, hsep⟩ :=
      ih (fun k hk => hvol k (hk.trans (Nat.lt_succ_self n)))
    let U := fun x : Point d => Metric.ball x.2 δ
    have hmiss : ¬ (Prod.snd '' E ⊆ ⋃ x ∈ S, U x) := by
      intro hcov
      apply (hvol n (Nat.lt_succ_self n)).not_ge
      calc
        _ ≤ ∑ x ∈ S, volume (U x) :=
          (measure_mono hcov).trans (measure_biUnion_finset_le S U)
        _ = ENNReal.ofReal ((n : ℝ) * (2 * δ)) := by
          simp only [U, Real.volume_ball]
          rw [Finset.sum_const, nsmul_eq_mul, hcard,
            ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
    obtain ⟨_, ⟨x, hx, rfl⟩, hout⟩ := Set.not_subset.mp hmiss
    have hfar (y : Point d) (hy : y ∈ S) : δ ≤ |x.2 - y.2| := by
      apply le_of_not_gt
      intro h
      have hmem : x.2 ∈ Metric.ball y.2 δ := by
        rw [Metric.mem_ball, Real.dist_eq]
        exact h
      exact hout (mem_iUnion₂.mpr ⟨y, hy, hmem⟩)
    have hxS : x ∉ S := by
      intro h
      have hf := hfar x h
      rw [sub_self, abs_zero] at hf
      exact hδ.not_ge hf
    refine ⟨insert x S, ?_, ?_, ?_⟩
    · rw [Finset.coe_insert]
      exact insert_subset hx hS
    · rw [Finset.card_insert_of_notMem hxS, hcard]
    · rw [Finset.coe_insert]
      refine hsep.insert fun y hy _ => ⟨hfar y hy, ?_⟩
      rw [abs_sub_comm]
      exact hfar y hy

/-- A lower bound for the length of the time projection gives the
separated time count with exponent one and half the projection constant. -/
theorem timeCount_of_projection {μ : Measure (Point d)} {b : ℝ}
    (hb : 0 < b) (hproj : Projection μ b) : TimeCount μ 1 (b / 2) := by
  intro p hp r hr hd h hh _
  have hvol (k : ℕ) (hk : k < ⌈b / 2 * h⁻¹⌉₊) :
      ENNReal.ofReal ((k : ℝ) * (2 * (h * r ^ 2))) <
        volume (Prod.snd '' (μ.support ∩ closedBall par p r)) := by
    have hk' : (k : ℝ) < b / 2 * h⁻¹ :=
      lt_of_not_ge fun hle => hk.not_ge (Nat.ceil_le.mpr hle)
    refine lt_of_lt_of_le ?_ (hproj p hp r hr hd)
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity : 0 < b * r ^ 2)).mpr
    calc
      _ < b / 2 * h⁻¹ * (2 * (h * r ^ 2)) :=
        mul_lt_mul_of_pos_right hk' (by positivity)
      _ = b * r ^ 2 := by
        rw [mul_assoc (b / 2), mul_left_comm h⁻¹ (2 : ℝ),
          inv_mul_cancel_left₀ hh.ne']
        ring
  obtain ⟨S, hsub, hcard, hsep⟩ :=
    exists_time_separated_of_volume (E := μ.support ∩ closedBall par p r)
      (mul_pos hh (sq_pos_of_pos hr)) ⌈b / 2 * h⁻¹⌉₊ hvol
  refine ⟨S, hsub, ?_, hsep⟩
  rw [Real.rpow_neg_one, hcard]
  exact Nat.le_ceil _

end Parabolic
