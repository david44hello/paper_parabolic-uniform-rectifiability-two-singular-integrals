-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddSchur
public import Parabolic.Net
public import Parabolic.Retained
public import Parabolic.HOddSchur

@[expose] public section
open Set
open scoped Classical
noncomputable section
namespace Parabolic.Odd.Heis

variable {n : ℕ} {s C : ℝ} {a b h : ℤ}
  {J : ℤ → Finset (Point (n+n))} {e : ℤ → Point (n+n) → ℝ} {U : Point (n+n)}

private theorem charge_interval {f : ℤ → ℝ} (hah : a ≤ h)
    (hf : ∀ j ∈ Finset.Ico h b, |f j| ≤ C * charge s J e h j U) :
    |∑ j ∈ Finset.Ico h b, f j| ≤ C * budget s J e (Finset.Ico a b) h U := by
  have hfilter : (Finset.Ico a b).filter (fun j => h ≤ j) = Finset.Ico h b := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Ico]
    omega
  rw [budget, hfilter, Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hf)

theorem coarse_charge {f : ℤ → ℝ}
    (hf : ∀ j ∈ Finset.Ico a b, |f j| ≤ C * charge s J e a j U) :
    |∑ j ∈ Finset.Ico a b, f j| ≤ C * budget s J e (Finset.Ico a b) a U :=
  charge_interval le_rfl hf

theorem charge_sum (n : ℕ) (_hs : 0 < s) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧
      ∀ a b h : ℤ, h ∈ Finset.Ico a b →
      ∀ J : ℤ → Finset (Point (n+n)),
        (↑(J (h - 1)) : Set (Point (n+n))).Pairwise
          (fun V W => dyadicRadius (h - 1) ≤ gauge ((groupDiff n) V W)) →
      ∀ e : ℤ → Point (n+n) → ℝ,
        (∀ i ∈ Finset.Ico a b, ∀ W ∈ J i, 0 ≤ e i W) →
      ∀ (U : Point (n+n)) (f : ℤ → Point (n+n) → ℝ),
        (∀ j ∈ Finset.Ico h b, ∀ V ∈ J (h - 1),
          |f j V| ≤ C * charge s J e h j U ∧
          (6 * dyadicRadius h < gauge ((groupDiff n) U V) → f j V = 0)) →
        (∑ V ∈ J (h - 1), |∑ j ∈ Finset.Ico h b, f j V|) ≤
          D * budget s J e (Finset.Ico a b) h U := by
  obtain ⟨N, hN⟩ := (group_homogeneous n).separated_overlap gauge_groupDiff_comm
    (by norm_num : (0 : ℝ) < 6)
  refine ⟨((N : ℝ) + 1) * C, by positivity, ?_⟩
  intro a b h hh J hsep e he U f hf
  let S := (J (h - 1)).filter fun V =>
    gauge ((groupDiff n) U V) ≤ 6 * dyadicRadius (h - 1)
  have hcard : S.card ≤ N :=
    hN _ (Retained.radius_pos (h - 1)) _ hsep U
  have hcast : (S.card : ℝ) ≤ (N : ℝ) := by exact_mod_cast hcard
  have hr : 6 * dyadicRadius h ≤ 6 * dyadicRadius (h - 1) :=
    mul_le_mul_of_nonneg_left (Retained.radius_anti (show h - 1 ≤ h by omega))
      (by norm_num)
  have hsum : (∑ V ∈ S, |∑ j ∈ Finset.Ico h b, f j V|) =
      ∑ V ∈ J (h - 1), |∑ j ∈ Finset.Ico h b, f j V| := by
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro V hV hn
    have hfar : 6 * dyadicRadius (h - 1) < gauge ((groupDiff n) U V) :=
      lt_of_not_ge fun hle => hn (Finset.mem_filter.mpr ⟨hV, hle⟩)
    have hz : (∑ j ∈ Finset.Ico h b, f j V) = 0 :=
      Finset.sum_eq_zero fun j hj => (hf j hj V hV).2 (hr.trans_lt hfar)
    rw [hz, abs_zero]
  rw [← hsum]
  calc
    _ ≤ ∑ _V ∈ S, C * budget s J e (Finset.Ico a b) h U := by
      refine Finset.sum_le_sum fun V hV => ?_
      exact charge_interval (f := fun j => f j V) (Finset.mem_Ico.mp hh).1
        (fun j hj => (hf j hj V (Finset.mem_filter.mp hV).1).1)
    _ = (S.card : ℝ) * (C * budget s J e (Finset.Ico a b) h U) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((N : ℝ) + 1) * (C * budget s J e (Finset.Ico a b) h U) :=
      mul_le_mul_of_nonneg_right (hcast.trans (le_add_of_nonneg_right zero_le_one))
        (mul_nonneg hC.le (budget_nonneg hh he s U))
    _ = _ := (mul_assoc _ _ _).symm

end Parabolic.Odd.Heis
