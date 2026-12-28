-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.TimeTent

@[expose] public section
noncomputable section
namespace Parabolic.TimeTent

variable {w x y z m : ℝ}

/-- Comparison with the constant density m/w, including a zero mass. -/
private theorem entropy_comparison (hw : 0 < w) (hm : 0 < m) (hx : 0 ≤ x) :
    entropy (w / 2) x ≤ x * Real.log (m / w) + (2 * x ^ 2 - m * x) / m := by
  rcases hx.eq_or_lt with h | h
  · subst x
    simp [entropy]
  have he : Real.log (x / (w / 2)) = Real.log (2 * x / m) + Real.log (m / w) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    congr 1
    field_simp
  rw [entropy, he]
  calc
    _ ≤ x * ((2 * x / m - 1) + Real.log (m / w)) :=
      mul_le_mul_of_nonneg_left (add_le_add (Real.log_le_sub_one_of_pos (by positivity)) le_rfl) hx
    _ = _ := by field_simp; ring

private theorem variance_le_cost (hx : 0 ≤ x) (hy : 0 ≤ y) (hm : 0 < m)
    (hxy : x + y ≤ 2 * m) : (x - y) ^ 2 / m ≤ 2 * cost x y := by
  by_cases h : 0 < x + y
  · rw [cost, ← mul_div_assoc, div_le_div_iff₀ hm h]
    exact (mul_le_mul_of_nonneg_left hxy (sq_nonneg _)).trans_eq (by ring)
  · have he : x - y = 0 := by linarith
    simp [cost, he]

/-- Charge the entropy increase on one parent to its two neighboring edges.
The squared error at the weighted mean is no larger than the error at x. -/
theorem entropy_step (hw : 0 < w) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    entropy (w / 2) x + (entropy (w / 2) y + entropy (w / 2) z) / 2 ≤
      entropy w (x + (y + z) / 2) + 8 * (cost x y + cost x z) := by
  let m := x + (y + z) / 2
  by_cases hm : 0 < m
  · have hxy : x + y ≤ 2 * m := by unfold m; linarith
    have hxz : x + z ≤ 2 * m := by unfold m; linarith
    have hc : 0 ≤ cost x y + cost x z := by unfold cost; positivity
    calc
      _ ≤ (x * Real.log (m / w) + (2 * x ^ 2 - m * x) / m) +
          ((y * Real.log (m / w) + (2 * y ^ 2 - m * y) / m) +
           (z * Real.log (m / w) + (2 * z ^ 2 - m * z) / m)) / 2 :=
        add_le_add (entropy_comparison hw hm hx)
          (div_le_div_of_nonneg_right (add_le_add (entropy_comparison hw hm hy)
            (entropy_comparison hw hm hz)) zero_le_two)
      _ = entropy w m +
          ((x - y) ^ 2 + (x - z) ^ 2 - (x - (y + z) / 2) ^ 2) / m := by
        unfold entropy
        field_simp
        unfold m
        ring
      _ ≤ entropy w m + ((x - y) ^ 2 + (x - z) ^ 2) / m :=
        add_le_add le_rfl (div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _)) hm.le)
      _ ≤ entropy w m + 2 * (cost x y + cost x z) := by
        rw [add_div, mul_add]
        exact add_le_add le_rfl (add_le_add (variance_le_cost hx hy hm hxy)
          (variance_le_cost hx hz hm hxz))
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_right (by norm_num) hc)
  · unfold m at hm
    have hx₀ : x = 0 := by linarith
    have hy₀ : y = 0 := by linarith
    have hz₀ : z = 0 := by linarith
    simp [hx₀, hy₀, hz₀, entropy, cost]

private def parityEquiv : (ℤ ⊕ ℤ) ≃ ℤ :=
  Equiv.ofBijective (Sum.elim (fun j : ℤ => 2 * j) (fun j : ℤ => 2 * j + 1)) (by
    constructor
    · rintro (i | i) (j | j) h <;> simp at h ⊢ <;> omega
    · intro i
      obtain ⟨j, hj | hj⟩ := Int.even_or_odd' i
      · exact ⟨Sum.inl j, hj.symm⟩
      · exact ⟨Sum.inr j, hj.symm⟩)

/-- Odd sites receive two half weights. Edges indexed by their left
endpoints receive one full weight, from their unique even endpoint. -/
private theorem parity_sums {f : ℤ → ℝ} (hf : Summable f) :
    HasSum (fun j : ℤ => f (2*j) + (f (2*j-1) + f (2*j+1)) / 2) (∑' l, f l) ∧
    HasSum (fun j : ℤ => f (2*j-1) + f (2*j)) (∑' l, f l) := by
  have he : Summable (fun j : ℤ => f (2*j)) :=
    hf.comp_injective (i := fun j : ℤ => 2*j) (by intro i j h; dsimp at h; omega)
  have hl : Summable (fun j : ℤ => f (2*j-1)) :=
    hf.comp_injective (i := fun j : ℤ => 2*j-1) (by intro i j h; dsimp at h; omega)
  have hr : Summable (fun j : ℤ => f (2*j+1)) :=
    hf.comp_injective (i := fun j : ℤ => 2*j+1) (by intro i j h; dsimp at h; omega)
  have hshift : (∑' j : ℤ, f (2*j-1)) = ∑' j : ℤ, f (2*j+1) := by
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq (fun j : ℤ => f (2*j-1))]
    refine tsum_congr fun j => ?_
    change f (2 * (j + 1) - 1) = _
    rw [show 2 * (j + 1) - 1 = 2*j+1 by ring]
  have hpar : (∑' l, f l) = (∑' j : ℤ, f (2*j)) + ∑' j : ℤ, f (2*j+1) := by
    rw [← parityEquiv.tsum_eq f]
    exact Summable.tsum_sum (f := f ∘ parityEquiv) he hr
  rw [hpar]
  constructor
  · have h := he.hasSum.add ((hl.hasSum.add hr.hasSum).div_const (2 : ℝ))
    rw [hshift, add_self_div_two] at h
    exact h
  · have h := hl.hasSum.add he.hasSum
    rw [hshift, add_comm (∑' j : ℤ, f (2*j+1))] at h
    exact h

/-- Entropy comparison for one refinement of a finitely supported
nonnegative mass sequence. The error is charged to adjacent fine sites. -/
theorem entropy_sum (hw : 0 < w) {p : ℤ → ℝ} (hp : ∀ j, 0 ≤ p j)
    (hfin : (Function.support p).Finite) :
    (∑' l : ℤ, entropy (w / 2) (p l)) ≤
      (∑' j : ℤ, entropy w (p (2*j) + (p (2*j-1) + p (2*j+1)) / 2)) +
        8 * ∑' l : ℤ, cost (p l) (p (l+1)) := by
  have hf : Function.HasFiniteSupport p := hfin
  have hsub (f : ℤ → ℤ) (hinj : Function.Injective f) :
      Function.HasFiniteSupport (fun j => p (f j)) :=
    Function.HasFiniteSupport.fun_comp_of_injective hinj hf
  have he := hsub (fun j => 2*j) (by intro i j h; dsimp at h; omega)
  have hl := hsub (fun j => 2*j-1) (by intro i j h; dsimp at h; omega)
  have hr := hsub (fun j => 2*j+1) (by intro i j h; dsimp at h; omega)
  have hn := hsub (fun j => j+1) (by intro i j h; dsimp at h; omega)
  have hfine : Summable (fun l : ℤ => entropy (w / 2) (p l)) :=
    summable_of_hasFiniteSupport (hf.fun_comp (g := entropy (w / 2)) (by simp [entropy]))
  unfold Function.HasFiniteSupport at he hl hr hn
  have hcoarse : Summable (fun j : ℤ =>
      entropy w (p (2*j) + (p (2*j-1) + p (2*j+1)) / 2)) := by
    apply summable_of_hasFiniteSupport
    refine (he.union (hl.union hr)).subset ?_
    intro j hj
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    exact hj (by simp [h.1, h.2.1, h.2.2, entropy])
  have hcost : Summable (fun l : ℤ => cost (p l) (p (l+1))) := by
    apply summable_of_hasFiniteSupport
    refine (hfin.union hn).subset ?_
    intro j hj
    by_contra h
    simp only [Set.mem_union, Function.mem_support, not_or, not_not] at h
    exact hj (by simp [h.1, h.2, cost])
  refine hasSum_le ?_ (parity_sums hfine).1
    (hcoarse.hasSum.add ((parity_sums hcost).2.mul_left 8))
  intro j
  have hsym : cost (p (2*j)) (p (2*j-1)) = cost (p (2*j-1)) (p (2*j)) := by
    rw [cost, cost, sub_sq_comm, add_comm]
  have h := entropy_step hw (hp (2*j)) (hp (2*j-1)) (hp (2*j+1))
  rw [hsym] at h
  simpa only [sub_add_cancel] using h

end Parabolic.TimeTent
