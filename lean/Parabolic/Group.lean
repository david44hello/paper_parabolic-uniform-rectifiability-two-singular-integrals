-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Geometry

@[expose] public section
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Parabolic
variable {d : ℕ}

variable {n m : ℕ}

theorem rotate_left (x : Space (n+n)) (i : Fin n) :
    rotate x (Fin.castAdd n i) = -x (Fin.natAdd n i) := by
  simp only [rotate, WithLp.ofLp_toLp, Fin.addCases_left]

theorem rotate_right (x : Space (n+n)) (i : Fin n) :
    rotate x (Fin.natAdd n i) = x (Fin.castAdd n i) := by
  simp only [rotate, WithLp.ofLp_toLp, Fin.addCases_right]

theorem rotate_sub (x y : Space (n+n)) : rotate (x-y) = rotate x - rotate y := by
  ext i
  refine Fin.addCases ?_ ?_ i <;> intro j <;>
    simp only [PiLp.sub_apply, rotate_left, rotate_right]
  abel

theorem rotate_skew (x y : Space (n+n)) :
    inner ℝ (rotate x) y = -inner ℝ (rotate y) x := by
  rw [← add_eq_zero_iff_eq_neg, PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_add_distrib,
    Fin.sum_univ_add, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro i _
  simp only [rotate_left, rotate_right, Real.inner_apply]
  ring

theorem rotate_orthogonal (x : Space (n+n)) : inner ℝ (rotate x) x = 0 := by
  linarith [rotate_skew x x]

/-- The left translate of p by g equals the group difference with second argument -g. -/
theorem left_translate_difference (g p q : Point (n+n)) :
    groupDiff n (groupDiff n p (-g)) (groupDiff n q (-g)) = groupDiff n p q := by
  apply Prod.ext
  · simp only [groupDiff, Prod.fst_neg]
    abel
  · simp only [groupDiff, Prod.fst_neg, Prod.snd_neg, rotate_sub, inner_sub_left,
      inner_sub_right, inner_neg_right]
    have h : inner ℝ (rotate (-g.1)) p.1 = -inner ℝ (rotate g.1) p.1 := by
      rw [rotate_skew, inner_neg_right, rotate_skew g.1 p.1]
    have h' : inner ℝ (rotate (-g.1)) q.1 = -inner ℝ (rotate g.1) q.1 := by
      rw [rotate_skew, inner_neg_right, rotate_skew g.1 q.1]
    have h'' : inner ℝ (rotate (-g.1)) g.1 = 0 := by
      rw [rotate_skew, inner_neg_right, rotate_orthogonal, neg_zero, neg_zero]
    rw [h,h',h'',rotate_skew q.1 g.1]
    ring

/-- The translated isotropic product has additive differences in its own coordinates. -/
theorem product_difference {L : Space m →ₗᵢ[ℝ] Space (n+n)} (hL : Isotropic (groupDiff n) L)
    (g : Point (n+n)) (p q : Point m) :
    groupDiff n (groupDiff n (L p.1,p.2) (-g)) (groupDiff n (L q.1,q.2) (-g)) =
      (L (p.1-q.1), p.2-q.2) := by
  rw [left_translate_difference, map_sub]
  have hv := hL p.1 q.1
  simp only [groupDiff] at hv ⊢
  congr 1
  linarith

theorem scalar_on_translated_product {L : Space m →ₗᵢ[ℝ] Space (n+n)}
    (hL : Isotropic (groupDiff n) L) (s : ℝ) (g : Point (n+n)) (p q : Point m) :
    scalar s (groupDiff n (groupDiff n (L p.1,p.2) (-g)) (groupDiff n (L q.1,q.2) (-g))) =
      scalar s (par p q) := by
  rw [product_difference hL]
  simp only [scalar, gauge, par, Prod.fst_sub, Prod.snd_sub, L.norm_map]

theorem group_vertical_distance (p : Point (n+n)) (a : Space (n+n))
    (V : Submodule ℝ (Space (n+n))) :
    IsGLB (Set.range fun z : V × ℝ => gauge (groupDiff n p (a + z.1.val,z.2)))
      (spatialDistance a V p) :=
  vertical_distance p a V (fun w => inner ℝ (rotate w) p.1 / 2)

end Parabolic
