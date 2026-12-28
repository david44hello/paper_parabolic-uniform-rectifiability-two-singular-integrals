-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Simplex

@[expose] public section
open Set
noncomputable section
namespace Parabolic
variable {n d : ℕ}

private theorem coordinate_relation (i : Fin n → Fin d) (V : Submodule ℝ (Space d))
    (hV : Module.finrank ℝ V < n) :
    ∃ (g : Fin n → ℝ) (l : Fin n), 0 < |g l| ∧ (∀ t, |g t| ≤ |g l|) ∧
      ∀ v ∈ V, ∑ t, g t * v (i t) = 0 := by
  let π : Fin n → (V →ₗ[ℝ] ℝ) := fun t =>
    (EuclideanSpace.proj (i t) : Space d →L[ℝ] ℝ).toLinearMap.comp V.subtype
  have hdep : ¬ LinearIndependent ℝ π := by
    intro h
    have hle := h.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_linearMap_self] at hle
    exact hV.not_ge hle
  obtain ⟨g,hg,t,ht⟩ := Fintype.not_linearIndependent_iff.mp hdep
  obtain ⟨l,_,hl⟩ := Finset.exists_max_image Finset.univ (fun j => |g j|) ⟨t, Finset.mem_univ _⟩
  refine ⟨g,l,(abs_pos.mpr ht).trans_le (hl t (Finset.mem_univ _)),fun j => hl j (Finset.mem_univ _),?_⟩
  intro v hv
  have h := congrArg (fun f : V →ₗ[ℝ] ℝ => f ⟨v,hv⟩) hg
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, LinearMap.zero_apply] at h
  exact h

private theorem coordinate_residual {i : Fin n → Fin d} {g : Fin n → ℝ}
    {V : Submodule ℝ (Space d)} {l : Fin n}
    (hm : 0 < |g l|) (hg : ∀ t, |g t| ≤ |g l|)
    (hvan : ∀ v ∈ V, ∑ t, g t * v (i t) = 0)
    (a : Space d) (p : Point d) {ε : ℝ} (hp : spatialDistance a V p < ε) :
    |∑ t, g t * (p.1 (i t) - a (i t))| < (n:ℝ) * |g l| * ε := by
  obtain ⟨v,hv,hd⟩ := (Metric.infDist_lt_iff (show (V : Set (Space d)).Nonempty from
    ⟨0,V.zero_mem⟩)).mp hp
  rw [dist_eq_norm] at hd
  let w := p.1 - a - v
  have hε : 0 < ε := (norm_nonneg _).trans_lt hd
  rw [← sub_zero (∑ t, g t * (p.1 (i t) - a (i t))), ← hvan v hv, ← Finset.sum_sub_distrib]
  calc
    _ = |∑ t, g t * w (i t)| := by simp only [w, PiLp.sub_apply, mul_sub]
    _ ≤ ∑ t, |g t * w (i t)| := Finset.abs_sum_le_sum_abs _ _
    _ < ∑ _t : Fin n, |g l| * ε := by
      apply Finset.sum_lt_sum_of_nonempty ⟨l,Finset.mem_univ _⟩
      intro t _
      have htw : |w (i t)| < ε := by
        rw [← Real.norm_eq_abs]
        exact (PiLp.norm_apply_le w (i t)).trans_lt hd
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_right (hg t) (abs_nonneg _)).trans_lt
        (mul_lt_mul_of_pos_left htw hm)
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin, mul_assoc]

/-- If a ball contains a displacement from its center in each of n independent
coordinate directions, a plane of smaller dimension misses one of those points. -/
theorem vertex_of_coordinate_steps {E : Set (Point d)} (i : Fin n → Fin d)
    {p : Point d} (hp : p ∈ E) {r : ℝ} (hr : 0 < r)
    (hstep : ∀ l : Fin n, ∃ q ∈ E, q ∈ ball par p (r/2) ∧
      r / 128 ≤ |q.1 (i l) - p.1 (i l)| ∧ ∀ t, t ≠ l → q.1 (i t) = p.1 (i t))
    (a : Space d) (V : Submodule ℝ (Space d)) (hdim : Module.finrank ℝ V < n) :
    ∃ q ∈ E, q ∈ ball par p (r/2) ∧
      (1 / (256 * (n:ℝ))) * r ≤ spatialDistance a V q := by
  obtain ⟨g,l,hm,hg,hvan⟩ := coordinate_relation i V hdim
  obtain ⟨q,hq,hqb,hgap,hother⟩ := hstep l
  by_contra! hbad
  have hpb : p ∈ ball par p (r/2) := by simpa [ball,par,gauge] using half_pos hr
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt hdim
  let f := fun x : Point d => ∑ t, g t * (x.1 (i t) - a (i t))
  have hb (x : Point d) (hx : x ∈ E) (hxb : x ∈ ball par p (r/2)) :
      |f x| < |g l| * (r/256) := by
    have h := coordinate_residual hm hg hvan a x (hbad x hx hxb)
    simpa only [show (n:ℝ) * |g l| * (1/(256*(n:ℝ))*r) = |g l| * (r/256) by field_simp]
      using h
  have he : f q - f p = g l * (q.1 (i l) - p.1 (i l)) := by
    unfold f
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem l (Finset.mem_univ _)]
    · ring
    · intro t _ ht
      rw [hother t ht, sub_self]
  have ht := abs_sub (f q) (f p)
  rw [he, abs_mul] at ht
  linarith [hb p hp hpb,hb q hq hqb,mul_le_mul_of_nonneg_left hgap hm.le]

end Parabolic
