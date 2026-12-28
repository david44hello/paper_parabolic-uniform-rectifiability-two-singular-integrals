-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Cylinders
public import Parabolic.Cutoff
public import Parabolic.PlaneFormula

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Parabolic
variable {j : ℕ} {R s a A : ℝ}

def slice (s R a : ℝ) (p : Point j) (u : ℝ) : ℝ :=
  ∫ x in Metric.ball (0 : Space j) (2*R),
    (Ioo a (10*R)).indicator (fun _ => scalar s (par p (x,u))) (gauge (par p (x,u)))

private def tailFn (s a t : ℝ) (x : Space j) : ℝ :=
  {z : Space j | a < gauge (z,t)}.indicator (fun z => |scalar s (z,t)|) x

private theorem tail_measurable (a t : ℝ) :
    MeasurableSet {x : Space j | a < gauge (x,t)} :=
  measurableSet_lt measurable_const (measurable_gauge.comp (measurable_id.prodMk measurable_const))

private theorem tail_nonneg (s a t : ℝ) (x : Space j) : 0 ≤ tailFn s a t x :=
  Set.indicator_nonneg (fun _ _ => abs_nonneg _) x

private theorem tail_bounds {t : ℝ}
    (h : IntegrableOn (fun x : Space j => scalar s (x,t)) {x | a < gauge (x,t)} volume ∧
      (∫ x : Space j in {x | a < gauge (x,t)}, |scalar s (x,t)|) ≤ A * a^((j:ℝ)-s)) :
    Integrable (tailFn s a t : Space j → ℝ) volume ∧
      (∫ x : Space j, tailFn s a t x) ≤ A * a^((j:ℝ)-s) := by
  constructor
  · have hi : Integrable (fun x : Space j => scalar s (x,t))
        (volume.restrict {x | a < gauge (x,t)}) := h.1
    exact IntegrableOn.integrable_indicator hi.abs (tail_measurable _ _)
  · unfold tailFn
    rw [integral_indicator (tail_measurable _ _)]
    exact h.2

private theorem slice_near (p : Point j) (u : ℝ)
    (h : Integrable (tailFn s a (p.2-u) : Space j → ℝ) volume ∧
      (∫ x : Space j, tailFn s a (p.2-u) x) ≤ A * a^((j:ℝ)-s)) :
    -(A * a^((j:ℝ)-s)) ≤ slice s R a p u := by
  let F := fun x : Space j =>
    (Ioo a (10*R)).indicator (fun _ => scalar s (par p (x,u))) (gauge (par p (x,u)))
  let B := Metric.ball (0 : Space j) (2*R)
  have hg := h.1.comp_sub_left p.1
  have hle (x : Space j) : ‖F x‖ ≤ tailFn s a (p.2-u) (p.1-x) := by
    unfold F
    by_cases hx : gauge (par p (x,u)) ∈ Ioo a (10*R)
    · rw [indicator_of_mem hx, Real.norm_eq_abs, tailFn, indicator_of_mem]
      · exact le_rfl
      · exact hx.1
    rw [indicator_of_notMem hx, norm_zero]
    exact tail_nonneg _ _ _ _
  have hnorm : ‖slice s R a p u‖ ≤ A * a^((j:ℝ)-s) := by
    calc
      _ ≤ ∫ x in B, tailFn s a (p.2-u) (p.1-x) := by
        apply norm_integral_le_of_norm_le (hg.integrableOn (s := B))
        exact Eventually.of_forall hle
      _ ≤ ∫ x : Space j, tailFn s a (p.2-u) (p.1-x) :=
        setIntegral_le_integral hg (Eventually.of_forall fun x => tail_nonneg _ _ _ _)
      _ ≤ _ := by rw [integral_sub_left_eq_self]; exact h.2
  rw [Real.norm_eq_abs] at hnorm
  exact (abs_le.mp hnorm).1


private theorem slice_far (hs : (j:ℝ) < s) (hR : 0 < R) (ha : 0 < a)
    {p : Point j} (hp : p ∈ cylinder j R) {u : ℝ} (hu : u ∈ times (2*R))
    (hsep : a^2 ≤ |p.2-u|)
    (h : Integrable (tailFn s R (p.2-u) : Space j → ℝ) volume ∧
      (∫ x : Space j, tailFn s R (p.2-u) x) ≤ A * R^((j:ℝ)-s)) :
    (∫ x : Space j, scalar s (x,p.2-u)) - A * R^((j:ℝ)-s) ≤ slice s R a p u := by
  let f := fun x : Space j => scalar s (x,p.2-u)
  let B := Metric.ball (0 : Space j) (2*R)
  have ht : p.2-u ≠ 0 := abs_pos.mp ((sq_pos_of_pos ha).trans_le hsep)
  have hf : Integrable f volume := (plane_hasDerivAt hs ht).1
  have hB : MeasurableSet B := measurableSet_ball
  have heq : slice s R a p u = ∫ x : Space j, B.indicator (fun y => f (p.1-y)) x := by
    rw [slice, integral_indicator hB]
    refine setIntegral_congr_fun hB ?_
    intro x hx
    have hl : a < gauge (par p (x,u)) := by
      have h' := time_lower_gauge (sq_pos_of_pos ha) hsep (p.1-x)
      rw [Real.sqrt_sq ha.le] at h'
      exact (by linarith : a < 2*a).trans_le h'
    have hh := cylinder_upper hR hp (show (x,u) ∈ cylinder j (2*R) from ⟨hx,hu⟩)
    dsimp only
    rw [indicator_of_mem (show gauge (par p (x,u)) ∈ Ioo a (10*R) from ⟨hl,hh⟩)]
    rfl
  rw [heq]
  have hcomp : (∫ x : Space j, f (p.1-x) - tailFn s R (p.2-u) (p.1-x)) ≤
      ∫ x : Space j, B.indicator (fun y => f (p.1-y)) x := by
    apply integral_mono ((hf.comp_sub_left p.1).sub (h.1.comp_sub_left p.1))
      ((hf.comp_sub_left p.1).indicator hB)
    intro x
    change f (p.1-x) - tailFn s R (p.2-u) (p.1-x) ≤ _
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx]
      exact sub_le_self _ (tail_nonneg _ _ _ _)
    rw [indicator_of_notMem hx]
    have hxp : R < ‖p.1-x‖ := by
      have hp' : ‖p.1‖ < R := by simpa [Metric.mem_ball] using hp.1
      have hx' : 2*R ≤ ‖x‖ := by simpa [B, Metric.mem_ball] using hx
      have ht' := norm_sub_norm_le x p.1
      rw [norm_sub_rev] at ht'
      linarith
    have hxS : (p.1-x) ∈ {z : Space j | R < gauge (z,p.2-u)} :=
      hxp.trans_le (spatial_le_gauge (p.1-x,p.2-u))
    rw [tailFn, indicator_of_mem hxS, sub_nonpos]
    exact le_abs_self _
  rw [integral_sub (hf.comp_sub_left p.1) (h.1.comp_sub_left p.1),
    integral_sub_left_eq_self, integral_sub_left_eq_self] at hcomp
  exact (sub_le_sub_left h.2 _).trans hcomp

/-- Bounds for one spatial slice of the box test. The same A works for all
radii and all lower cutoffs, on either side of the time threshold. -/
theorem slice_bounds {j : ℕ} (hs : (j:ℝ) < s) (hs' : s < (j:ℝ) + 2) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ R a : ℝ, 0 < R → 0 < a →
      ∀ p ∈ cylinder j R, ∀ u ∈ times (2*R),
        -(A * a^((j:ℝ)-s)) ≤ slice s R a p u ∧
        (a^2 ≤ |p.2-u| →
          c * |p.2-u| ^ (-((s-(j:ℝ))/2)) - A * R^((j:ℝ)-s) ≤ slice s R a p u) := by
  obtain ⟨A,hA,h⟩ := truncated_plane_bound hs
  refine ⟨A, (∫ x : Space j, gauge (x,(1:ℝ)) ^ (-s)) * (1 - (s-(j:ℝ))/2), hA,
    mul_pos (plane_constant_pos hs) (by linarith), ?_⟩
  intro R a hR ha p hp u hu
  refine ⟨slice_near p u (tail_bounds (h a ha _)), ?_⟩
  intro hsep
  have ht := abs_pos.mp ((sq_pos_of_pos ha).trans_le hsep)
  have hlow := slice_far hs hR ha hp hu hsep (tail_bounds (h R hR _))
  rw [scalar_plane_formula hs ht, show -(s-(j:ℝ))/2 = -((s-(j:ℝ))/2) by ring] at hlow
  exact hlow

end Parabolic
