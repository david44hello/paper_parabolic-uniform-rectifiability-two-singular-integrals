-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.SliceSum
public import Parabolic.Indicator

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic
variable {j : ℕ} {μ : Measure (Point j)} {γ : Measure ℝ}
  [IsLocallyFiniteMeasure γ] {s C R a M : ℝ}

/-- Fubini for the indicator of the outer cylinder. Only the restriction of the
ambient measure to that cylinder needs to be the given product. -/
theorem cylinder_fubini {p : Point j}
    (he : μ.restrict (cylinder j (2*R)) = (volume.prod γ).restrict (cylinder j (2*R)))
    (hint : IntegrableOn (fun q => (cylinder j (2*R)).indicator (fun _ => (1:ℝ)) q •
      scalar s (par p q)) {q | gauge (par p q) ∈ Ioo a (10*R)} μ) :
    Integrable (slice s R a p) (γ.restrict (times (2*R))) ∧
    integralOn par μ (scalar s) ((cylinder j (2*R)).indicator fun _ => 1) (Ioo a (10*R)) p =
      ∫ u in times (2*R), slice s R a p u ∂γ := by
  let B := cylinder j (2*R)
  let S := {q | gauge (par p q) ∈ Ioo a (10*R)}
  let F := fun q => scalar s (par p q)
  let H := fun q => (Ioo a (10*R)).indicator (fun _ => F q) (gauge (par p q))
  have hB : MeasurableSet B := measurable_cylinder
  have hS : MeasurableSet S := measurableSet_gauge_mem measurable_uncurry_par measurableSet_Ioo _
  have eqB : (fun q => B.indicator (fun _ => (1:ℝ)) q • scalar s (par p q)) =
      B.indicator F := by
    ext q
    by_cases hq : q ∈ B <;> simp [hq,F]
  have eqS : H = S.indicator F := by
    ext q
    simp [H,S,indicator]
  have eqμ : (μ.restrict S).restrict B =
      (((volume : Measure (Space j)).restrict (Metric.ball 0 (2*R))).prod
        (γ.restrict (times (2*R)))).restrict S := by
    rw [Measure.prod_restrict]
    change _ = ((volume.prod γ).restrict (cylinder j (2*R))).restrict S
    rw [← he, Measure.restrict_restrict hS, Measure.restrict_restrict hB, inter_comm]
  have hi : Integrable H (((volume : Measure (Space j)).restrict (Metric.ball 0 (2*R))).prod
      (γ.restrict (times (2*R)))) := by
    rw [eqS, integrable_indicator_iff hS, IntegrableOn, ← eqμ, ← IntegrableOn,
      ← integrable_indicator_iff hB, ← eqB]
    exact hint
  refine ⟨hi.integral_prod_right, ?_⟩
  change _ = ∫ u in times (2*R), (∫ x in Metric.ball 0 (2*R), H (x,u)) ∂γ
  rw [← integral_prod_symm H hi, eqS, integral_indicator hS, ← eqμ]
  change (∫ q in S, B.indicator (fun _ => (1:ℝ)) q • scalar s (par p q) ∂μ) = _
  rw [eqB, integral_indicator hB]

/-- Local box obstruction in the non-atomic range j < s < j+2.
The measure agrees with a product on the larger ball only. -/
theorem no_local_plane_product (hs : (j:ℝ) < s) (hs' : s < (j:ℝ)+2)
    (hC : 0 < C) (hR : 0 < R) (hM : 0 < M)
    (hQ : Annular par μ (scalar s) M) (hz : 0 ∈ μ.support)
    (he : μ.restrict (ball par 0 (10*R)) = (volume.prod γ).restrict (ball par 0 (10*R)))
    (hg : ∀ p ∈ μ.support ∩ cylinder j R, ∀ r : ℝ, 0 < r → r < 5*R →
      ENNReal.ofReal (r ^ s / C) ≤ μ (ball par p r) ∧
      μ (ball par p r) ≤ ENNReal.ofReal (C * r ^ s)) : False := by
  let U := ball par (0 : Point j) (10*R)
  let A := cylinder j R
  let B := cylinder j (2*R)
  have he' {T : Set (Point j)} (hT : T ⊆ U) :
      μ.restrict T = (volume.prod γ).restrict T := by
    rw [← Measure.restrict_restrict_of_subset (μ := μ) hT, he,
      Measure.restrict_restrict_of_subset hT]
  have he'' {T : Set (Point j)} (hT : T ⊆ U) : μ T = (volume.prod γ) T := by
    rw [← Measure.restrict_apply_univ, he' hT, Measure.restrict_apply_univ]
  have hA : A ⊆ U := fun _ h => lt_trans (show _ < 3*R from cylinder_ball hR h) (by linarith)
  have hB : B ⊆ U := fun _ h => lt_trans
    (show _ < 3*(2*R) from cylinder_ball (by positivity) h) (by linarith)
  have hpos : 0 < μ A := by
    apply (Measure.mem_support_iff_forall _).mp hz
    exact (Metric.isOpen_ball.prod isOpen_Ioo).mem_nhds
      ⟨Metric.mem_ball_self hR,by dsimp; linarith [sq_pos_of_pos hR],by dsimp; positivity⟩
  have hfA : μ A ≠ ∞ := by rw [he'' hA]; exact cylinder_finite γ
  have hfB : μ B ≠ ∞ := by rw [he'' hB]; exact cylinder_finite γ
  obtain ⟨L,_,hL⟩ := hQ.small_value hM measurable_cylinder measurable_cylinder hpos hfA hfB
  obtain ⟨a,ha,ha',hlarge⟩ := large_slice_sum hs hs' hC hR γ L
  obtain ⟨p,⟨hp,hps⟩,hi,hl⟩ := hL a _ ha ha'
  obtain ⟨hfi,hint⟩ := cylinder_fubini (he' hB) hi
  rw [hint] at hl
  refine hl.not_ge (hlarge p hp ?_ hfi)
  intro r hr hrR
  have hsub : ball par p r ⊆ U := by
    intro q hq
    have hx : gauge (par 0 p) < 3*R := cylinder_ball hR hp
    have hy : gauge (par p q) < r := hq
    change gauge (par 0 q) < 10*R
    linarith [par_triangle 0 p q]
  rw [← he'' hsub]
  exact hg p ⟨hps,hp⟩ r hr hrR
end Parabolic
