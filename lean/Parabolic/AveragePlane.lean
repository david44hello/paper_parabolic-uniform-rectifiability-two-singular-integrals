-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Growth

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d j : ℕ} {μ : Measure (Point d)} {B : Set (Point d)} {A : ℝ}
  {L : Space j →ₗᵢ[ℝ] Space d}

/-- Translating the spatial parametrization by a point of the plane does
not change the volume of a horizontal section. -/
theorem plane_section_translate (L : Space j →ₗᵢ[ℝ] Space d) (B : Set (Point d))
    {x : Point d} (hx : x.1 ∈ Set.range L) :
    volume ((fun h : Space j => (L h, x.2)) ⁻¹' B) =
      volume ((fun h : Space j => x + (L h, 0)) ⁻¹' B) := by
  obtain ⟨v, hv⟩ := hx
  have he : (fun h : Space j => x + (L h, 0)) =
      (fun h : Space j => (L h, x.2)) ∘ (v + ·) := by
    funext h
    simp [Prod.ext_iff, map_add, hv]
  rw [he, Set.preimage_comp, measure_preimage_add]

/-- Averaging a measure along the plane gives exactly the product of plane
volume with its time marginal. Both iterated integrals count the same pairs. -/
theorem productModel_eq_plane_average [SFinite μ]
    (hs : ∀ᵐ x ∂μ, x.1 ∈ Set.range L) (hB : MeasurableSet B) :
    productModel par 0 L (μ.map Prod.snd) B =
      ∫⁻ h : Space j, μ ((fun x => x + (L h, 0)) ⁻¹' B) ∂volume := by
  let P := fun z : Point j => (L z.1, z.2)
  let T := fun z : Space j × Point d => z.2 + (L z.1, (0 : ℝ))
  have hp : Measurable P := (L.continuous.comp continuous_fst).prodMk continuous_snd |>.measurable
  have ht : Measurable T :=
    (continuous_snd.add ((L.continuous.comp continuous_fst).prodMk continuous_const)).measurable
  have hm : Measurable (fun t : ℝ => volume ((fun h : Space j => (L h, t)) ⁻¹' B)) :=
    measurable_measure_prodMk_right (μ := (volume : Measure (Space j))) (hp hB)
  have he : productModel par 0 L (μ.map Prod.snd) =
      ((volume : Measure (Space j)).prod (μ.map Prod.snd)).map P := by
    simp [productModel, par, P]
  rw [he, Measure.map_apply hp hB]
  calc
    _ = ∫⁻ t : ℝ, volume ((fun h : Space j => (L h, t)) ⁻¹' B) ∂μ.map Prod.snd :=
      Measure.prod_apply_symm (hp hB)
    _ = ∫⁻ x, volume ((fun h : Space j => (L h, x.2)) ⁻¹' B) ∂μ :=
      lintegral_map hm measurable_snd
    _ = ∫⁻ x, volume ((fun h : Space j => x + (L h, 0)) ⁻¹' B) ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hs] with x hx
      exact plane_section_translate L B hx
    _ = ((volume : Measure (Space j)).prod μ) (T ⁻¹' B) :=
      (Measure.prod_apply_symm (ht hB)).symm
    _ = _ := Measure.prod_apply (ht hB)

/-- Section 4 averaging formula for the time marginal of the double ball. -/
theorem productModel_average_ball [SFinite μ]
    (hs : μ.support ⊆ {x | x.1 ∈ Set.range L}) (hB : MeasurableSet B) :
    productModel par 0 L ((μ.restrict (ball par 0 2)).map Prod.snd) B =
      ∫⁻ h : Space j, (μ.restrict (ball par 0 2))
        ((fun x => x + (L h, 0)) ⁻¹' B) ∂volume := by
  refine productModel_eq_plane_average ?_ hB
  filter_upwards [ae_restrict_of_ae (Measure.support_mem_ae (μ := μ))] with x hx
  exact hs hx

private theorem average_plane_spatial_bound {x : Point d} {R : ℝ}
    (hx : x ∈ ball par 0 R) : ‖x.1‖ < R := by
  change gauge (par 0 x) < R at hx
  rw [par, zero_sub, gauge_neg] at hx
  exact (spatial_le_gauge _).trans_lt hx

/-- Only shifts of norm strictly less than three can contribute to the
time-marginal construction on the unit ball. -/
theorem plane_shift_mem_three {x : Point d} {h : Space j} (hx : x ∈ ball par 0 2)
    (hy : x + (L h, 0) ∈ ball par 0 1) : h ∈ Metric.ball (0 : Space j) 3 := by
  have h1 := average_plane_spatial_bound (x := x + (L h, 0)) hy
  simp only [Prod.fst_add] at h1
  have h2 := average_plane_spatial_bound hx
  rw [Metric.mem_ball, dist_zero_right, ← L.norm_map h]
  have he : x.1 + L h - x.1 = L h := by abel
  have hle := norm_sub_le (x.1 + L h) x.1
  rw [he] at hle
  linarith

theorem plane_average_zero_of_notMem (μ : Measure (Point d)) (L : Space j →ₗᵢ[ℝ] Space d)
    (hB : MeasurableSet B) (hsub : B ⊆ ball par 0 1)
    {h : Space j} (hh : h ∉ Metric.ball (0 : Space j) 3) :
    (μ.restrict (ball par 0 2)) ((fun x => x + (L h, 0)) ⁻¹' B) = 0 := by
  have hm : Measurable (fun x : Point d => x + (L h, 0)) :=
    measurable_id.add measurable_const
  rw [Measure.restrict_apply (hm hB)]
  refine measure_mono_null (t := ∅) ?_ (measure_empty (μ := μ))
  rintro x ⟨hy, hx⟩
  exact (hh (plane_shift_mem_three (L := L) hx (hsub hy))).elim

/-- Domination of all plane translates gives an upper bound for the actual
product model on the unit ball, with its time marginal taken on the double ball. -/
theorem productModel_average_ball_le [SFinite μ]
    (hs : μ.support ⊆ {x | x.1 ∈ Set.range L})
    (hdom : ∀ h : Space j, μ.map (fun x => x + (L h, 0)) ≤ ENNReal.ofReal A • μ)
    (hB : MeasurableSet B) (hsub : B ⊆ ball par 0 1) :
    productModel par 0 L ((μ.restrict (ball par 0 2)).map Prod.snd) B ≤
      volume (Metric.ball (0 : Space j) 3) * ENNReal.ofReal A * μ B := by
  rw [productModel_average_ball hs hB]
  calc
    _ ≤ ∫⁻ h : Space j, (Metric.ball (0 : Space j) 3).indicator
        (fun _ => ENNReal.ofReal A * μ B) h ∂volume := by
      refine lintegral_mono fun h => ?_
      by_cases hh : h ∈ Metric.ball (0 : Space j) 3
      · rw [indicator_of_mem hh]
        have hm : Measurable (fun x : Point d => x + (L h, 0)) :=
          measurable_id.add measurable_const
        refine (Measure.restrict_le_self _).trans ?_
        rw [← Measure.map_apply hm hB]
        exact hdom h B
      · rw [indicator_of_notMem hh, plane_average_zero_of_notMem μ L hB hsub hh]
    _ = _ := by rw [lintegral_indicator_const measurableSet_ball, mul_comm, mul_assoc]

/-- Measure form of the local domination, usable directly on arbitrary sets. -/
theorem productModel_average_restrict_le [SFinite μ]
    (hs : μ.support ⊆ {x | x.1 ∈ Set.range L})
    (hdom : ∀ h : Space j, μ.map (fun x => x + (L h, 0)) ≤ ENNReal.ofReal A • μ) :
    (productModel par 0 L ((μ.restrict (ball par 0 2)).map Prod.snd)).restrict (ball par 0 1) ≤
      (volume (Metric.ball (0 : Space j) 3) * ENNReal.ofReal A) • μ.restrict (ball par 0 1) := by
  have hm : MeasurableSet (ball par (0 : Point d) 1) :=
    measurableSet_gauge_mem continuous_uncurry_par.measurable measurableSet_Iio _
  apply Measure.le_iff.mpr
  intro S hS
  rw [Measure.restrict_apply hS, smul_apply, smul_eq_mul, Measure.restrict_apply hS]
  exact productModel_average_ball_le hs hdom (hS.inter hm) inter_subset_right

end Parabolic
