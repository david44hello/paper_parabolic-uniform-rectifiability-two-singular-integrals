-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Growth

@[expose] public section
open MeasureTheory Set
noncomputable section
namespace Parabolic
variable {m d : ℕ} {δ : Diff d}

/-- Coordinates in a translated product. The translation is on the left. -/
def chart (δ : Diff d) (g : Point d) (L : Space m →ₗᵢ[ℝ] Space d) (z : Point m) : Point d :=
  δ (L z.1,z.2) (-g)

theorem chart_continuous (hδ : Homogeneous δ) (g : Point d) (L : Space m →ₗᵢ[ℝ] Space d) :
    Continuous (chart δ g L) :=
  hδ.continuous.comp (((L.continuous.comp continuous_fst).prodMk continuous_snd).prodMk continuous_const)

theorem par_chart_diff (g : Point d) (L : Space m →ₗᵢ[ℝ] Space d) (p q : Point m) :
    par (chart par g L p) (chart par g L q) = (L (p.1-q.1),p.2-q.2) := by
  rw [chart, chart, par_homogeneous.translate, map_sub]
  rfl

/-- Pullback of the ball mass and kernel for a difference-preserving product chart. -/
theorem chart_formula (hδ : Homogeneous δ) (g : Point d) (L : Space m →ₗᵢ[ℝ] Space d)
    (hdiff : ∀ p q, δ (chart δ g L p) (chart δ g L q) = (L (p.1-q.1),p.2-q.2))
    (γ : Measure ℝ) (p : Point m) (r s : ℝ) :
    productModel δ g L γ (ball δ (chart δ g L p) r) =
      (volume.prod γ) (ball par p r) ∧
    ∀ q, scalar s (δ (chart δ g L p) (chart δ g L q)) = scalar s (par p q) := by
  have hdist (q : Point m) : gauge (δ (chart δ g L p) (chart δ g L q)) = gauge (par p q) := by
    rw [hdiff]
    simp only [gauge, par, Prod.fst_sub, Prod.snd_sub, L.norm_map]
  constructor
  · have hmeas : MeasurableSet (ball δ (chart δ g L p) r) :=
      measurableSet_gauge_mem hδ.continuous.measurable measurableSet_Iio _
    have he : chart δ g L ⁻¹' ball δ (chart δ g L p) r = ball par p r := by
      ext q
      change gauge (δ (chart δ g L p) (chart δ g L q)) < r ↔ gauge (par p q) < r
      rw [hdist]
    change ((volume.prod γ).map (chart δ g L)) _ = _
    rw [Measure.map_apply (chart_continuous hδ g L).measurable hmeas, he]
  · intro q
    simp only [scalar, hdiff, gauge, par, Prod.fst_sub, Prod.snd_sub, L.norm_map]

theorem par_product_ball (g : Point d) (L : Space m →ₗᵢ[ℝ] Space d)
    (γ : Measure ℝ) (p : Point m) (r : ℝ) :
    productModel par g L γ (ball par (chart par g L p) r) = (volume.prod γ) (ball par p r) :=
  (chart_formula par_homogeneous g L (par_chart_diff g L) γ p r 0).1

theorem group_product_ball {n : ℕ} (g : Point (n+n)) (L : Space m →ₗᵢ[ℝ] Space (n+n))
    (hL : Isotropic (groupDiff n) L) (γ : Measure ℝ) (p : Point m) (r : ℝ) :
    productModel (groupDiff n) g L γ (ball (groupDiff n) (chart (groupDiff n) g L p) r) =
      (volume.prod γ) (ball par p r) :=
  (chart_formula (group_homogeneous n) g L (product_difference hL g) γ p r 0).1

end Parabolic
