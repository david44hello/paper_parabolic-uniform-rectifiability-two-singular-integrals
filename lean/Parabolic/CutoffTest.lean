-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Poincare
public import Parabolic.HeightCutoff

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

namespace CutoffTest

variable {d : ℕ} {μ : Measure (Point d)} {s : ℝ} {B : Set (Point d)}
  {χ w : Point d → ℝ}

private def edge (s : ℝ) (f : Point d → ℝ) (p q : Point d) : ℝ≥0∞ :=
  ENNReal.ofReal ((f p - f q) ^ 2 * heat s (par p q))

private theorem edge_comm (s : ℝ) (f : Point d → ℝ) (p q : Point d) :
    edge s f p q = edge s f q p := by
  rw [edge, edge, sub_sq_comm (f p), ← par_neg p q, heat_neg]

private theorem edge_measurable (s : ℝ) {f : Point d → ℝ} (hf : Measurable f) :
    Measurable (Function.uncurry (edge s f)) :=
  ((((hf.comp measurable_fst).sub (hf.comp measurable_snd)).pow_const (2 : ℕ)).mul
    ((measurable_heat s).comp measurable_uncurry_par)).ennreal_ofReal

private theorem square_le {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (u v : ℝ) :
    (a ^ 2 * u - b ^ 2 * v) ^ 2 ≤ 2 * ((a * u - b * v) ^ 2 + u ^ 2 * (a - b) ^ 2) := by
  have ha' := pow_le_one₀ ha.1 ha.2 (n := 2)
  have hb' := pow_le_one₀ hb.1 hb.2 (n := 2)
  have he : a ^ 2 * u - b ^ 2 * v = b * (a * u - b * v) + a * (u * (a - b)) := by ring
  rw [he]
  calc
    _ ≤ 2 * ((b * (a * u - b * v)) ^ 2 + (a * (u * (a - b))) ^ 2) := by
      nlinarith only [sq_nonneg (b * (a * u - b * v) - a * (u * (a - b)))]
    _ ≤ _ := by
      rw [mul_pow b, mul_pow a, mul_pow u]
      exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_of_le_one_left (sq_nonneg _) hb')
        (mul_le_of_le_one_left (mul_nonneg (sq_nonneg _) (sq_nonneg _)) ha')) zero_le_two

/-- Interior pairs use the ordinary product difference estimate. -/
private theorem edge_inside (s : ℝ) (hχ : ∀ p, χ p ∈ Icc (0 : ℝ) 1)
    (w : Point d → ℝ) (p q : Point d) :
    edge s (fun z => χ z ^ 2 * w z) p q ≤
      2 * (edge s (fun z => χ z * w z) p q + ENNReal.ofReal (w p ^ 2) * edge s χ p q) := by
  have hn : 0 ≤ heat s (par p q) := by unfold heat; split <;> positivity
  unfold edge
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_right (square_le (hχ p) (hχ q) (w p) (w q)) hn).trans_eq ?_
  ring

/-- If the second endpoint is outside, only the first endpoint is charged. -/
private theorem edge_outside (s : ℝ) (hχ : ∀ p, χ p ∈ Icc (0 : ℝ) 1)
    (w : Point d → ℝ) (p q : Point d) (hz : χ q = 0) :
    edge s (fun z => χ z ^ 2 * w z) p q ≤ ENNReal.ofReal (w p ^ 2) * edge s χ p q := by
  have hn : 0 ≤ heat s (par p q) := by unfold heat; split <;> positivity
  have hu : χ p ^ 2 ≤ 1 := pow_le_one₀ (hχ p).1 (hχ p).2
  rw [edge, edge, ← ENNReal.ofReal_mul (sq_nonneg _)]
  simp only [hz, zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = χ p ^ 2 * (w p ^ 2 * (χ p ^ 2 * heat s (par p q))) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hu

private def cost (s : ℝ) (B : Set (Point d)) (χ w : Point d → ℝ) (p q : Point d) : ℝ≥0∞ :=
  B.indicator (fun z => ENNReal.ofReal (w z ^ 2)) p * edge s χ p q

private def inside (s : ℝ) (B : Set (Point d)) (f : Point d → ℝ) (p q : Point d) : ℝ≥0∞ :=
  (B ×ˢ B).indicator (Function.uncurry (edge s f)) (p, q)

private theorem cost_measurable (s : ℝ) (hB : MeasurableSet B) (hm : Measurable χ)
    (hw : Measurable w) : Measurable (Function.uncurry (cost s B χ w)) :=
  (((hw.pow_const (2 : ℕ)).ennreal_ofReal.indicator hB).comp measurable_fst).mul
    (edge_measurable s hm)

private theorem pointwise (s : ℝ) (hχ : ∀ p, χ p ∈ Icc (0 : ℝ) 1)
    (hs : Function.support χ ⊆ B) (w : Point d → ℝ) (p q : Point d) :
    edge s (fun z => χ z ^ 2 * w z) p q ≤
      2 * (inside s B (fun z => χ z * w z) p q +
        (cost s B χ w p q + cost s B χ w q p)) := by
  have hout (x) (hx : x ∉ B) : χ x = 0 :=
    Function.notMem_support.mp (fun h => hx (hs h))
  have hsingle (x y) (hx : x ∈ B) (hy : y ∉ B) :
      edge s (fun z => χ z ^ 2 * w z) x y ≤ cost s B χ w x y := by
    rw [cost, indicator_of_mem hx]
    exact edge_outside s hχ w x y (hout y hy)
  by_cases hp : p ∈ B
  · by_cases hq : q ∈ B
    · have hpq : (p, q) ∈ B ×ˢ B := ⟨hp, hq⟩
      rw [inside, indicator_of_mem hpq, cost, indicator_of_mem hp]
      refine (edge_inside s hχ w p q).trans ?_
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl le_self_add) zero_le
    · exact (hsingle p q hp hq).trans ((le_self_add.trans le_add_self).trans
        (le_mul_of_one_le_left zero_le (by norm_num)))
  · by_cases hq : q ∈ B
    · rw [edge_comm]
      exact (hsingle q p hq hp).trans ((le_add_self.trans le_add_self).trans
        (le_mul_of_one_le_left zero_le (by norm_num)))
    · simp [edge, hout p hp, hout q hq]

private theorem inside_integral (μ : Measure (Point d)) (s : ℝ) (hB : MeasurableSet B)
    (f : Point d → ℝ) :
    (∫⁻ p, ∫⁻ q, inside s B f p q ∂μ ∂μ) = ∫⁻ p in B, ∫⁻ q in B, edge s f p q ∂μ ∂μ := by
  rw [← lintegral_indicator hB]
  apply lintegral_congr
  intro p
  by_cases hp : p ∈ B
  · rw [indicator_of_mem hp, ← lintegral_indicator hB]
    apply lintegral_congr
    intro q
    have hmem : (p, q) ∈ B ×ˢ B ↔ q ∈ B := ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩
    by_cases hq : q ∈ B
    · exact (indicator_of_mem (hmem.mpr hq) (Function.uncurry (edge s f))).trans
        (indicator_of_mem hq (edge s f p)).symm
    · exact (indicator_of_notMem (mt hmem.mp hq) (Function.uncurry (edge s f))).trans
        (indicator_of_notMem hq (edge s f p)).symm
  · simp [inside, Set.indicator, hp]

private theorem double_add {X : Type} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    (F : X → X → ℝ≥0∞) {G : X → X → ℝ≥0∞} (hG : Measurable (Function.uncurry G)) :
    (∫⁻ p, ∫⁻ q, F p q + G p q ∂ν ∂ν) =
      (∫⁻ p, ∫⁻ q, F p q ∂ν ∂ν) + ∫⁻ p, ∫⁻ q, G p q ∂ν ∂ν := by
  have hrow (p : X) : Measurable (G p) := hG.comp measurable_prodMk_left
  simp_rw [lintegral_add_right _ (hrow _)]
  exact lintegral_add_right _ hG.lintegral_prod_right'

/-- Integration of the term charged to the first endpoint uses the
uniform cutoff estimate on each row. -/
private theorem cost_bound (hB : MeasurableSet B) (hm : Measurable χ) (hw : Measurable w)
    {D : ℝ≥0∞} (hcost : ∀ p, (∫⁻ q, edge s χ p q ∂μ) ≤ D) :
    (∫⁻ p, ∫⁻ q, cost s B χ w p q ∂μ ∂μ) ≤
      D * ∫⁻ p in B, ENNReal.ofReal (w p ^ 2) ∂μ := by
  let W := B.indicator (fun z => ENNReal.ofReal (w z ^ 2))
  have hW : Measurable W := (hw.pow_const (2 : ℕ)).ennreal_ofReal.indicator hB
  have hrow (p : Point d) : Measurable (edge s χ p) :=
    (edge_measurable s hm).comp measurable_prodMk_left
  calc
    _ ≤ ∫⁻ p, D * W p ∂μ := by
      refine lintegral_mono fun p => ?_
      change (∫⁻ q, W p * edge s χ p q ∂μ) ≤ D * W p
      rw [lintegral_const_mul _ (hrow p), mul_comm D]
      exact mul_le_mul_of_nonneg_left (hcost p) zero_le
    _ = _ := by
      rw [lintegral_const_mul _ hW]
      unfold W
      rw [lintegral_indicator hB]

/-- The two endpoint costs agree by Tonelli. The factor of two in the
pointwise inequality cancels the half in the full energy. -/
theorem energy_bound [SFinite μ] (hB : MeasurableSet B) (hm : Measurable χ)
    (hχ : ∀ p, χ p ∈ Icc (0 : ℝ) 1) (hs : Function.support χ ⊆ B)
    (hw : Measurable w) {D : ℝ≥0∞}
    (hcost : ∀ p, (∫⁻ q, ENNReal.ofReal ((χ p - χ q) ^ 2 * heat s (par p q)) ∂μ) ≤ D) :
    heatEnergy μ s univ (fun p => χ p ^ 2 * w p) ≤
      2 * heatEnergy μ s B (fun p => χ p * w p) +
      2 * D * (∫⁻ p in B, ENNReal.ofReal (w p ^ 2) ∂μ) := by
  let E := inside s B (fun z => χ z * w z)
  let G := cost s B χ w
  have hG : Measurable (Function.uncurry G) := cost_measurable s hB hm hw
  have hG' : Measurable (Function.uncurry (fun p q => G q p)) := hG.comp measurable_swap
  have hsum : Measurable (Function.uncurry (fun p q => G p q + G q p)) := hG.add hG'
  have hswap : (∫⁻ p, ∫⁻ q, G q p ∂μ ∂μ) = ∫⁻ p, ∫⁻ q, G p q ∂μ ∂μ :=
    (lintegral_lintegral_swap hG.aemeasurable).symm
  have hg : (∫⁻ p, ∫⁻ q, G p q ∂μ ∂μ) ≤
      D * ∫⁻ p in B, ENNReal.ofReal (w p ^ 2) ∂μ :=
    cost_bound hB hm hw (s := s) hcost
  have hlocal : (∫⁻ p, ∫⁻ q, E p q ∂μ ∂μ) =
      2 * heatEnergy μ s B (fun p => χ p * w p) := by
    unfold E
    rw [inside_integral μ s hB, heatEnergy, ENNReal.mul_div_cancel (by norm_num) (by norm_num)]
    rfl
  rw [heatEnergy, Measure.restrict_univ, ENNReal.div_le_iff' (by norm_num) (by norm_num)]
  calc
    _ ≤ ∫⁻ p, ∫⁻ q, 2 * (E p q + (G p q + G q p)) ∂μ ∂μ :=
      lintegral_mono fun p => lintegral_mono fun q => pointwise s hχ hs w p q
    _ = 2 * ((∫⁻ p, ∫⁻ q, E p q ∂μ ∂μ) +
        ((∫⁻ p, ∫⁻ q, G p q ∂μ ∂μ) + ∫⁻ p, ∫⁻ q, G q p ∂μ ∂μ)) := by
      simp_rw [lintegral_const_mul' (2 : ℝ≥0∞) _ (by norm_num)]
      rw [double_add E hsum, double_add G hG']
    _ ≤ _ := by
      rw [hlocal, hswap, mul_assoc (2 : ℝ≥0∞) D, two_mul (D * _)]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (add_le_add hg hg)) zero_le

end CutoffTest

/-- Section 5.3 cutoff test. A uniform bound on the cutoff energy at each
point controls the full energy of the test by the local energy of χw and
the local second moment of w. -/
theorem cutoff_test_energy {d : ℕ} {μ : Measure (Point d)} {s C h : ℝ}
    {χ w : Point d → ℝ} (hμ : μ.Regular) (hh : 0 < h) (hm : Measurable χ)
    (hχ : ∀ p, χ p ∈ Icc (0 : ℝ) 1)
    (hsupp : Function.support χ ⊆ ball par 0 (2 * h))
    (hcost : ∀ x : Point d, (∫⁻ y, ENNReal.ofReal ((χ x - χ y) ^ 2 * heat s (par x y)) ∂μ) ≤
      ENNReal.ofReal (C / h)) (hw : Measurable w) :
    heatEnergy μ s univ (fun p => χ p ^ 2 * w p) ≤
      2 * heatEnergy μ s (ball par 0 (4 * h)) (fun p => χ p * w p) +
      ENNReal.ofReal (6 * C / h) *
        (∫⁻ p in ball par 0 (4 * h), ENNReal.ofReal (w p ^ 2) ∂μ) := by
  have hsub : Function.support χ ⊆ ball par 0 (4 * h) :=
    fun p hp => (show gauge (par 0 p) < 2 * h from hsupp hp).trans (by linarith)
  refine (CutoffTest.energy_bound (measurable_ball _ _) hm hχ hsub hw hcost).trans ?_
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ zero_le)
  rw [show 6 * C / h = 6 * (C / h) by ring,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6), ENNReal.ofReal_ofNat]
  exact mul_le_mul_of_nonneg_right (by norm_num) zero_le

end Parabolic
