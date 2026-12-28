-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Maximal

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Parabolic

/-- Integrate a direct contribution and a contribution from each endpoint.
Only the energy kernel needs to be jointly measurable. -/
private theorem integrate_pair {X : Type} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
    {D E : X → X → ℝ≥0∞} (hE : Measurable (Function.uncurry E))
    {a b m : ℝ≥0∞} (hm : ν univ ≤ m)
    (h : ∀ᵐ p ∂ν, ∀ᵐ q ∂ν, D p q ≤ a * E p q +
      b * ((∫⁻ w, E p w ∂ν) + ∫⁻ w, E q w ∂ν)) :
    (∫⁻ p, ∫⁻ q, D p q ∂ν ∂ν) ≤
      (a + b * (m + m)) * (∫⁻ p, ∫⁻ q, E p q ∂ν ∂ν) := by
  let F := fun p => ∫⁻ w, E p w ∂ν
  let I := ∫⁻ p, F p ∂ν
  have hF : Measurable F := hE.lintegral_prod_right'
  have hrow (p) : Measurable (E p) := hE.comp measurable_prodMk_left
  calc
    _ ≤ ∫⁻ p, a * F p + b * (F p * m + I) ∂ν := by
      apply lintegral_mono_ae
      filter_upwards [h] with p hp
      refine (lintegral_mono_ae hp).trans ?_
      change (∫⁻ q, a * E p q + b * (F p + F q) ∂ν) ≤ _
      have hs : Measurable (fun q => F p + F q) := measurable_const.add hF
      rw [lintegral_add_left ((hrow p).const_mul a), lintegral_const_mul a (hrow p),
        lintegral_const_mul b hs, lintegral_add_left measurable_const,
        lintegral_const]
      exact add_le_add le_rfl (mul_le_mul_right (add_le_add (mul_le_mul_right hm _) le_rfl) _)
    _ = a * I + b * (I * m + I * ν univ) := by
      have hs : Measurable (fun p => F p * m + I) := (hF.mul_const m).add measurable_const
      rw [lintegral_add_left (hF.const_mul a), lintegral_const_mul a hF,
        lintegral_const_mul b hs,
        lintegral_add_left (hF.mul_const m), lintegral_mul_const m hF, lintegral_const]
    _ ≤ a * I + b * (I * m + I * m) := by gcongr
    _ = (a + b * (m + m)) * I := by ring

/-- Average first in the intermediate point. No measurable choice of the
sets H as a function of the endpoints is required. -/
private theorem bridge_average {X : Type} [MeasurableSpace X] {μ : Measure X}
    {B H : Set X} {F G : X → ℝ≥0∞} {u v m D : ℝ≥0∞}
    (hF : Measurable F) (hG : Measurable G) (hH : MeasurableSet H) (hsub : H ⊆ B)
    (hm : m ≤ μ H) (hm0 : m ≠ 0) (hmt : m ≠ ⊤) (hu : m * v = u)
    (h : ∀ w ∈ H, D ≤ u * (F w + G w)) :
    D ≤ v * ((∫⁻ w in B, F w ∂μ) + ∫⁻ w in B, G w ∂μ) := by
  apply (ENNReal.mul_le_mul_iff_right hm0 hmt).mp
  calc
    m * D ≤ μ H * D := mul_le_mul_left hm _
    _ = ∫⁻ _w in H, D ∂μ := by rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ w in H, u * (F w + G w) ∂μ := setLIntegral_mono' hH h
    _ ≤ u * ∫⁻ w in B, F w + G w ∂μ := by
      have hs : Measurable (fun w => F w + G w) := hF.add hG
      rw [← lintegral_const_mul u hs]
      exact lintegral_mono_set hsub
    _ = m * (v * ((∫⁻ w in B, F w ∂μ) + ∫⁻ w in B, G w ∂μ)) := by
      rw [lintegral_add_left hF, ← mul_assoc, hu]

private theorem edge_energy {r A s h : ℝ} (hA : 0 < A) (hr : 0 < r)
    (hh : A*r^(-s-1) ≤ h) (x : ℝ) :
    ENNReal.ofReal (x^2) ≤
      ENNReal.ofReal (A⁻¹ * r^(s+1)) * ENNReal.ofReal (x^2 * h) := by
  have he : A⁻¹ * r^(s+1) * (A*r^(-s-1)) = 1 := by
    rw [mul_mul_mul_comm, inv_mul_cancel₀ hA.ne', ← Real.rpow_add hr,
      show s+1+(-s-1) = 0 by ring, Real.rpow_zero, one_mul]
  have hpos : 0 ≤ A⁻¹ * r^(s+1) := by positivity
  rw [← ENNReal.ofReal_mul hpos, mul_left_comm]
  apply ENNReal.ofReal_le_ofReal
  exact le_mul_of_one_le_right (sq_nonneg _) (he.symm.trans_le
    (mul_le_mul_of_nonneg_left hh hpos))

private theorem bridge_triangle (x y z : ℝ) :
    ENNReal.ofReal ((x-y)^2) ≤ ENNReal.ofReal 2 *
      (ENNReal.ofReal ((x-z)^2) + ENNReal.ofReal ((y-z)^2)) := by
  rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), ← ENNReal.ofReal_mul zero_le_two]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (x+y-2*z)])

private theorem bridge_coefficient {A r : ℝ} (hA : 0 < A) (hr : 0 < r) (s : ℝ) :
    ENNReal.ofReal (A*r^s) * ENNReal.ofReal (2*A⁻¹^2*r) =
      ENNReal.ofReal 2 * ENNReal.ofReal (A⁻¹*r^(s+1)) := by
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ A*r^s), ← ENNReal.ofReal_mul zero_le_two,
    Real.rpow_add hr, Real.rpow_one]
  congr 1
  field_simp

private theorem energy_coefficient {A C r : ℝ} (hA : 0 < A) (hC : 0 < C)
    (hr : 0 < r) (s : ℝ) :
    ENNReal.ofReal (A⁻¹*r^(s+1)) + ENNReal.ofReal (2*A⁻¹^2*r) *
        (ENNReal.ofReal (C*r^s) + ENNReal.ofReal (C*r^s)) =
      ENNReal.ofReal ((A⁻¹+4*C*A⁻¹^2)*r^(s+1)) := by
  have hpos : 0 ≤ C*r^s := by positivity
  rw [← ENNReal.ofReal_add hpos hpos,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*A⁻¹^2*r),
    ← ENNReal.ofReal_add (by positivity) (by positivity), Real.rpow_add hr, Real.rpow_one]
  exact congrArg ENNReal.ofReal (by ring)

/-- The integral pair-energy estimate from either a direct heat lower bound
or a large set of intermediate points for every pair in B. -/
theorem pair_energy_bound {d : ℕ} {s C r A : ℝ} {μ : Measure (Point d)} {B : Set (Point d)}
    (hA : 0 < A) (hr : 0 < r) (hB : MeasurableSet B)
    (hm : μ B ≤ ENNReal.ofReal (C*r^s)) (hC : 0 < C)
    (hbridge : ∀ p ∈ B, ∀ q ∈ B, A*r^(-s-1) ≤ heat s (par p q) ∨
      ∃ H : Set (Point d), MeasurableSet H ∧ H ⊆ B ∧ ENNReal.ofReal (A*r^s) ≤ μ H ∧
        ∀ w ∈ H, A*r^(-s-1) ≤ heat s (par p w) ∧ A*r^(-s-1) ≤ heat s (par q w))
    (f : Point d → ℝ) (hf : Measurable f) :
    (∫⁻ p in B, ∫⁻ q in B, ENNReal.ofReal ((f p - f q)^2) ∂μ ∂μ) ≤
      ENNReal.ofReal ((A⁻¹+4*C*A⁻¹^2)*r^(s+1)) *
        (∫⁻ p in B, ∫⁻ q in B, ENNReal.ofReal ((f p - f q)^2 * heat s (par p q)) ∂μ ∂μ) := by
  let E := fun p q => ENNReal.ofReal ((f p - f q)^2 * heat s (par p q))
  have hE : Measurable (Function.uncurry E) :=
    ((((hf.comp measurable_fst).sub (hf.comp measurable_snd)).pow_const (2 : ℕ)).mul
      ((measurable_heat s).comp measurable_uncurry_par)).ennreal_ofReal
  have hrow (p) : Measurable (E p) := hE.comp measurable_prodMk_left
  have : IsFiniteMeasure (μ.restrict B) :=
    isFiniteMeasure_restrict.mpr (hm.trans_lt ENNReal.ofReal_lt_top).ne
  have hmass : μ.restrict B univ ≤ ENNReal.ofReal (C*r^s) := by
    rwa [Measure.restrict_apply_univ]
  rw [← energy_coefficient hA hC hr s]
  apply integrate_pair (E := E) hE hmass
  filter_upwards [ae_restrict_mem hB] with p hp
  filter_upwards [ae_restrict_mem hB] with q hq
  rcases hbridge p hp q hq with hpq | ⟨H,hH,hsub,hlarge,hvia⟩
  · exact (edge_energy hA hr hpq (f p - f q)).trans le_self_add
  · refine le_trans ?_ le_add_self
    refine bridge_average (hrow p) (hrow q) hH hsub hlarge
      (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top
      (bridge_coefficient hA hr s) ?_
    intro w hw
    obtain ⟨hpw,hqw⟩ := hvia w hw
    refine (bridge_triangle (f p) (f q) (f w)).trans ?_
    rw [mul_assoc, mul_add (ENNReal.ofReal (A⁻¹ * r^(s+1)))]
    exact mul_le_mul_right
      (add_le_add (edge_energy hA hr hpw _) (edge_energy hA hr hqw _)) _

end Parabolic
