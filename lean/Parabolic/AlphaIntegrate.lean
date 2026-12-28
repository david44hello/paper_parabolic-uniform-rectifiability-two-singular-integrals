-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.AlphaRadius
public import Parabolic.Sharp

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d k : ℕ} {μ : Measure (Point d)} {s L A B C R u : ℝ}

namespace AlphaIntegrate

/-- Taking an infimum over nearby centers makes the strict sublevel sets
open, even for a coefficient with no known measurability. -/
private def nearby (u : ℝ) (f : Point d → ℝ≥0∞) (q : Point d) : ℝ≥0∞ :=
  ⨅ y : Point d, ⨅ (_ : gauge (par y q) < u), f y

private theorem measurable_nearby (u : ℝ) (f : Point d → ℝ≥0∞) :
    Measurable (nearby u f) := by
  apply measurable_of_Iio
  intro a
  have he : nearby u f ⁻¹' Iio a = ⋃ y : Point d, ⋃ (_ : f y < a), ball par y u := by
    ext q
    simp only [mem_preimage, mem_Iio, nearby, iInf_lt_iff, mem_iUnion]
    constructor
    · rintro ⟨y, hy, ha⟩
      exact ⟨y, ha, hy⟩
    · rintro ⟨y, ha, hy⟩
      exact ⟨y, hy, ha⟩
  rw [he]
  apply IsOpen.measurableSet
  exact isOpen_iUnion fun y => isOpen_iUnion fun _ =>
    isOpen_Iio.preimage (continuous_gauge.comp (continuous_const.sub continuous_id))

private theorem nearby_le (hu : 0 < u) (f : Point d → ℝ≥0∞) (q : Point d) :
    nearby u f q ≤ f q :=
  iInf_le_of_le q (iInf_le _ (by simpa [par] using hu : gauge (par q q) < u))

/-- The slack in the aperture 100 permits moving the comparison center
by the full dyadic radius before taking the infimum. -/
private theorem alpha_sq_le_nearby (μ : Measure (Point d)) (k : ℕ) (hs : 0 < s)
    (hL : 0 < L) (hu : 0 < u) (q : Point d) {r : ℝ} (hr : r ∈ Ioc (u / (2 * L)) (u / L)) :
    (alphaError μ k s q r L) ^ 2 ≤ ENNReal.ofReal (((2 * L) ^ (s + 1)) ^ 2) *
      nearby u (fun y => (alphaError μ k s y u 100) ^ 2) q := by
  have hp : 0 < ((2 * L) ^ (s + 1)) ^ 2 := by positivity
  have hr₀ := (show 0 < u / (2 * L) by positivity).trans hr.1
  have hratio : u ≤ 2 * L * r := by
    rw [mul_comm (2 * L)]
    exact ((div_lt_iff₀ (by positivity : 0 < 2 * L)).mp hr.1).le
  have hrL := (le_div_iff₀ hL).mp hr.2
  unfold nearby
  simp_rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top]
  refine le_iInf fun y => le_iInf fun hy => ?_
  rw [ENNReal.ofReal_pow (by positivity : 0 ≤ (2 * L) ^ (s + 1)), ← mul_pow]
  exact pow_le_pow_left₀ bot_le (alphaError_include μ k hs hr₀ hu hL (by norm_num)
    (by positivity) hratio (by linarith)) 2

private abbrev Levels (R : ℝ) := {i : ℤ // dyadicRadius i ≤ R}

private theorem radius_cover (hL : 0 < L) (R : ℝ) :
    Ioo (0 : ℝ) R ⊆ Ioc (R / (2 * L)) R ∪
      ⋃ i : Levels R, Ioc (dyadicRadius i.val / (2 * L)) (dyadicRadius i.val / L) := by
  intro r hr
  rcases lt_or_ge (R / (2 * L)) r with h | h
  · exact Or.inl ⟨h, hr.2.le⟩
  have hp := mul_pos hr.1 hL
  obtain ⟨_, i, _, h₁, h₂, _⟩ := exists_dyadic_endpoints hp (lt_add_one _)
  have hR := (le_div_iff₀ (by positivity : 0 < 2 * L)).mp h
  have hi : dyadicRadius i ≤ R := by linarith
  refine Or.inr (mem_iUnion.mpr ⟨⟨i, hi⟩, ?_, (le_div_iff₀ hL).mpr h₁⟩)
  exact (div_lt_iff₀ (by positivity : 0 < 2 * L)).mpr (by dsimp; linarith)

/-- A constant bound on a radius interval suffices for the lower integral. -/
private theorem interval_bound {l u Q : ℝ} (hl : 0 < l) (hu : u = Q * l)
    {F : ℝ → ℝ≥0∞} {D : ℝ≥0∞} (h : ∀ r ∈ Ioc l u, F r ≤ D) :
    (∫⁻ r in Ioc l u, F r * ENNReal.ofReal (r⁻¹)) ≤ D * ENNReal.ofReal Q := by
  calc
    _ ≤ ∫⁻ _r in Ioc l u, D * ENNReal.ofReal (l⁻¹) := by
      refine setLIntegral_mono' measurableSet_Ioc fun r hr => ?_
      exact mul_le_mul' (h r hr) (ENNReal.ofReal_le_ofReal (inv_anti₀ hl hr.1.le))
    _ ≤ D * ENNReal.ofReal (l⁻¹) * ENNReal.ofReal u := by
      rw [setLIntegral_const, Real.volume_Ioc]
      exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (sub_le_self _ hl.le)) zero_le
    _ = D * ENNReal.ofReal Q := by
      rw [mul_assoc, ← ENNReal.ofReal_mul (inv_pos.mpr hl).le, hu, mul_comm Q l,
        inv_mul_cancel_left₀ hl.ne']

private theorem nearby_tsum_le (ν : Measure (Point d)) (f : ℤ → Point d → ℝ≥0∞)
    {D : ℝ≥0∞} (h : ∀ I : Finset ℤ, (∀ i ∈ I, dyadicRadius i ≤ R) →
      (∑ i ∈ I, ∫⁻ q, f i q ∂ν) ≤ D) :
    (∫⁻ q, ∑' i : Levels R, nearby (dyadicRadius i.val) (f i.val) q ∂ν) ≤ D := by
  have hm (i : Levels R) : AEMeasurable (nearby (dyadicRadius i.val) (f i.val)) ν :=
    (measurable_nearby _ _).aemeasurable
  rw [lintegral_tsum hm, tsum_eq_iSup_sum]
  refine iSup_le fun I => ?_
  let e : Levels R ↪ ℤ := ⟨Subtype.val, Subtype.val_injective⟩
  have hi : ∀ i ∈ I.map e, dyadicRadius i ≤ R := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact j.property
  have hb := h (I.map e) hi
  rw [Finset.sum_map] at hb
  exact (Finset.sum_le_sum fun i _ =>
    lintegral_mono (μ := ν) (nearby_le (dyadic_pos i.val) (f i.val))).trans hb

private def level (μ : Measure (Point d)) (k : ℕ) (s : ℝ) (i : ℤ) (q : Point d) : ℝ≥0∞ :=
  (alphaError μ k s q (dyadicRadius i) 100) ^ 2

/-- The top interval uses the uniform bound. Each smaller interval uses one
measurable infimum at the corresponding dyadic level. -/
private theorem pointwise (hs : 0 < s) (hL : 0 < L) (hB : 0 < B) (hR : 0 < R)
    (q : Point d) (hb : ∀ r : ℝ, 0 < r → alphaError μ k s q r L ≤ ENNReal.ofReal B) :
    (∫⁻ r in Ioo (0 : ℝ) R, (alphaError μ k s q r L) ^ 2 * ENNReal.ofReal (r⁻¹)) ≤
      ENNReal.ofReal (B ^ 2 * (2 * L)) + ENNReal.ofReal (((2 * L) ^ (s + 1)) ^ 2 * 2) *
        ∑' i : Levels R, nearby (dyadicRadius i.val) (level μ k s i.val) q := by
  let F := fun r => (alphaError μ k s q r L) ^ 2
  let U (i : Levels R) := Ioc (dyadicRadius i.val / (2 * L)) (dyadicRadius i.val / L)
  refine (lintegral_mono_set (radius_cover hL R)).trans
    ((lintegral_union_le _ _ _).trans (add_le_add ?_ ?_))
  · have hl : 0 < R / (2 * L) := by positivity
    rw [ENNReal.ofReal_mul (sq_nonneg B)]
    refine interval_bound (F := F) hl (by field_simp) ?_
    intro r hr
    rw [ENNReal.ofReal_pow hB.le]
    exact pow_le_pow_left₀ bot_le (hb r (hl.trans hr.1)) 2
  · rw [← ENNReal.tsum_mul_left]
    refine (lintegral_iUnion_le U _).trans (tsum_le_tsum fun i => ?_)
    have hu := dyadic_pos i.val
    have he : dyadicRadius i.val / L = 2 * (dyadicRadius i.val / (2 * L)) := by
      field_simp
    refine (interval_bound (F := F) (by positivity : 0 < dyadicRadius i.val / (2 * L)) he
      (fun _ hr => alpha_sq_le_nearby μ k hs hL hu q hr)).trans_eq ?_
    rw [ENNReal.ofReal_mul (sq_nonneg _)]
    exact mul_right_comm _ _ _

end AlphaIntegrate

open AlphaIntegrate

/-- Pass from uniform finite dyadic sums at aperture 100 to the integral
over all radii at aperture L. The discrete coefficients themselves need
no measurability hypothesis. -/
theorem alpha_integrate (d k : ℕ) (hs : 0 < s) (hL : 1 ≤ L)
    (hA : 0 ≤ A) (hB : 0 < B) (hC : 0 < C) :
    ∃ T : ℝ, 0 < T ∧ ∀ (μ : Measure (Point d)) (x : Point d) (R : ℝ), 0 < R →
      (∀ I : Finset ℤ, (∀ i ∈ I, dyadicRadius i ≤ R) →
        (∑ i ∈ I, ∫⁻ q in ball par x R, (alphaError μ k s q (dyadicRadius i) 100) ^ 2 ∂μ) ≤
          ENNReal.ofReal (A * R ^ s)) →
      (∀ q ∈ μ.support, ∀ r : ℝ, 0 < r → alphaError μ k s q r L ≤ ENNReal.ofReal B) →
      μ (ball par x R) ≤ ENNReal.ofReal (C * R ^ s) →
      (∫⁻ q in ball par x R, ∫⁻ r in Ioo (0 : ℝ) R,
        (alphaError μ k s q r L) ^ 2 * ENNReal.ofReal (r⁻¹) ∂volume ∂μ) ≤
          ENNReal.ofReal (T * R ^ s) := by
  have hL₀ := zero_lt_one.trans_le hL
  let V := B ^ 2 * (2 * L)
  let W := ((2 * L) ^ (s + 1)) ^ 2 * 2
  have hV : 0 < V := by unfold V; positivity
  have hW : 0 < W := by unfold W; positivity
  refine ⟨V * C + W * A, by positivity, ?_⟩
  intro μ x R hR hsum hb hmass
  let S := ball par x R
  let f (q : Point d) := ∑' i : Levels R, nearby (dyadicRadius i.val) (level μ k s i.val) q
  have hf : (∫⁻ q in S, f q ∂μ) ≤ ENNReal.ofReal (A * R ^ s) :=
    nearby_tsum_le (R := R) (μ.restrict S) (level μ k s) hsum
  calc
    _ ≤ ∫⁻ q in S, ENNReal.ofReal V + ENNReal.ofReal W * f q ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_of_ae (Measure.support_mem_ae (μ := μ))] with q hq
      exact pointwise hs hL₀ hB hR q (hb q hq)
    _ = ENNReal.ofReal V * μ S + ENNReal.ofReal W * (∫⁻ q in S, f q ∂μ) := by
      rw [lintegral_add_left measurable_const, setLIntegral_const,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ENNReal.ofReal V * ENNReal.ofReal (C * R ^ s) +
        ENNReal.ofReal W * ENNReal.ofReal (A * R ^ s) :=
      add_le_add (mul_le_mul_of_nonneg_left hmass zero_le) (mul_le_mul_of_nonneg_left hf zero_le)
    _ = _ := by
      rw [← ENNReal.ofReal_mul hV.le, ← ENNReal.ofReal_mul hW.le,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring

end Parabolic
