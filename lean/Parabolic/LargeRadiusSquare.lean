-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.BetaControl
public import Parabolic.Net

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d k : ℕ} {s C D W A R u : ℝ}

private theorem lintegral_radius_power (hs : 0 < s) (hR : 0 < R) :
    (∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (r ^ (s - 1))) = ENNReal.ofReal (R ^ s / s) := by
  have hi : IntegrableOn (fun r : ℝ => r ^ (s - 1)) (Ioo 0 R) :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hR).mpr (by linarith)
  have hn : ∀ᵐ r ∂volume.restrict (Ioo (0 : ℝ) R), 0 ≤ r ^ (s - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    exact Real.rpow_nonneg hr.1.le _
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hR.le, integral_rpow (Or.inl (by linarith)),
    sub_add_cancel, Real.zero_rpow hs.ne', sub_zero]

/-- Above u use 1/r ≤ r^(s-1)/u^s. This estimate works also for 0 < s < 1
and requires no measurability of the function being bounded. -/
private theorem split_radius_integral (hs : 0 < s) (hA : 0 < A) (hu : 0 < u) (hR : 0 < R)
    {f : ℝ → ℝ≥0∞} (hf : ∀ r : ℝ, 0 < r → f r ≤ ENNReal.ofReal A) :
    (∫⁻ r in Ioo (0 : ℝ) R, f r / ENNReal.ofReal r) ≤
      (∫⁻ r in Ioo (0 : ℝ) u, f r / ENNReal.ofReal r) +
        ENNReal.ofReal (A / u ^ s * (R ^ s / s)) := by
  have hsub : Ioo (0 : ℝ) R ⊆ Ioo 0 u ∪ Ico u R := by
    intro r hr
    rcases lt_or_ge r u with h | h
    · exact Or.inl ⟨hr.1, h⟩
    · exact Or.inr ⟨h, hr.2⟩
  refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans
    (add_le_add le_rfl ?_))
  calc
    _ ≤ ∫⁻ r in Ico u R, ENNReal.ofReal (A / u ^ s) * ENNReal.ofReal (r ^ (s - 1)) := by
      refine setLIntegral_mono' measurableSet_Ico fun r hr => ?_
      have hr₀ := hu.trans_le hr.1
      refine le_trans (b := ENNReal.ofReal A / ENNReal.ofReal r) ?_ ?_
      · simp only [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_right (hf r hr₀) zero_le
      rw [← ENNReal.ofReal_div_of_pos hr₀, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.rpow_sub_one hr₀.ne', ← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ hr₀.le
      exact (div_mul_cancel₀ A (Real.rpow_pos_of_pos hu s).ne').symm.trans_le
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu.le hr.1 hs.le) (by positivity))
    _ ≤ ∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal (A / u ^ s) * ENNReal.ofReal (r ^ (s - 1)) :=
      lintegral_mono_set (fun _ hr => ⟨hu.trans_le hr.1, hr.2⟩)
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_radius_power hs hR,
        ← ENNReal.ofReal_mul (by positivity)]

private theorem lintegral_net_le (μ : Measure (Point d)) (J : Finset (Point d))
    (u : ℝ) (F : Point d → ℝ≥0∞) :
    (∫⁻ q in ⋃ y ∈ J, ball par y u, F q ∂μ) ≤ ∑ y ∈ J, ∫⁻ q in ball par y u, F q ∂μ := by
  classical
  induction J using Finset.induction_on with
  | empty => simp
  | @insert y J hy ih =>
    rw [Finset.sum_insert hy, Finset.set_biUnion_insert]
    exact (lintegral_union_le _ _ _).trans (add_le_add le_rfl ih)

/-- For fixed L the support fits in uniformly many u-balls whenever
it lies in a concentric closed ball of radius L*u. -/
private theorem support_cover_bound (d : ℕ) {L : ℝ} (hL : 0 < L) :
    ∃ N : ℕ, ∀ μ : Measure (Point d), ∀ p ∈ μ.support, ∀ u : ℝ, 0 < u →
      (∀ q ∈ μ.support, gauge (par p q) ≤ L * u) →
      ∀ (F : Point d → ℝ≥0∞) (B : ℝ≥0∞), (∀ y ∈ μ.support, (∫⁻ q in ball par y u, F q ∂μ) ≤ B) →
      ∀ E : Set (Point d), (∫⁻ q in E, F q ∂μ) ≤ N * B := by
  obtain ⟨N, hN⟩ := par_homogeneous.packing_bound (d := d) gauge_par_comm hL
  refine ⟨N, ?_⟩
  intro μ p hp u hu hdiam F B hlocal E
  obtain ⟨J, _, hJ, hsep, hcov⟩ := par_homogeneous.exists_separated_net gauge_par_comm hp
    (mul_pos hL hu) hu
  have hcard := hN p u hu J (fun _ hy => (hJ hy).2) hsep
  have hcover : E ≤ᵐ[μ] ⋃ y ∈ J, ball par y u := by
    filter_upwards [Measure.support_mem_ae (μ := μ)] with q hq
    intro _
    obtain ⟨y, hy, hqy⟩ := hcov q ⟨hq, hdiam q hq⟩
    exact mem_iUnion₂.mpr ⟨y, hy, hqy⟩
  refine (lintegral_mono_set' hcover).trans ((lintegral_net_le μ J u F).trans ?_)
  calc
    _ ≤ ∑ _y ∈ J, B := Finset.sum_le_sum fun y hy => hlocal y (hJ hy).1
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) zero_le

/-- For a finite diameter T = L*u, the total mass cancels the scale u
in the tail estimate. -/
private theorem radius_tail_cost {G L : ℝ} (hs : 0 < s) (hA : 0 < A)
    (hL : 0 < L) (hu : 0 < u) (hR : 0 < R) :
    ENNReal.ofReal (A / u ^ s * (R ^ s / s)) * ENNReal.ofReal (G * (L * u) ^ s) =
      ENNReal.ofReal ((A / s * (G * L ^ s)) * R ^ s) := by
  rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow hL.le hu.le]
  have hp := Real.rpow_pos_of_pos hu s
  congr 1
  field_simp

/-- A uniform pointwise bound lets us extend the packing estimate beyond
the small-radius regime. The spatial integrand need not be measurable. -/
private theorem packing_from_small_radii (d : ℕ) (hs : 0 < s) (hC : 0 < C)
    (hD : 0 < D) (hW : 0 < W) (hA : 0 < A) :
    ∃ K : ℝ, 0 < K ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      ∀ g : Point d → ℝ → ℝ≥0∞, (∀ q ∈ μ.support, ∀ r : ℝ, 0 < r → g q r ≤ ENNReal.ofReal A) →
      (∀ p ∈ μ.support, ∀ R : ℝ, 0 < R → Below par μ (D * R) →
        (∫⁻ q in ball par p R, (∫⁻ r in Ioo (0 : ℝ) R, g q r / ENNReal.ofReal r) ∂μ) ≤
          ENNReal.ofReal (W * R ^ s)) → Packing par μ s g K := by
  let L := D + 1
  have hL : 0 < L := by unfold L; positivity
  obtain ⟨N, hnet⟩ := support_cover_bound d hL
  obtain ⟨G, hG, hmass⟩ := (par_homogeneous (d := d)).total_bound hs.le hC
  let H := A / s * (G * L ^ s)
  have hH : 0 < H := by unfold H; positivity
  refine ⟨max W (N * W + H), hW.trans_le (le_max_left _ _), ?_⟩
  intro μ hμ g hg hsmall p hp R hR
  by_cases hbelow : Below par μ (D * R)
  · exact (hsmall p hp R hR hbelow).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hR.le _)))
  rcases diameter_cases hμ.diameter with hall | ⟨T, hT, hlt, hdiam⟩
  · exact (hbelow (hall _)).elim
  let u := T / L
  have hu : 0 < u := div_pos hT hL
  have he : L * u = T := mul_div_cancel₀ _ hL.ne'
  have hDu : D * u < T := by unfold L at he; linarith only [he, hu]
  have huR : u ≤ R := by
    by_contra! h
    exact hbelow (hlt _ ((mul_lt_mul_of_pos_left h hD).trans hDu))
  let F (t : ℝ) (q : Point d) := ∫⁻ r in Ioo (0 : ℝ) t, g q r / ENNReal.ofReal r
  let E := ball par p R
  have hlow : (∫⁻ q in E, F u q ∂μ) ≤ ENNReal.ofReal (N * W * R ^ s) := by
    have hc : ∀ q ∈ μ.support, gauge (par p q) ≤ L * u := by
      rw [he]
      exact hdiam p hp
    refine (hnet μ p hp u hu hc (F u) (ENNReal.ofReal (W * u ^ s))
      (fun y hy => hsmall y hy u hu (hlt _ hDu)) E).trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N), ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu.le huR hs.le) (by positivity))
  let B := ENNReal.ofReal (A / u ^ s * (R ^ s / s))
  have hhigh : B * μ E ≤ ENNReal.ofReal (H * R ^ s) := by
    have hm : μ E ≤ ENNReal.ofReal (G * (L * u) ^ s) := by
      rw [he]
      exact (measure_mono (subset_univ E)).trans
        (hmass μ hμ T hT (hlt _ (half_lt_self hT)) hdiam)
    exact (mul_le_mul_of_nonneg_left hm zero_le).trans_eq
      (radius_tail_cost hs hA hL hu hR)
  calc
    _ ≤ ∫⁻ q in E, F u q + B ∂μ := by
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_of_ae (Measure.support_mem_ae (μ := μ))] with q hq
      exact split_radius_integral hs hA hu hR (hg q hq)
    _ = (∫⁻ q in E, F u q ∂μ) + B * μ E := by
      rw [lintegral_add_right _ measurable_const, setLIntegral_const]
    _ ≤ ENNReal.ofReal (N * W * R ^ s) + ENNReal.ofReal (H * R ^ s) := add_le_add hlow hhigh
    _ ≤ _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg hR.le _))

/-- Small-radius control of beta squares implies the square estimate at
every radius, uniformly over finite and infinite support diameters. -/
theorem large_radius_square (hk : k ≤ d) (hs : 0 < s) (hC : 0 < C)
    (hD : 0 < D) (hW : 0 < W) :
    ∃ K : ℝ, 0 < K ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      (∀ p ∈ μ.support, ∀ R : ℝ, 0 < R → Below par μ (D * R) →
        (∫⁻ q in ball par p R,
          (∫⁻ r in Ioo (0 : ℝ) R, betaSq par μ s k q r / ENNReal.ofReal r) ∂μ) ≤
            ENNReal.ofReal (W * R ^ s)) → Square par μ s k K := by
  obtain ⟨A, hA, hβ⟩ := betaSq_uniform hk hs hC
  obtain ⟨K, hK, hpack⟩ := packing_from_small_radii d hs hC hD hW hA
  exact ⟨K, hK, fun μ hμ => hpack μ hμ (betaSq par μ s k) (hβ μ hμ)⟩

end Parabolic
