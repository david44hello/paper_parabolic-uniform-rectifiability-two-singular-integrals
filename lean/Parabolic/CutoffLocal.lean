-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Zeta
public import Parabolic.OuterEnergy
public import Parabolic.CutoffTest

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ : Measure (Point d)} {s C D h R : ℝ} {w χ : Point d → ℝ}

/-- The nonzero set is exactly the open double ball. At the boundary the
linear ramp reaches zero. -/
theorem zetaTent_support_eq_ball (δ : Diff d) (x : Point d) (hh : 0 < h) :
    Function.support (zetaTent δ x h) = ball δ x (2 * h) := by
  ext p
  change max 0 (min 1 (2 - gauge (δ x p) / h)) ≠ 0 ↔ gauge (δ x p) < 2 * h
  constructor
  · intro hp
    by_contra! hle
    have hdiv := (le_div_iff₀ hh).mpr hle
    exact hp (max_eq_left (min_le_of_right_le (sub_nonpos.mpr hdiv)))
  · intro hp
    exact (lt_max_of_lt_right (lt_min zero_lt_one (sub_pos.mpr ((div_lt_iff₀ hh).mpr hp)))).ne'

/-- Enlarging both integration domains can only increase the energy. -/
theorem heatEnergy_mono_set {U V : Set (Point d)} (hsub : U ⊆ V) :
    heatEnergy μ s U w ≤ heatEnergy μ s V w := by
  unfold heatEnergy
  rw [div_eq_mul_inv, div_eq_mul_inv]
  apply mul_le_mul_of_nonneg_right _ zero_le
  refine le_trans ?_ (lintegral_mono_set hsub)
  exact lintegral_mono fun _ => lintegral_mono_set hsub

/-- Multiplication by the squared cutoff is a contraction from the local
second moment to the global L² norm. -/
theorem cutoff_local_l2 {U : Set (Point d)} (hU : MeasurableSet U)
    (hm : Measurable χ) (hw : Measurable w) (hχ : ∀ p, χ p ∈ Icc (0 : ℝ) 1)
    (hsupp : Function.support χ ⊆ U) (hD : 0 < D)
    (hmom : (∫⁻ p in U, ENNReal.ofReal (w p ^ 2) ∂μ) ≤ ENNReal.ofReal D) :
    eLpNorm (fun p => χ p ^ 2 * w p) 2 μ ≤ ENNReal.ofReal (Real.sqrt D) := by
  have hg : Measurable (fun p => χ p ^ 2 * w p) := (hm.pow_const 2).mul hw
  apply ennreal_le_of_sq_le_sq
  rw [eLpNorm_two_sq_eq_lintegral hg.aestronglyMeasurable,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg D), Real.sq_sqrt hD.le]
  refine le_trans ?_ hmom
  rw [← lintegral_indicator hU]
  refine lintegral_mono fun p => ?_
  rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  by_cases hp : p ∈ U
  · rw [indicator_of_mem hp, mul_pow]
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (sq_nonneg _) (pow_le_one₀ (hχ p).1 (hχ p).2))
  · have hz : χ p = 0 := Function.notMem_support.mp fun hn => hp (hsupp hn)
    simp [hz, hp]

private theorem cutoff_moment_real (hμ : μ.Regular) (hw : Continuous w) (hD : 0 < D)
    (hmom : (∫⁻ p in ball par 0 R, ENNReal.ofReal (w p ^ 2) ∂μ) ≤ ENNReal.ofReal D) :
    (∫ p in ball par 0 R, w p ^ 2 ∂μ) ≤ D := by
  have hi : Integrable (fun p => w p ^ 2) (μ.restrict (ball par 0 R)) :=
    ((hw.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall_par 0 R)).mono_set
      (fun p hp => (show gauge (par 0 p) ≤ R from (show gauge (par 0 p) < R from hp).le))
  apply (ENNReal.ofReal_le_ofReal_iff hD.le).mp
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _)]
  exact hmom

private theorem cutoff_local_add_cost {P : ℝ} (hP : 0 ≤ P) (hC : 0 < C)
    (hh : 0 < h) (hD : 0 < D) :
    2 * ENNReal.ofReal (P + C / h * D) +
      ENNReal.ofReal (6 * C / h) * ENNReal.ofReal D =
      ENNReal.ofReal (2 * P + 8 * C / h * D) := by
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 6 * C / h),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- Section 5.3. One constant controls both energy estimates, independently
of the height, its Lipschitz constant, the test Lipschitz constant, and the
moment bound. The squared tent also localizes the L² norm without a loss. -/
theorem cutoff_local (d : ℕ) {s G h : ℝ} (hs : 0 < s) (hG : 0 < G) (hh : 1 ≤ h) :
    ∃ K : ℝ, 0 < K ∧ ∀ μ : Measure (Point d), μ.Regular →
      (∀ p r, 0 < r → μ (ball par p r) ≤ ENNReal.ofReal (G * r ^ s)) →
      ∀ w : Point d → ℝ, Continuous w →
      let χ := zetaTent par (0 : Point d) h
      let g := fun p => χ p ^ 2 * w p
      ∀ F L : ℝ, 0 < F → 0 < L →
      (∀ p q, |w p - w q| ≤ F * gauge (par p q)) →
      (∀ p q, |g p - g q| ≤ L * gauge (par p q)) →
      ∀ D : ℝ, 0 < D →
      (∫⁻ p in ball par 0 (32 * h), ENNReal.ofReal (w p ^ 2) ∂μ) ≤ ENNReal.ofReal D →
      heatEnergy μ s (ball par 0 h) w ≤
        ENNReal.ofReal (|outerPair μ s g w (16 * h)| + K * D) ∧
      heatEnergy μ s univ g ≤
        ENNReal.ofReal (2 * |outerPair μ s g w (16 * h)| + K * D) ∧
      eLpNorm g 2 μ ≤ ENNReal.ofReal (Real.sqrt D) := by
  have hh' := zero_lt_one.trans_le hh
  obtain ⟨C, hC, hcut⟩ := height_cutoff_energy d hs hG
  refine ⟨8 * C / h, by positivity, ?_⟩
  intro μ hμ hgrowth w hw χ g F L hF hL hwLip hgLip D hD hmom
  have hχ : Continuous χ := continuous_zetaTent par_homogeneous 0 h
  have hχb : ∀ p, χ p ∈ Icc (0 : ℝ) 1 := zetaTent_bounds par 0 h
  have hsupp : Function.support χ ⊆ ball par 0 (2 * h) :=
    (zetaTent_support_eq_ball par 0 hh').subset
  have hg : Continuous g := (hχ.pow 2).mul hw
  have hcost := hcut μ hgrowth h hh' χ hχb
    (zetaTent_lip par_triangle gauge_par_comm 0 hh')
  have hsub {a b : ℝ} (hab : a ≤ b) : ball par (0 : Point d) a ⊆ ball par 0 b :=
    fun p hp => (show gauge (par 0 p) < a from hp).trans_le hab
  have hY : heatEnergy μ s (ball par 0 (4 * h)) (fun p => χ p * w p) ≤
      ENNReal.ofReal (|outerPair μ s g w (16 * h)| + C / h * D) := by
    have hi := heat_pair_integrable hs hG hμ hgrowth
      (by positivity : 0 < 2 * (16 * h)) hw hg hF hL hwLip hgLip
    have houter := outer_energy (s := s) (r := 4 * h) (b := 16 * h)
      hμ hw hχ (div_pos hC hh') hcost (by positivity) (by linarith) hi
    rw [show 2 * (16 * h) = 32 * h by ring] at houter
    exact houter.trans (ENNReal.ofReal_le_ofReal (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (cutoff_moment_real hμ hw hD hmom) (by positivity))))
  refine ⟨?_, ?_, ?_⟩
  · have he : w =ᵐ[μ.restrict (ball par 0 h)] fun p => χ p * w p := by
      filter_upwards [ae_restrict_mem (measurable_ball _ _)] with p hp
      have he' : χ p = 1 := zetaTent_eq_one hh' hp
      rw [he', one_mul]
    rw [heatEnergy_congr he]
    refine (heatEnergy_mono_set (hsub (by linarith : h ≤ 4 * h))).trans (hY.trans ?_)
    apply ENNReal.ofReal_le_ofReal
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (by linarith) hh'.le) hD.le)
  · have hsmall : (∫⁻ p in ball par 0 (4 * h), ENNReal.ofReal (w p ^ 2) ∂μ) ≤
        ENNReal.ofReal D :=
      (lintegral_mono_set (hsub (by linarith : 4 * h ≤ 32 * h))).trans hmom
    refine (cutoff_test_energy hμ hh' hχ.measurable hχb hsupp hcost hw.measurable).trans ?_
    exact (add_le_add (mul_le_mul_of_nonneg_left hY zero_le)
      (mul_le_mul_of_nonneg_left hsmall zero_le)).trans_eq
        (cutoff_local_add_cost (abs_nonneg _) hC hh' hD)
  · exact cutoff_local_l2 (measurable_ball _ _) hχ.measurable hw.measurable hχb
      (hsupp.trans (hsub (by linarith : 2 * h ≤ 32 * h))) hD hmom

end Parabolic
