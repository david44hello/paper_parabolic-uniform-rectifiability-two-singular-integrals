-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Growth
public import Parabolic.Radial

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d : ℕ} {δ : Diff d} {μ : Measure (Point d)} {K f g : Point d → ℝ}
  {s A B D L γ R : ℝ} {x p : Point d}

/-- The summable contribution from the Hölder difference over the doubled ball. -/
def wbpError (γ A B s : ℝ) : ℝ :=
  B * (3 : ℝ)^γ * 2^s * A * 2^s * (1 - (1/2 : ℝ)^γ)⁻¹

theorem wbpError_pos (hγ : 0 < γ) (hA : 0 < A) (hB : 0 < B) (s : ℝ) :
    0 < wbpError γ A B s := by
  have h : (0 : ℝ) < 1 - (1/2 : ℝ)^γ :=
    sub_pos.mpr (Real.rpow_lt_one (by norm_num) (by norm_num) hγ)
  unfold wbpError
  positivity

private theorem ball_meas (hδ : Homogeneous δ) (x : Point d) (R : ℝ) :
    MeasurableSet (ball δ x R) :=
  measurableSet_Iio.preimage (measurable_gauge.comp
    (hδ.continuous.measurable.comp measurable_prodMk_left))

/-- Subtracting f(p) removes the singularity even when the gauge difference
vanishes away from the diagonal. The estimate uses no bound for K at zero. -/
theorem Homogeneous.wbp_increment (hδ : Homogeneous δ)
    (hsym : ∀ p q, gauge (δ p q) = gauge (δ q p))
    (tri : ∀ p q z, gauge (δ p z) ≤ gauge (δ p q) + gauge (δ q z))
    (hs : 0 < s) (hA : 0 < A) (hB : 0 < B) (hγ : 0 < γ)
    (hgrowth : ∀ y r, 0 < r → μ (ball δ y r) ≤ ENNReal.ofReal (A * r^s))
    (hsize : ∀ z, z ≠ 0 → |K z| ≤ B * gauge z ^ (-s))
    (hR : 0 < R) (hp : p ∈ ball δ x R) (hps : p ∈ μ.support)
    (hholder : ∀ u ∈ μ.support, ∀ v ∈ μ.support, |f u - f v| ≤ (gauge (δ u v) / R)^γ) :
    |∫ q in ball δ x (2 * R), K (δ p q) * (f q - f p) ∂μ| ≤ wbpError γ A B s := by
  let T := ball δ x (2 * R) ∩ μ.support
  let F := T.indicator (fun q => K (δ p q) * (f q - f p))
  have hm : Measurable (fun q => gauge (δ p q)) :=
    measurable_gauge.comp (hδ.continuous.measurable.comp measurable_prodMk_left)
  have hsup (q) (hq : F q ≠ 0) : 0 < gauge (δ p q) ∧ gauge (δ p q) ≤ 3 * R := by
    have hqT : q ∈ T := by
      by_contra hn
      exact hq (indicator_of_notMem hn _)
    constructor
    · by_contra hn
      have he : gauge (δ p q) = 0 := le_antisymm (le_of_not_gt hn) (Real.sqrt_nonneg _)
      have h := hholder p hps q hqT.2
      rw [he, zero_div, Real.zero_rpow hγ.ne', abs_nonpos_iff, sub_eq_zero] at h
      exact hq (by simp [F,h])
    · refine (tri p x q).trans ?_
      rw [hsym p x]
      change gauge (δ x p) < R at hp
      linarith [show gauge (δ x q) < 2 * R from hqT.1]
  have hest (q) (hpos : 0 < gauge (δ p q)) (_ : gauge (δ p q) ≤ 3 * R) :
      |F q| ≤ B * (3:ℝ)^γ * (gauge (δ p q) / (3 * R))^γ * gauge (δ p q)^(-s) := by
    by_cases hq : q ∈ T
    · have hn : δ p q ≠ 0 := by
        intro he
        simp [he,gauge] at hpos
      have he : (gauge (δ p q) / R)^γ =
          (3:ℝ)^γ * (gauge (δ p q) / (3 * R))^γ := by
        rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 3) (by positivity)]
        congr 1
        field_simp
      unfold F
      rw [indicator_of_mem hq, abs_mul, abs_sub_comm]
      refine (mul_le_mul (hsize _ hn) (hholder p hps q hq.2) (abs_nonneg _) (by positivity)).trans ?_
      rw [he]
      exact le_of_eq (by ring)
    · unfold F
      rw [indicator_of_notMem hq, abs_zero]
      positivity
  have hb : (∫⁻ q, ‖F q‖ₑ ∂μ) ≤ ENNReal.ofReal (wbpError γ A B s) :=
    near_integral hs (show 0 < 3 * R by positivity) hA
      (show 0 < B * (3:ℝ)^γ by positivity) hγ hm (hgrowth p) hsup hest
  have ht : μ.restrict T = μ.restrict (ball δ x (2*R)) := by
    unfold T
    rw [← Measure.restrict_restrict (ball_meas hδ x (2*R)),
      Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ y ∂μ, y ∈ μ.support from Measure.support_mem_ae)]
  have hT : MeasurableSet T := (ball_meas hδ x (2*R)).inter Measure.isClosed_support.measurableSet
  rw [← ht, ← integral_indicator hT]
  apply (ENNReal.ofReal_le_ofReal_iff (wbpError_pos hγ hA hB s).le).mp
  rw [← Real.eNorm_eq_ofReal_abs]
  exact (eNorm_integral_le_lintegral_eNorm F).trans hb

/-- Both integrations in the local test are genuine integrals on finite balls. -/
theorem Homogeneous.local_test_integrable (hδ : Homogeneous δ)
    (hK : Measurable K) (hD : ∀ z, |K z| ≤ D)
    {S T : Set (Point d)} (hS : μ S < ⊤) (hT : μ T < ⊤) :
    (∀ p, IntegrableOn (fun q => K (δ p q)) T μ) ∧
    IntegrableOn (fun p => |∫ q in T, K (δ p q) ∂μ|) S μ := by
  have : IsFiniteMeasure (μ.restrict T) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hm := hK.comp hδ.continuous.measurable
  constructor
  · intro p
    exact IntegrableOn.of_bound hT (hm.comp measurable_prodMk_left).aestronglyMeasurable D
      (Eventually.of_forall fun q => hD _)
  · have ht : StronglyMeasurable (fun p => ∫ q in T, K (δ p q) ∂μ) :=
      hm.stronglyMeasurable.integral_prod_right'
    apply IntegrableOn.of_bound hS ht.measurable.abs.aestronglyMeasurable (D * μ.real T)
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_abs, ← Real.norm_eq_abs]
    exact norm_setIntegral_le_of_norm_le_const hT (fun _ _ => hD _)

/-- Weak boundedness at one ball. The local test is only needed at this ball.
The global bound D justifies the integrals and does not enter the estimate. -/
theorem Homogeneous.wbp_pairing (hδ : Homogeneous δ)
    (hsym : ∀ p q, gauge (δ p q) = gauge (δ q p))
    (tri : ∀ p q z, gauge (δ p z) ≤ gauge (δ p q) + gauge (δ q z))
    (hs : 0 < s) (hA : 0 < A) (hB : 0 < B) (hγ : 0 < γ)
    (hgrowth : ∀ y r, 0 < r → μ (ball δ y r) ≤ ENNReal.ofReal (A * r^s))
    (hK : Measurable K) (hD : ∀ z, |K z| ≤ D)
    (hsize : ∀ z, z ≠ 0 → |K z| ≤ B * gauge z ^ (-s))
    (hR : 0 < R)
    (htest : (∫ p in ball δ x R, |∫ q in ball δ x (2 * R), K (δ p q) ∂μ| ∂μ) ≤
      L * μ.real (ball δ x R))
    (hf : Measurable f) (hg : Measurable g)
    (hsf : Function.support f ⊆ ball δ x R) (hsg : Function.support g ⊆ ball δ x R)
    (hbf : ∀ p, |f p| ≤ 1) (hbg : ∀ p, |g p| ≤ 1)
    (hholder : ∀ p ∈ μ.support, ∀ q ∈ μ.support, |f p - f q| ≤ (gauge (δ p q) / R)^γ) :
    (∀ p, Integrable (fun q => K (δ p q) * f q) μ) ∧
    Integrable (fun p => g p * ∫ q, K (δ p q) * f q ∂μ) μ ∧
    |∫ p, g p * (∫ q, K (δ p q) * f q ∂μ) ∂μ| ≤
      (L + wbpError γ A B s) * μ.real (ball δ x R) := by
  let S := ball δ x R
  let T := ball δ x (2 * R)
  have hS : μ S < ⊤ := (hgrowth x R hR).trans_lt ENNReal.ofReal_lt_top
  have hT : μ T < ⊤ := (hgrowth x _ (mul_pos zero_lt_two hR)).trans_lt ENNReal.ofReal_lt_top
  have hST : S ⊆ T := fun q hq => lt_trans (show gauge (δ x q) < R from hq) (by linarith)
  have : IsFiniteMeasure (μ.restrict T) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  obtain ⟨hrow,habs⟩ := hδ.local_test_integrable hK hD hS hT
  have hfi : Integrable f μ :=
    (integrableOn_iff_integrable_of_support_subset hsf).mp
      (IntegrableOn.of_bound hS hf.aestronglyMeasurable 1 (Eventually.of_forall hbf))
  have hi (p : Point d) : Integrable (fun q => K (δ p q) * f q) μ :=
    hfi.bdd_mul ((hK.comp hδ.continuous.measurable).comp
      measurable_prodMk_left).aestronglyMeasurable (Eventually.of_forall fun q => hD _)
  let U := fun p => ∫ q, K (δ p q) * f q ∂μ
  let V := fun p => ∫ q in T, K (δ p q) ∂μ
  have he (p : Point d) : U p = ∫ q in T, K (δ p q) * f q ∂μ := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro q hq
    have hz : f q = 0 := by_contra fun hn => hq (hST (hsf hn))
    rw [hz, mul_zero]
  have hm : StronglyMeasurable U := by
    have hprod : Measurable (fun z : Point d × Point d => K (δ z.1 z.2) * f z.2) :=
      (hK.comp hδ.continuous.measurable).mul (hf.comp measurable_snd)
    rw [show U = (fun p => ∫ q in T, K (δ p q) * f q ∂μ) from funext he]
    exact hprod.stronglyMeasurable.integral_prod_right'
  have herr (p) (hp : p ∈ S) (hps : p ∈ μ.support) : |U p - V p * f p| ≤ wbpError γ A B s := by
    have h := hδ.wbp_increment hsym tri hs hA hB hγ hgrowth hsize hR hp hps hholder
    have hk : Integrable (fun q => K (δ p q)) (μ.restrict T) := hrow p
    simp_rw [mul_sub] at h
    rw [integral_sub (hi p).integrableOn (hk.mul_const (f p)), integral_mul_const] at h
    rw [he]
    exact h
  have hmaj : ∀ᵐ p ∂μ.restrict S, ‖g p * U p‖ ≤ |V p| + wbpError γ A B s := by
    filter_upwards [ae_restrict_mem (ball_meas hδ x R), ae_restrict_of_ae
      (Measure.support_mem_ae (μ := μ))] with p hp hps
    rw [Real.norm_eq_abs, abs_mul]
    calc
      _ ≤ |U p| := mul_le_of_le_one_left (abs_nonneg _) (hbg p)
      _ ≤ |V p * f p| + |U p - V p * f p| := by
        simpa only [add_sub_cancel, add_sub_cancel_left] using
          abs_add_le (V p * f p) (U p - V p * f p)
      _ ≤ _ := add_le_add (by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hbf p)) (herr p hp hps)
  have hc : Integrable (fun _ => wbpError γ A B s) (μ.restrict S) := integrableOn_const hS.ne
  have hsum : Integrable (fun p => |V p| + wbpError γ A B s) (μ.restrict S) := habs.add hc
  have hz (p) (hp : p ∉ S) : g p * U p = 0 := by
    have h : g p = 0 := by_contra fun hn => hp (hsg hn)
    rw [h, zero_mul]
  have hgi : IntegrableOn (fun p => g p * U p) S μ :=
    hsum.mono' (hg.stronglyMeasurable.mul hm).aestronglyMeasurable hmaj
  refine ⟨hi,hgi.integrable_of_forall_notMem_eq_zero hz,?_⟩
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hsum hmaj).trans ?_
  rw [integral_add habs hc, setIntegral_const, smul_eq_mul, add_mul, mul_comm (μ.real S)]
  exact add_le_add htest le_rfl

/-- A kernel with the size estimate that vanishes near the origin admits an
auxiliary global bound. This bound can depend on the cutoff. -/
theorem bounded_kernel_of_vanish (hs : 0 < s) (hB : 0 < B)
    (hsize : ∀ z, z ≠ 0 → |K z| ≤ B * gauge z ^ (-s))
    (hzero : ∀ᶠ z in 𝓝 0, K z = 0) : ∃ D : ℝ, ∀ z, |K z| ≤ D := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hzero
  let r := min 1 (ε / 2)
  have hr : 0 < r := lt_min zero_lt_one (half_pos hε)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hre : r < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  refine ⟨B * r ^ (-s),?_⟩
  intro z
  rcases le_or_gt (gauge z) r with hz | hz
  · have hn : ‖z‖ ≤ r := by
      rw [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
      refine ⟨(spatial_le_gauge _).trans hz,?_⟩
      have h := pow_le_pow_left₀ (show 0 ≤ gauge z from Real.sqrt_nonneg _) hz 4
      rw [gauge_fourth] at h
      apply le_of_sq_le_sq _ hr.le
      rw [sq_abs]
      have hpow : r ^ 4 ≤ r ^ 2 := pow_le_pow_of_le_one hr.le hr1 (by norm_num)
      nlinarith [show 0 ≤ ‖z.1‖ ^ 4 by positivity]
    have he : K z = 0 := hball (by rw [Metric.mem_ball, dist_zero_right]; exact hn.trans_lt hre)
    rw [he, abs_zero]
    positivity
  · have hn : z ≠ 0 := by
      intro he
      have h := hr.trans hz
      simp [he, gauge] at h
    exact (hsize z hn).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hr hz.le (neg_nonpos.mpr hs.le)) hB.le)

/-- The local L¹ test on a support ball against its double. -/
def DoubledBallTest (δ : Diff d) (μ : Measure (Point d)) (K : Point d → ℝ) (L : ℝ) : Prop :=
  ∀ x ∈ μ.support, ∀ R : ℝ, 0 < R →
    (∫ p in ball δ x R, |∫ q in ball δ x (2 * R), K (δ p q) ∂μ| ∂μ) ≤
      L * μ.real (ball δ x R)

/-- Section 3 weak boundedness. The constant is independent of D and only
positivity of the Hölder exponent is needed. -/
theorem Homogeneous.weak_boundedness (hδ : Homogeneous δ)
    (hsym : ∀ p q, gauge (δ p q) = gauge (δ q p))
    (tri : ∀ p q z, gauge (δ p z) ≤ gauge (δ p q) + gauge (δ q z))
    (hs : 0 < s) (hA : 0 < A) (hB : 0 < B) (hγ : 0 < γ)
    (hgrowth : ∀ y r, 0 < r → μ (ball δ y r) ≤ ENNReal.ofReal (A * r^s))
    (hK : Measurable K) (hD : ∀ z, |K z| ≤ D)
    (hsize : ∀ z, z ≠ 0 → |K z| ≤ B * gauge z ^ (-s))
    (htest : DoubledBallTest δ μ K L) :
    WeakBoundedness δ μ K γ (L + wbpError γ A B s) := by
  intro x hx R hR f g hf hg hsf hsg hbf hbg hholder
  exact (hδ.wbp_pairing hsym tri hs hA hB hγ hgrowth hK hD hsize hR
    (htest x hx R hR) hf hg hsf hsg hbf hbg hholder).2.2

theorem Homogeneous.weak_boundedness_of_vanish (hδ : Homogeneous δ)
    (hsym : ∀ p q, gauge (δ p q) = gauge (δ q p))
    (tri : ∀ p q z, gauge (δ p z) ≤ gauge (δ p q) + gauge (δ q z))
    (hs : 0 < s) (hA : 0 < A) (hB : 0 < B) (hγ : 0 < γ)
    (hgrowth : ∀ y r, 0 < r → μ (ball δ y r) ≤ ENNReal.ofReal (A * r^s))
    (hK : Measurable K) (hzero : ∀ᶠ z in 𝓝 0, K z = 0)
    (hsize : ∀ z, z ≠ 0 → |K z| ≤ B * gauge z ^ (-s))
    (htest : DoubledBallTest δ μ K L) :
    WeakBoundedness δ μ K γ (L + wbpError γ A B s) := by
  obtain ⟨D,hD⟩ := bounded_kernel_of_vanish hs hB hsize hzero
  exact hδ.weak_boundedness hsym tri hs hA hB hγ hgrowth hK hD hsize htest

end Parabolic
