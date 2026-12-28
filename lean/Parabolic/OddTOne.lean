-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddTesting
public import Parabolic.OddRaw

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic.Odd

variable {d : ℕ}

section Tests

variable {s C A B L b : ℝ} {μ : Measure (Point d)} {K : Point d → ℝ}

private theorem par_size (hK : Inputs.StandardKernel par s B K)
    (z : Point d) (hz : z ≠ 0) : |K z| ≤ B * gauge z ^ (-s) := by
  have hg := (gauge_nonneg z).lt_of_ne (Ne.symm (mt (gauge_eq_zero_iff z).mp hz))
  have h := hK.2 z 0 z (by simpa [par] using hg)
    (by simp only [par, sub_self, gauge_zero, sub_zero]; positivity)
  simpa only [par, sub_zero, Real.norm_eq_abs] using h.1

private theorem par_standard_neg (hK : Inputs.StandardKernel par s B K) :
    Inputs.StandardKernel par s B (-K) := by
  refine ⟨hK.1.neg, ?_⟩
  intro x y z hxy hxz
  obtain ⟨h₁, h₂, h₃⟩ := hK.2 x y z hxy hxz
  simp only [Pi.neg_apply, norm_neg, neg_sub_neg]
  exact ⟨h₁, (norm_sub_rev _ _).trans_le h₂, (norm_sub_rev _ _).trans_le h₃⟩

/-- The doubled-ball estimate supplies all three tests for one side. -/
private theorem par_ah_tests (hs : 0 < s) (hA : 0 < A) (hB : 0 < B)
    (hμ : ADR par s C μ)
    (hg : ∀ p r, 0 < r → μ (ball par p r) ≤ ENNReal.ofReal (A * r ^ s))
    (hc : Continuous K) (hcs : HasCompactSupport K) (hK : Inputs.StandardKernel par s B K)
    (hb : ∀ z, |K z| ≤ b) (htest : DoubledBallTest par μ K L) :
    Inputs.AH123Tests par μ K (fun γ => L + wbpError γ A B s)
      (L + B * A * 2 ^ s * (1 - 1 / 2)⁻¹) := by
  have := hμ.sigmaFinite
  have := hμ.regular
  have hi (p : Point d) : Integrable (fun q => K (par p q)) μ := by
    have hp : Isometry (par p) := by
      apply Isometry.of_dist_eq
      intro x y
      rw [par, par, dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_left, norm_sub_rev]
    exact (hc.comp hp.continuous).integrable_of_hasCompactSupport
      (hcs.comp_isClosedEmbedding hp.isClosedEmbedding)
  constructor
  · intro γ hγ _
    exact par_homogeneous.weak_boundedness gauge_par_comm par_triangle hs hA hB hγ hg
      hK.1 hb (par_size hK) htest
  · exact (htest.localOne par_homogeneous hK.1 hb hg).meanOsc
      par_homogeneous hs hA hB hg hK hi
  · intro x hx R hR hsub
    have hfull (t : ℝ) (ht : R ≤ t) : μ.restrict (ball par x t) = μ := by
      apply Measure.restrict_eq_self_of_ae_mem
      filter_upwards [Measure.support_mem_ae (μ := μ)] with y hy
      exact (show gauge (par x y) < R from hsub hy).trans_le ht
    have he : μ.real (ball par x R) = μ.real univ := by
      rw [← measureReal_restrict_apply_univ, hfull R le_rfl]
    have h := htest x hx R hR
    rw [hfull R le_rfl, hfull (2 * R) (by linarith), he] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by norm_num; positivity)) measureReal_nonneg)

/-- The preliminary Schur bound may depend on the individual kernel. -/
private theorem par_ah_aux (hs : 0 < s) (hμ : ADR par s C μ)
    (hc : Continuous K) (hcs : HasCompactSupport K) (hb : ∀ z, |K z| ≤ b) :
    ∃ P : ℝ, 0 < P ∧ OpBound par μ K P := by
  obtain ⟨R, hR⟩ := (show IsCompact (tsupport K) from hcs).bddAbove_image
    continuous_gauge.continuousOn
  obtain ⟨P, hP, h⟩ := par_homogeneous.schur gauge_par_comm hs hμ.positive R b (d := d)
  refine ⟨P, hP, h μ hμ 1 zero_lt_one (K ∘ Function.uncurry par)
    (hc.measurable.comp continuous_uncurry_par.measurable) ?_ ?_⟩
  · intro x y hxy
    rw [mul_one] at hxy
    exact by_contra fun hne => hxy.not_ge (hR ⟨_, subset_tsupport K hne, rfl⟩)
  · intro x y
    simpa using hb (par x y)

end Tests

/-- For either parity one doubled-ball test controls both sides of the
parabolic testing theorem, uniformly over measures and kernels. -/
theorem par_testing {s C B L : ℝ} (ha : Inputs.AHPar d)
    (hC : 0 < C) (hs : 0 < s) (hB : 0 < B) (hL : 0 < L) :
    ∃ M : ℝ, 0 < M ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      ∀ K : Point d → ℝ, Continuous K → HasCompactSupport K →
      (∀ᶠ z in 𝓝 0, K z = 0) →
      ((∀ z, K (-z) = K z) ∨ (∀ z, K (-z) = -K z)) →
      Inputs.StandardKernel par s B K → DoubledBallTest par μ K L →
      OpBound par μ K M := by
  obtain ⟨N, hN⟩ := par_metricData d
  obtain ⟨A, hA, hg⟩ := par_homogeneous.growth_all hN.symm hN.triangle hs.le hC
  obtain ⟨D, hD, hd⟩ := (par_homogeneous (d := d)).measure_doubling hs hC
  let W := fun γ => L + wbpError γ A B s
  have hw (γ : ℝ) (hγ : 0 < γ) (_ : γ < 1) : 0 < W γ :=
    add_pos hL (wbpError_pos hγ hA hB s)
  have hH : 0 < L + B * A * 2 ^ s * (1 - 1 / 2)⁻¹ := by norm_num; positivity
  obtain ⟨M, hM, ht⟩ := ha N hN s A D B _ hs hA hD hB hH W hw
  refine ⟨M, hM, ?_⟩
  intro μ hμ K hc hcs hz hpar hK htest
  obtain ⟨b, hb⟩ := bounded_kernel_of_vanish hs hB (par_size hK) hz
  have hdirect := par_ah_tests hs hA hB hμ (hg μ hμ) hc hcs hK hb htest
  refine ht μ hμ.regular (hg μ hμ) (hd μ hμ) K hc hcs hz hK
    (par_ah_aux hs hμ hc hcs hb) hdirect ?_
  rcases hpar with heven | hodd
  · rw [show (fun z => K (-z)) = K from funext heven]
    exact hdirect
  · rw [show (fun z => K (-z)) = -K from funext hodd]
    have hneg : HasCompactSupport (-K) :=
      hcs.comp_left (g := fun t : ℝ => -t) neg_zero
    have hbneg : ∀ z, |(-K) z| ≤ b := fun z => by simpa only [Pi.neg_apply, abs_neg] using hb z
    exact par_ah_tests hs hA hB hμ (hg μ hμ) hc.neg hneg (par_standard_neg hK)
      hbneg htest.neg

/-- A common annular bound and standard kernel constant give one maximal
bound for the entire ADR family, before choosing a measure or a kernel. -/
theorem max_of_annular_uniform {s C B M : ℝ} (hu : Inputs.HLYYUniform d)
    (hC : 0 < C) (hs : 0 < s) (hB : 0 < B) (hM : 0 < M) :
    ∃ L : ℝ, 0 < L ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      ∀ K : Point d → ℝ, Inputs.StandardKernel par s B K →
      Annular par μ K M → MaxBound par μ K L := by
  obtain ⟨N, hN⟩ := par_metricData d
  obtain ⟨A, hA, hgrowth⟩ := par_homogeneous.growth_all hN.symm hN.triangle hs.le hC
  obtain ⟨L, hL, hn⟩ := hu N hN s A B M hs hA hB hM
  refine ⟨L, hL, ?_⟩
  intro μ hμ K hK hann f hf
  have := hμ.sigmaFinite
  have hg := hgrowth μ hμ
  obtain ⟨T, hT, hpair⟩ := hann.associated_operator hM
  have ht (a : ℝ) (ha : 0 < a) := hK.tail_converges par_homogeneous hs hA hB hg ha hf
  have hmeas := aestronglyMeasurable_maximal hN.continuous.measurable
    hK.1.stronglyMeasurable hf.aestronglyMeasurable ht
  have hbound := hn μ hμ.regular (par_homogeneous.null_singletons hs hg) hg K hK
    T hT hpair f hf ht hmeas
  exact ⟨ht, (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr (hbound.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)), hbound⟩

/-- For the odd class the standard kernel bound is already uniform. -/
theorem odd_max_of_annular {s C M : ℝ} (hu : Inputs.HLYYUniform d)
    (hC : 0 < C) (hs : 0 < s) (B : ℕ → ℝ) (hM : 0 < M) :
    ∃ L : ℝ, 0 < L ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      ∀ K : Point d → ℝ, OddClass s B K → Annular par μ K M → MaxBound par μ K L := by
  obtain ⟨A, hA, hstd⟩ := standardKernel d s B
  obtain ⟨L, hL, h⟩ := max_of_annular_uniform hu hC hs hA hM
  exact ⟨L, hL, fun μ hμ K hK => h μ hμ K (hstd K hK)⟩

end Parabolic.Odd
