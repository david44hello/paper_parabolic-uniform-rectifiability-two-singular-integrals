-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Testing

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d n : ℕ} {s A B C L : ℝ}

/-- Negation preserves the doubled-ball test, including its constant. -/
theorem DoubledBallTest.neg {δ : Diff d} {μ : Measure (Point d)} {K : Point d → ℝ}
    (h : DoubledBallTest δ μ K L) : DoubledBallTest δ μ (-K) L := by
  intro x hx R hR
  simp only [Pi.neg_apply, integral_neg, abs_neg]
  exact h x hx R hR

theorem GroupKernelBounds.neg {K : Point (n+n) → ℝ}
    (h : GroupKernelBounds n s K B) : GroupKernelBounds n s (-K) B := by
  intro x y z hxy hxz
  obtain ⟨h₁, h₂, h₃⟩ := h x y z hxy hxz
  simp only [Pi.neg_apply, norm_neg, neg_sub_neg]
  exact ⟨h₁, (norm_sub_rev _ _).trans_le h₂, (norm_sub_rev _ _).trans_le h₃⟩

/-- The oddness condition on the one-variable kernel is exactly the
antisymmetry condition on its two-variable kernel. -/
theorem group_kernel_antisymmetric_iff (K : Point (n+n) → ℝ) :
    (∀ x y, K (groupDiff n x y) = -K (groupDiff n y x)) ↔
      ∀ z, K (-z) = -K z := by
  constructor
  · intro h z
    have he := h 0 z
    rwa [groupDiff_comm_neg 0 z, groupDiff_zero_right] at he
  · intro h x y
    rw [groupDiff_comm_neg x y, h]

section Group

variable {μ : Measure (Point (n+n))} {K : Point (n+n) → ℝ} {N : ℕ}

/-- The Hölder increment argument in WBP uses symmetry of the metric only.
Together with the far-part estimate it applies separately to either sign. -/
private theorem group_ah_tests (hN : Inputs.MetricData (groupDiff n) N)
    (hs : 0 < s) (hA : 0 < A) (hB : 0 < B) (hμ : ADR (groupDiff n) s C μ)
    (hg : ∀ p r, 0 < r → μ (ball (groupDiff n) p r) ≤ ENNReal.ofReal (A * r ^ s))
    (hc : Continuous K) (hcs : HasCompactSupport K) (hK : GroupKernelBounds n s K B)
    {b : ℝ} (hb : ∀ z, |K z| ≤ b) (htest : DoubledBallTest (groupDiff n) μ K L) :
    Inputs.AH123Tests (groupDiff n) μ K (fun γ => L + wbpError γ A B s)
      (L + B * A * 2 ^ s * (1 - 1 / 2)⁻¹) := by
  have := hμ.sigmaFinite
  have := hμ.regular
  have hδ := group_homogeneous n
  have hstd : Inputs.StandardKernel (groupDiff n) s B K := ⟨hc.measurable, hK⟩
  have hi (p) : Integrable (fun q => K (groupDiff n p q)) μ :=
    (hc.comp (group_right_closed p).continuous).integrable_of_hasCompactSupport
      (hcs.comp_isClosedEmbedding (group_right_closed p))
  constructor
  · intro γ hγ _
    exact hδ.weak_boundedness hN.symm hN.triangle hs hA hB hγ hg
      hc.measurable hb (group_size hK) htest
  · exact (htest.localOne hδ hc.measurable hb hg).meanOsc hδ hs hA hB hg hstd hi
  · intro x hx R hR hsub
    have hfull (t : ℝ) (ht : R ≤ t) : μ.restrict (ball (groupDiff n) x t) = μ := by
      apply Measure.restrict_eq_self_of_ae_mem
      filter_upwards [Measure.support_mem_ae (μ := μ)] with y hy
      exact (show gauge (groupDiff n x y) < R from hsub hy).trans_le ht
    have he : μ.real (ball (groupDiff n) x R) = μ.real univ := by
      rw [← measureReal_restrict_apply_univ, hfull R le_rfl]
    have h := htest x hx R hR
    rw [hfull R le_rfl, hfull (2 * R) (by linarith), he] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by norm_num; positivity)) measureReal_nonneg)

/-- A finite-range kernel has a possibly nonuniform operator bound by
Schur. This supplies the preliminary bound in the published input. -/
private theorem group_ah_aux (hN : Inputs.MetricData (groupDiff n) N)
    (hs : 0 < s) (hμ : ADR (groupDiff n) s C μ)
    (hc : Continuous K) (hcs : HasCompactSupport K) {b : ℝ} (hb : ∀ z, |K z| ≤ b) :
    ∃ P : ℝ, 0 < P ∧ OpBound (groupDiff n) μ K P := by
  obtain ⟨R, hR⟩ := (show IsCompact (tsupport K) from hcs).bddAbove_image
    continuous_gauge.continuousOn
  obtain ⟨P, hP, h⟩ := (group_homogeneous n).schur hN.symm hs hμ.positive R b
  refine ⟨P, hP, h μ hμ 1 zero_lt_one (K ∘ Function.uncurry (groupDiff n))
    (hc.measurable.comp hN.continuous.measurable) ?_ ?_⟩
  · intro x y hxy
    rw [mul_one] at hxy
    exact by_contra fun hne => hxy.not_ge (hR ⟨_, subset_tsupport K hne, rfl⟩)
  · intro x y
    simpa using hb (groupDiff n x y)

end Group

/-- Antisymmetric T(1) reduction. A single doubled-ball test controls
both sides. Its constant and the standard kernel constant are uniform
before the measure and the particular truncation are chosen. -/
theorem group_testing_antisymmetric {S : Set (Measure (Point (n+n)))}
    (ha : Inputs.AH123AntiOn n S) (hC : 0 < C) (hs : 0 < s) (hB : 0 < B) (hL : 0 < L) :
    ∃ M : ℝ, 0 < M ∧ ∀ μ ∈ S, ADR (groupDiff n) s C μ →
      ∀ K : Point (n+n) → ℝ, Continuous K → HasCompactSupport K →
      (∀ᶠ z in 𝓝 0, K z = 0) → (∀ x y, K (groupDiff n x y) = -K (groupDiff n y x)) →
      GroupKernelBounds n s K B → DoubledBallTest (groupDiff n) μ K L →
      OpBound (groupDiff n) μ K M := by
  have hδ := group_homogeneous n
  obtain ⟨N, hN⟩ := group_metricData n
  obtain ⟨A, hA, hg⟩ := hδ.growth_all hN.symm hN.triangle hs.le hC
  obtain ⟨D, hD, hd⟩ := hδ.measure_doubling hs hC
  let W := fun γ => L + wbpError γ A B s
  have hw (γ : ℝ) (hγ : 0 < γ) (_ : γ < 1) : 0 < W γ :=
    add_pos hL (wbpError_pos hγ hA hB s)
  have hH : 0 < L + B * A * 2 ^ s * (1 - 1 / 2)⁻¹ := by norm_num; positivity
  obtain ⟨M, hM, ht⟩ := ha N hN s A D B _ hs hA hD hB hH W hw
  refine ⟨M, hM, ?_⟩
  intro μ hmem hμ K hc hcs hz hanti hK htest
  obtain ⟨b, hb⟩ := bounded_kernel_of_vanish hs hB (group_size hK) hz
  have hneg : HasCompactSupport (-K) :=
    hcs.comp_left (g := fun t : ℝ => -t) neg_zero
  have hbneg : ∀ z, |(-K) z| ≤ b := fun z => by simpa only [Pi.neg_apply, abs_neg] using hb z
  exact ht μ hmem hμ.regular (hg μ hμ) (hd μ hμ) K hc hcs hz hanti ⟨hc.measurable, hK⟩
    (group_ah_aux hN hs hμ hc hcs hb)
    (group_ah_tests hN hs hA hB hμ (hg μ hμ) hc hcs hK hb htest)
    (group_ah_tests hN hs hA hB hμ (hg μ hμ) hc.neg hneg hK.neg hbneg htest.neg)

/-- The one-variable odd-kernel formulation parallel to group_testing. -/
theorem group_testing_odd {S : Set (Measure (Point (n+n)))}
    (ha : Inputs.AH123AntiOn n S) (hC : 0 < C) (hs : 0 < s) (hB : 0 < B) (hL : 0 < L) :
    ∃ M : ℝ, 0 < M ∧ ∀ μ ∈ S, ADR (groupDiff n) s C μ →
      ∀ K : Point (n+n) → ℝ, Continuous K → HasCompactSupport K →
      (∀ᶠ z in 𝓝 0, K z = 0) → (∀ z, K (-z) = -K z) →
      GroupKernelBounds n s K B → DoubledBallTest (groupDiff n) μ K L →
      OpBound (groupDiff n) μ K M := by
  obtain ⟨M, hM, ht⟩ := group_testing_antisymmetric ha hC hs hB hL
  refine ⟨M, hM, ?_⟩
  intro μ hmem hμ K hc hcs hz hodd
  exact ht μ hmem hμ K hc hcs hz ((group_kernel_antisymmetric_iff K).mpr hodd)

end Parabolic
