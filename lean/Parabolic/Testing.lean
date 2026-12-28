-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.FarBMO
public import Parabolic.PlaneZero
public import Parabolic.MetricData
public import Parabolic.LowerBounds

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic
variable {d n : ℕ} {δ : Diff d} {s C A B L : ℝ}

theorem Homogeneous.measure_doubling (hδ : Homogeneous δ) (hs : 0 < s) (hC : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ μ : Measure (Point d), ADR δ s C μ →
      ∀ x ∈ μ.support, ∀ r : ℝ, 0 < r →
        μ (ball δ x (2*r)) ≤ ENNReal.ofReal D * μ (ball δ x r) := by
  obtain ⟨G,hG,hg⟩ := hδ.upper_growth hs.le hC
  refine ⟨max 1 (G * 4^s * C), by positivity, ?_⟩
  intro μ hμ x hx r hr
  by_cases h : Below δ μ (r/2)
  · have hsub : ball δ x (r/2) ⊆ ball δ x r := by
      intro q hq
      exact lt_trans (show gauge (δ x q) < r/2 from hq) (by linarith)
    refine (hg μ hμ x hx _ (by positivity)).trans (le_trans ?_
      (mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_right (1:ℝ) (G * 4 ^ s * C)))
        (((hμ.bounds x hx _ (half_pos hr) h).1).trans (measure_mono hsub))))
    rw [← ENNReal.ofReal_mul (by positivity), show 2*r = 4*(r/2) by ring,
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4) (half_pos hr).le]
    apply le_of_eq
    congr 1
    field_simp
  · have he : μ (ball δ x (2*r)) ≤ μ (ball δ x r) := by
      apply measure_mono_ae
      filter_upwards [Measure.support_mem_ae (μ := μ)] with q hq
      intro _
      have hu : gauge (δ x q) ≤ r/2 := le_of_not_gt fun hq' => h ⟨x,hx,q,hq,hq'⟩
      exact hu.trans_lt (by linarith)
    exact he.trans (le_mul_of_one_le_left zero_le
      (by simp))

variable {μ : Measure (Point d)} {K : Point d → ℝ}
theorem DoubledBallTest.localOne (h : DoubledBallTest δ μ K L)
    (hδ : Homogeneous δ) (hK : Measurable K) (hbound : ∀ z, |K z| ≤ B)
    (hg : ∀ p r, 0 < r → μ (ball δ p r) ≤ ENNReal.ofReal (A * r^s)) :
    LocalOne δ μ K L := by
  intro x hx R hR
  have hfin := (hg x R hR).trans_lt ENNReal.ofReal_lt_top
  have hfin' := (hg x (2*R) (by positivity)).trans_lt ENNReal.ofReal_lt_top
  refine ⟨?_,h x hx R hR⟩
  have : IsFiniteMeasure (μ.restrict (ball δ x (2*R))) :=
    ⟨by rwa [Measure.restrict_apply_univ]⟩
  have hm := hK.comp hδ.continuous.measurable
  have ht : StronglyMeasurable (fun p => ∫ q in ball δ x (2*R), K (δ p q) ∂μ) :=
    hm.stronglyMeasurable.integral_prod_right'
  apply IntegrableOn.of_bound hfin ht.aestronglyMeasurable (B * μ.real (ball δ x (2*R)))
  exact Eventually.of_forall fun p => norm_setIntegral_le_of_norm_le_const hfin'
    (fun q _ => hbound _)

theorem groupDiff_zero_right (x : Point (n+n)) : groupDiff n x 0 = x := by
  have hz : rotate (0 : Space (n+n)) = 0 := by simpa using rotate_smul (n := n) 0 0
  apply Prod.ext <;> simp [groupDiff, hz]

theorem group_size {K : Point (n+n) → ℝ} (h : GroupKernelBounds n s K B)
    (z : Point (n+n)) (hz : z ≠ 0) : |K z| ≤ B * gauge z ^ (-s) := by
  have hg := (gauge_nonneg z).lt_of_ne (Ne.symm (mt (gauge_eq_zero_iff z).mp hz))
  have hk := (h z 0 z (by rwa [groupDiff_zero_right])
    (by rw [(group_homogeneous n).diag, gauge_zero, groupDiff_zero_right]; positivity)).1
  rwa [groupDiff_zero_right, Real.norm_eq_abs] at hk

/-- The testing theorem for compact, symmetric group kernels. Only the
constant from the doubled-ball test must be uniform in the truncations. -/
theorem group_testing {S : Set (Measure (Point (n+n)))} (ha : Inputs.AH123On n S)
    (hC : 0 < C) (hs : 0 < s) (hB : 0 < B) (hL : 0 < L) :
    ∃ M : ℝ, 0 < M ∧ ∀ μ ∈ S, ADR (groupDiff n) s C μ →
      ∀ K : Point (n+n) → ℝ, Continuous K → HasCompactSupport K →
      (∀ᶠ z in 𝓝 0, K z = 0) → (∀ z, K (-z) = K z) →
      GroupKernelBounds n s K B → DoubledBallTest (groupDiff n) μ K L →
      OpBound (groupDiff n) μ K M := by
  have hδ := group_homogeneous n
  obtain ⟨N,hN⟩ := group_metricData n
  obtain ⟨A,hA,hg⟩ := hδ.growth_all hN.symm hN.triangle hs.le hC
  obtain ⟨D,hD,hd⟩ := hδ.measure_doubling hs hC
  let W := fun γ => L + wbpError γ A B s
  have hw (γ : ℝ) (hγ : 0 < γ) (_ : γ < 1) : 0 < W γ :=
    add_pos hL (wbpError_pos hγ hA hB s)
  have hH : 0 < L + B * A * 2^s * (1-1/2)⁻¹ := by norm_num; positivity
  obtain ⟨M,hM,ht⟩ := ha N hN s A D B _ hs hA hD hB hH W hw
  refine ⟨M,hM,?_⟩
  intro μ hmem hμ K hc hcs hz he hK htest
  have := hμ.sigmaFinite
  have := hμ.regular
  have hstd : Inputs.StandardKernel (groupDiff n) s B K := ⟨hc.measurable,hK⟩
  obtain ⟨b,hb⟩ := bounded_kernel_of_vanish hs hB (group_size hK) hz
  have hi (p) : Integrable (fun q => K (groupDiff n p q)) μ :=
    (hc.comp (group_right_closed p).continuous).integrable_of_hasCompactSupport
      (hcs.comp_isClosedEmbedding (group_right_closed p))
  have hosc := (htest.localOne hδ hc.measurable hb (hg μ hμ)).meanOsc
    hδ hs hA hB (hg μ hμ) hstd hi
  refine ht μ hmem hμ.regular (hg μ hμ) (hd μ hμ) K hc hcs hz ?_ hstd ?_ ?_ hosc ?_
  · intro x y
    rw [groupDiff_comm_neg x y, he]
  · obtain ⟨R,hR⟩ := (show IsCompact (tsupport K) from hcs).bddAbove_image
      continuous_gauge.continuousOn
    obtain ⟨P,hP,h⟩ := hδ.schur hN.symm hs hμ.positive R b
    refine ⟨P,hP,h μ hμ 1 zero_lt_one (K ∘ Function.uncurry (groupDiff n))
      (hc.measurable.comp hN.continuous.measurable) ?_ ?_⟩
    · intro x y hxy
      rw [mul_one] at hxy
      exact by_contra fun hne => (not_le.mpr hxy) (hR ⟨_,subset_tsupport K hne,rfl⟩)
    · intro x y
      simpa using hb (groupDiff n x y)
  · intro γ hγ _
    exact hδ.weak_boundedness hN.symm hN.triangle hs hA hB hγ (hg μ hμ)
      hc.measurable hb (group_size hK) htest
  · intro x hx R hR hsub
    have he (t : ℝ) (ht : R ≤ t) : μ.restrict (ball (groupDiff n) x t) = μ := by
      apply Measure.restrict_eq_self_of_ae_mem
      filter_upwards [Measure.support_mem_ae (μ := μ)] with y hy
      exact (show gauge (groupDiff n x y) < R from hsub hy).trans_le ht
    have he' : μ.real (ball (groupDiff n) x R) = μ.real univ := by
      rw [← measureReal_restrict_apply_univ,he R le_rfl]
    have h := htest x hx R hR
    rw [he R le_rfl,he (2*R) (by linarith),he'] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by norm_num; positivity)) ENNReal.toReal_nonneg)


def scalarCut (s : ℝ) (i : ℤ) : Point d → ℝ := scalarLower s (dyadicRadius i)

theorem dyadic_pos (i : ℤ) : 0 < dyadicRadius i := by unfold dyadicRadius; positivity

theorem scalarCut_continuous (s : ℝ) (i : ℤ) : Continuous (scalarCut (d := d) s i) :=
  (contDiff_scalarLower s (dyadic_pos i)).continuous

theorem scalarCut_vanish (s : ℝ) (i : ℤ) :
    ∀ᶠ z : Point d in 𝓝 0, scalarCut s i z = 0 := by
  have hu : {z : Point d | gauge z < dyadicRadius i} ∈ 𝓝 0 :=
    (isOpen_Iio.preimage continuous_gauge).mem_nhds (by simpa [gauge_zero] using dyadic_pos i)
  filter_upwards [hu] with z hz
  exact scalarLower_eq_zero s (dyadic_pos i) (le_of_lt hz)

/-- Sharp cutoffs, including boundary mass, follow from the doubled-ball tests
of the smooth blocks. No a priori uniform L² estimate is used. -/
theorem scalar_bound_of_tests {S : Set (Measure (Point (n+n)))} (ha : Inputs.AH123On n S)
    (hC : 0 < C) (hs : 0 < s) (hL : 0 < L) :
    ∃ P : ℝ, 0 < P ∧ ∀ μ ∈ S, ADR (groupDiff n) s C μ →
      (∀ i j : ℤ, i < j → DoubledBallTest (groupDiff n) μ (scalarCut s j - scalarCut s i) L) →
      Annular (groupDiff n) μ (scalar s) P := by
  obtain ⟨B,hB,_,htrans,hblock⟩ := scalarLower_bounds n s
  obtain ⟨D,_,hscalar⟩ := scalar_group_kernel_bounds n s
  obtain ⟨M,_,ht⟩ := group_testing ha hC hs (mul_pos zero_lt_two hB) hL
  obtain ⟨P,hP,hsharp⟩ := (group_homogeneous n).annular_of_dyadic
    gauge_groupDiff_comm hs hC (max B D) M
  refine ⟨P,hP,?_⟩
  intro μ hmem hμ h
  refine hsharp μ hμ _ (measurable_scalar s)
    (group_size (hscalar.mono (le_max_right B D))) (scalarCut s) ?_ ?_
  · intro i
    refine ⟨(scalarCut_continuous s i).measurable, fun _ => scalarLower_eq_zero s (dyadic_pos i),
      fun _ => scalarLower_eq_scalar s (dyadic_pos i), ?_⟩
    intro z h₁ h₂
    exact (htrans _ (dyadic_pos i) z h₁ h₂).trans
      (mul_le_mul_of_nonneg_right (le_max_left B D) (Real.rpow_nonneg (dyadic_pos i).le _))
  · intro i j hij
    refine ht μ hmem hμ _ ((scalarCut_continuous s j).sub (scalarCut_continuous s i))
      (scalar_difference_compact s (dyadic_pos j) (dyadic_pos i)) ?_ ?_
      (hblock _ _ (dyadic_pos j) (dyadic_pos i)) (h i j hij)
    · filter_upwards [scalarCut_vanish (d := n+n) s j, scalarCut_vanish (d := n+n) s i] with z hj hi
      rw [Pi.sub_apply, hj, hi, sub_zero]
    · intro z
      simp only [Pi.sub_apply, scalarCut, scalarLower_neg s (dyadic_pos j), scalarLower_neg s (dyadic_pos i)]

end Parabolic
