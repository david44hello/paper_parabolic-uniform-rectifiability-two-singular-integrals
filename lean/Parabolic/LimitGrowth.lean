-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Compactness

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic
variable {d : ℕ} {δ : Diff d} {μ : ℕ → Measure (Point d)} {ν : Measure (Point d)}

/-- A radial cutoff gives a convergent quantity between the masses of two
concentric balls. Only the outer closed ball needs to lie in the test region. -/
private theorem radial_mass (hδ : Homogeneous δ)
    (h0 : ∀ p, gauge (δ 0 p) = gauge p)
    (hw : Inputs.WeakOn μ ν (ball δ 0 3))
    {p : Point d} {a b : ℝ} (hab : a < b) (hb : closedBall δ p b ⊆ ball δ 0 3) :
    ∃ F : Measure (Point d) → ℝ≥0∞, Tendsto (fun j => F (μ j)) atTop (𝓝 (F ν)) ∧
      ∀ ρ : Measure (Point d), ρ.Regular →
        ρ (ball δ p a) ≤ F ρ ∧ F ρ ≤ ρ (ball δ p b) := by
  let D := fun x => gauge (δ p x)
  have hD : Continuous D :=
    continuous_gauge.comp (hδ.continuous.comp (continuous_const.prodMk continuous_id))
  obtain ⟨g,hg0,hg1,hg⟩ := exists_continuous_zero_one_of_isClosed
    isClosed_Ici isClosed_Iic (Ici_disjoint_Iic.mpr (not_le.mpr hab))
  let f := fun x => g (D x)
  have hf : Continuous f := g.continuous.comp hD
  have hzero (x) (hx : x ∉ ball δ p b) : f x = 0 :=
    hg0 (show b ≤ D x from le_of_not_gt hx)
  have hsub : tsupport f ⊆ ball δ 0 3 := by
    refine Subset.trans (b := closedBall δ p b) ?_ hb
    refine closure_minimal ?_ (isClosed_le hD continuous_const)
    intro x hx
    exact le_of_lt (show D x < b from by_contra fun h => hx (hzero x h))
  have hc : HasCompactSupport f := by
    refine (isCompact_closedBall (0 : Point d) 3).of_isClosed_subset (isClosed_tsupport f) ?_
    intro x hx
    apply box_of_small_gauge (by norm_num) (by norm_num)
    rw [← h0]
    exact (show gauge (δ 0 x) < 3 from hsub hx).le
  refine ⟨fun ρ => ENNReal.ofReal (∫ x, f x ∂ρ), ENNReal.tendsto_ofReal (hw f hf hc hsub), ?_⟩
  intro ρ hρ
  have hi : Integrable f ρ := hf.integrable_of_hasCompactSupport hc
  have hn : 0 ≤ᵐ[ρ] f := Eventually.of_forall fun x => (hg (D x)).1
  dsimp only
  rw [ofReal_integral_eq_lintegral_ofReal hi hn]
  constructor
  · have hm : MeasurableSet (ball δ p a) := (isOpen_Iio.preimage hD).measurableSet
    rw [← lintegral_indicator_one hm]
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ ball δ p a
    · have he : f x = 1 := hg1 (show D x ≤ a from le_of_lt hx)
      simp [hx,he]
    · simp [hx]
  · refine le_trans ?_ (lintegral_indicator_one_le (μ := ρ) (ball δ p b))
    apply lintegral_mono
    intro x
    by_cases hx : x ∈ ball δ p b
    · rw [indicator_of_mem hx, Pi.one_apply, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (hg (D x)).2
    · simp [hx,hzero x hx]

/-- If the closed ball about a limit support point lies inside the test
region, every sufficiently late measure has a support point in the open ball. -/
theorem eventually_support_near (hδ : Homogeneous δ)
    (h0 : ∀ p, gauge (δ 0 p) = gauge p)
    (hμ : ∀ j, (μ j).Regular) (hν : ν.Regular)
    (hw : Inputs.WeakOn μ ν (ball δ 0 3))
    {p : Point d} (hp : p ∈ ν.support) {b : ℝ} (hb : 0 < b)
    (hsub : closedBall δ p b ⊆ ball δ 0 3) :
    ∀ᶠ j in atTop, ∃ q ∈ (μ j).support, gauge (δ p q) < b := by
  obtain ⟨F,ht,hF⟩ := radial_mass hδ h0 hw (half_lt_self hb) hsub
  have hn : ball δ p (b/2) ∈ 𝓝 p := by
    have hd : Continuous (fun x => gauge (δ p x)) :=
      continuous_gauge.comp (hδ.continuous.comp (continuous_const.prodMk continuous_id))
    apply (isOpen_Iio.preimage hd).mem_nhds
    change gauge (δ p p) < b/2
    rw [hδ.diag]
    simpa [gauge] using half_pos hb
  have hpos : 0 < F ν :=
    ((Measure.mem_support_iff_forall _).mp hp _ hn).trans_le (hF ν hν).1
  filter_upwards [ht.eventually_const_lt hpos] with j hj
  have hmass : 0 < μ j (ball δ p b) := hj.trans_le (hF _ (hμ j)).2
  by_contra hnone
  have hmiss : ball δ p b ⊆ (μ j).supportᶜ :=
    fun q hq hmem => hnone ⟨q,hmem,hq⟩
  exact hmass.ne' (measure_mono_null hmiss Measure.measure_compl_support)

/-- The local growth hypothesis of `no_unit_product` passes to a weak limit.
At each fixed scale the centers move by less than a quarter of the radius,
so the approximating ADR bounds at radii `r/2` and `2*r` suffice. -/
theorem weakOn_local_growth (hδ : Homogeneous δ)
    (h0 : ∀ p, gauge (δ 0 p) = gauge p)
    (tri : ∀ x y z, gauge (δ x z) ≤ gauge (δ x y) + gauge (δ y z))
    (hsym : ∀ x y, gauge (δ x y) = gauge (δ y x))
    {s C : ℝ} (hC : 0 < C) (hμ : ∀ j, ADR δ s C (μ j))
    (hdiam : ∀ j, Below δ (μ j) 1) (hν : ν.Regular)
    (hw : Inputs.WeakOn μ ν (ball δ 0 3)) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ p ∈ ν.support ∩ ball δ 0 (1/2), ∀ r : ℝ, 0 < r → r < 1/2 →
      ENNReal.ofReal (r ^ s / C') ≤ ν (ball δ p r) ∧
      ν (ball δ p r) ≤ ENNReal.ofReal (C' * r ^ s) := by
  refine ⟨C * (2:ℝ)^s, by positivity, ?_⟩
  rintro p ⟨hp,hp0⟩ r hr hr1
  have hsmall (b : ℝ) (hb : b ≤ 1) : closedBall δ p b ⊆ ball δ 0 3 := by
    intro x hx
    change gauge (δ 0 x) < 3
    exact (tri 0 p x).trans_lt (by
      linarith [show gauge (δ 0 p) < 1/2 from hp0, show gauge (δ p x) ≤ b from hx])
  have hq := eventually_support_near hδ h0 (fun j => (hμ j).regular) hν hw hp
    (by positivity : 0 < r/4) (hsmall _ (by linarith))
  constructor
  · obtain ⟨F,ht,hF⟩ := radial_mass hδ h0 hw (by linarith : 3*r/4 < r) (hsmall _ (by linarith))
    refine le_trans (ge_of_tendsto ht ?_) (hF ν hν).2
    filter_upwards [hq] with j hj
    obtain ⟨q,hmem,hpq⟩ := hj
    have hsub : ball δ q (r/2) ⊆ ball δ p (3*r/4) := by
      intro x hx
      change gauge (δ p x) < 3*r/4
      exact (tri p q x).trans_lt (by linarith [show gauge (δ q x) < r/2 from hx])
    have hlo := ((hμ j).bounds q hmem (r/2) (half_pos hr) ((hdiam j).mono (by linarith))).1
    rw [show r ^ s / (C * (2:ℝ)^s) = (r/2)^s / C by
      rw [Real.div_rpow hr.le (by norm_num)]
      ring]
    exact hlo.trans ((measure_mono hsub).trans (hF _ (hμ j).regular).1)
  · obtain ⟨F,ht,hF⟩ := radial_mass hδ h0 hw (by linarith : r < 3*r/2) (hsmall _ (by linarith))
    refine (hF ν hν).1.trans (le_of_tendsto ht ?_)
    filter_upwards [hq] with j hj
    obtain ⟨q,hmem,hpq⟩ := hj
    have hsub : ball δ p (3*r/2) ⊆ ball δ q (2*r) := by
      intro x hx
      change gauge (δ q x) < 2*r
      apply (tri q p x).trans_lt
      rw [hsym q p]
      linarith [show gauge (δ p x) < 3*r/2 from hx]
    have hup := ((hμ j).bounds q hmem (2*r) (by positivity) ((hdiam j).mono (by linarith))).2
    rw [mul_assoc C, ← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le]
    exact (hF _ (hμ j).regular).2.trans ((measure_mono hsub).trans hup)

/-- Extract the normalized subsequence together with the local growth
bounds for its limit in the inner half ball. -/
theorem normalized_subsequence_with_growth (hδ : Homogeneous δ)
    (h0 : ∀ p, gauge (δ 0 p) = gauge p)
    (tri : ∀ x y z, gauge (δ x z) ≤ gauge (δ x y) + gauge (δ y z))
    (hsym : ∀ x y, gauge (δ x y) = gauge (δ y x))
    {s C : ℝ} (hs : 0 < s) (hC : 0 < C) (hμ : ∀ j, ADR δ s C (μ j))
    (hz : ∀ j, 0 ∈ (μ j).support) (hdiam : ∀ j, Below δ (μ j) 1) :
    ∃ (ν : Measure (Point d)) (φ : ℕ → ℕ), StrictMono φ ∧ ν.Regular ∧
      0 ∈ ν.support ∧ Inputs.WeakOn (μ ∘ φ) ν (ball δ 0 3) ∧
      ∃ C' : ℝ, 0 < C' ∧ ∀ p ∈ ν.support ∩ ball δ 0 (1/2), ∀ r : ℝ, 0 < r → r < 1/2 →
        ENNReal.ofReal (r ^ s / C') ≤ ν (ball δ p r) ∧
        ν (ball δ p r) ≤ ENNReal.ofReal (C' * r ^ s) := by
  obtain ⟨ν,φ,hφ,hν,hzν,hw⟩ := normalized_subsequence hδ h0 hs hC hμ hz hdiam
  refine ⟨ν,φ,hφ,hν,hzν,hw,?_⟩
  exact weakOn_local_growth hδ h0 tri hsym hC (fun j => hμ (φ j))
    (fun j => hdiam (φ j)) hν hw

end Parabolic
