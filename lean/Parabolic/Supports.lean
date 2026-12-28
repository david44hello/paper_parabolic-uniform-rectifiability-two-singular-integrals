-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.LimitGrowth
public import Parabolic.ProjectionLimit

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ : ℕ → Measure (Point d)} {ν : Measure (Point d)}
  {s C c r : ℝ} {p : Point d}

private theorem support_test_region (hp : p ∈ ball par 0 2) {b : ℝ} (hb : b ≤ 1) :
    closedBall par p b ⊆ ball par 0 3 := by
  intro q hq
  exact (par_triangle 0 p q).trans_lt (by
    linarith [show gauge (par 0 p) < 2 from hp, show gauge (par p q) ≤ b from hq])

private theorem support_metric_bound {q : Point d} {b : ℝ}
    (hb : 0 < b) (hb1 : b ≤ 1) (hq : q ∈ ball par p b) : dist p q ≤ b := by
  have h : gauge (p - q) < b := hq
  have hd := Metric.mem_closedBall.mp (box_of_small_gauge hb (by linarith) h.le)
  rwa [dist_eq_norm, ← dist_zero_right (p - q)]

/-- Nearest points in the ordinary product metric give a choice on the full
sequence, even at the initial indices where local approximation need not hold. -/
theorem weakOn_support_approx (hμ : ∀ j, ADR par s C (μ j)) (hν : ν.Regular)
    (hw : Inputs.WeakOn μ ν (ball par 0 3)) :
    ∀ p ∈ ν.support ∩ ball par 0 2, ∃ x : ℕ → Point d,
      (∀ j, x j ∈ (μ j).support) ∧ Tendsto x atTop (𝓝 p) := by
  intro p hp
  have hne (j : ℕ) : (μ j).support.Nonempty := by
    obtain ⟨x, hx, _⟩ := (hμ j).diameter
    exact ⟨x, hx⟩
  choose x hx he using fun j => (μ j).isClosed_support.exists_infDist_eq_dist (hne j) p
  refine ⟨x, hx, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  let b := min (ε / 2) 1
  have hb : 0 < b := by unfold b; positivity
  have hb1 : b ≤ 1 := min_le_right _ _
  have hbe : b < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hnear := eventually_support_near par_homogeneous
    (fun q => by rw [par, zero_sub, gauge_neg]) (fun j => (hμ j).regular)
    hν hw hp.1 hb (support_test_region hp.2 hb1)
  filter_upwards [hnear] with j hj
  obtain ⟨q, hq, hdist⟩ := hj
  rw [dist_comm, ← he j]
  exact (Metric.infDist_le_dist_of_mem hq).trans_lt
    ((support_metric_bound hb hb1 hdist).trans_lt hbe)

/-- A compactly supported test separates the closed inner ball from the
complement of the open outer ball. -/
private theorem support_mass_cutoff (hw : Inputs.WeakOn μ ν (ball par 0 3))
    (hp : p ∈ ball par 0 2) {a b : ℝ} (hab : a < b) (hb : b ≤ 1) :
    ∃ F : Measure (Point d) → ℝ≥0∞, Tendsto (fun j => F (μ j)) atTop (𝓝 (F ν)) ∧
      ∀ ρ : Measure (Point d), ρ.Regular →
        ρ (closedBall par p a) ≤ F ρ ∧ F ρ ≤ ρ (ball par p b) := by
  have ho : IsOpen (ball par p b) :=
    isOpen_Iio.preimage (continuous_gauge.comp (continuous_const.sub continuous_id))
  have hs : closedBall par p a ⊆ ball par p b :=
    fun q hq => (show gauge (par p q) ≤ a from hq).trans_lt hab
  obtain ⟨f, h1, hc, hsub, h01⟩ := exists_continuousMap_one_of_isCompact_subset_isOpen
    (isCompact_closedBall_par p a) ho hs
  have htest : tsupport f ⊆ ball par 0 3 := fun q hq =>
    support_test_region hp hb (show gauge (par p q) < b from hsub hq).le
  refine ⟨fun ρ => ENNReal.ofReal (∫ q, f q ∂ρ),
    ENNReal.tendsto_ofReal (hw f f.continuous hc htest), ?_⟩
  intro ρ hρ
  have hi : Integrable f ρ := f.continuous.integrable_of_hasCompactSupport hc
  have hn : 0 ≤ᵐ[ρ] f := Eventually.of_forall fun q => (h01 q).1
  dsimp only
  rw [ofReal_integral_eq_lintegral_ofReal hi hn]
  constructor
  · rw [← lintegral_indicator_one (isCompact_closedBall_par p a).measurableSet]
    apply lintegral_mono
    intro q
    by_cases hq : q ∈ closedBall par p a
    · have he : f q = 1 := h1 hq
      simp [hq, he]
    · simp [hq]
  · refine le_trans ?_ (lintegral_indicator_one_le (μ := ρ) (ball par p b))
    apply lintegral_mono
    intro q
    by_cases hq : q ∈ ball par p b
    · rw [indicator_of_mem hq, Pi.one_apply, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (h01 q).2
    · have he : f q = 0 := by
        by_contra h
        exact hq (hsub (subset_tsupport _ h))
      simp [hq, he]

/-- Moving support centers yield the original two-sided growth constants.
Both the center perturbation and the cutoff width fit inside an arbitrarily
small change of radius. -/
theorem weakOn_par_bounds_of_tendsto (hμ : ∀ j, ADR par s C (μ j))
    (hd : ∀ j, Below par (μ j) 1) (hν : ν.Regular)
    (hw : Inputs.WeakOn μ ν (ball par 0 3)) {x : ℕ → Point d}
    (hx : ∀ j, x j ∈ (μ j).support) (ht : Tendsto x atTop (𝓝 p))
    (hp : p ∈ ball par 0 2) (hr : 0 < r) (hr1 : r < 1) :
    ENNReal.ofReal (r ^ s / C) ≤ ν (ball par p r) ∧
      ν (ball par p r) ≤ ENNReal.ofReal (C * r ^ s) := by
  have hpow : Tendsto (fun t : ℝ => t ^ s) (𝓝 r) (𝓝 (r ^ s)) :=
    tendsto_id.rpow_const (Or.inl hr.ne')
  constructor
  · have hl : Tendsto (fun t : ℝ => t ^ s) (𝓝[<] r) (𝓝 (r ^ s)) :=
      tendsto_nhdsWithin_of_tendsto_nhds hpow
    apply le_of_tendsto (ENNReal.tendsto_ofReal (hl.div_const C))
    filter_upwards [Ioo_mem_nhdsLT hr] with t ht'
    obtain ⟨b, htb, hbr⟩ := exists_between ht'.2
    obtain ⟨F, hF, hm⟩ := support_mass_cutoff hw hp hbr hr1.le
    refine le_trans (ge_of_tendsto hF ?_) (hm ν hν).2
    filter_upwards [eventually_closedBall_par_subset ht htb] with j hj
    have hsub : ball par (x j) t ⊆ closedBall par p b := fun q hq =>
      hj (show gauge (par (x j) q) < t from hq).le
    have hd' := (hd j).mono (ht'.2.trans hr1).le
    exact ((hμ j).bounds _ (hx j) t ht'.1 hd').1.trans
      ((measure_mono hsub).trans (hm _ (hμ j).regular).1)
  · have hu : Tendsto (fun t : ℝ => t ^ s) (𝓝[>] r) (𝓝 (r ^ s)) :=
      tendsto_nhdsWithin_of_tendsto_nhds hpow
    apply ge_of_tendsto (ENNReal.tendsto_ofReal (hu.const_mul C))
    filter_upwards [Ioo_mem_nhdsGT hr1] with t ht'
    obtain ⟨b, hrb, hbt⟩ := exists_between ht'.1
    obtain ⟨F, hF, hm⟩ := support_mass_cutoff hw hp hrb (hbt.trans ht'.2).le
    have hsub : ball par p r ⊆ closedBall par p r :=
      fun q hq => (show gauge (par p q) < r from hq).le
    refine ((measure_mono hsub).trans (hm ν hν).1).trans (le_of_tendsto hF ?_)
    have hg : Tendsto (fun j => gauge (par (x j) p)) atTop (𝓝 0) := by
      have he : gauge (p - p) = 0 := by simp [gauge]
      rw [← he]
      exact (continuous_gauge.tendsto _).comp (ht.sub tendsto_const_nhds)
    filter_upwards [hg.eventually_lt_const (sub_pos.mpr hbt)] with j hj
    have hsub' : ball par p b ⊆ ball par (x j) t := by
      intro q hq
      exact (par_triangle (x j) p q).trans_lt
        (by linarith [show gauge (par p q) < b from hq])
    exact (hm _ (hμ j).regular).2.trans ((measure_mono hsub').trans
      ((hμ j).bounds _ (hx j) t (hr.trans ht'.1) ((hd j).mono ht'.2.le)).2)

/-- Every convergent subsequence of support points whose limit lies in the
double ball has that limit in the support of the weak limit. -/
theorem weakOn_support_limit (hμ : ∀ j, ADR par s C (μ j))
    (hd : ∀ j, Below par (μ j) 1) (hν : ν.Regular)
    (hw : Inputs.WeakOn μ ν (ball par 0 3)) :
    ∀ σ : ℕ → ℕ, StrictMono σ → ∀ (q : ℕ → Point d) (z : Point d),
      (∀ j, q j ∈ (μ (σ j)).support) → Tendsto q atTop (𝓝 z) →
      z ∈ ball par 0 2 → z ∈ ν.support := by
  intro σ hσ q z hq ht hz
  have hw' : Inputs.WeakOn (μ ∘ σ) ν (ball par 0 3) := by
    intro f hf hc hs
    exact (hw f hf hc hs).comp hσ.tendsto_atTop
  apply (Measure.mem_support_iff_forall _).mpr
  intro S hS
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hS
  let b := min (ε / 2) (1 / 2)
  have hb : 0 < b := by unfold b; positivity
  have hb1 : b < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hbe : b < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hball : ball par z b ⊆ S := by
    intro x hx
    apply hsub
    rw [Metric.mem_ball, dist_comm]
    exact (support_metric_bound hb hb1.le hx).trans_lt hbe
  have hlow := (weakOn_par_bounds_of_tendsto (μ := μ ∘ σ)
    (fun j => hμ (σ j)) (fun j => hd (σ j)) hν hw' hq ht hz hb hb1).1
  have hC := (hμ 0).positive
  exact (ENNReal.ofReal_pos.mpr (by positivity)).trans_le (hlow.trans (measure_mono hball))

/-- The sharp local ADR inequalities hold throughout the double ball. -/
theorem weakOn_par_local_growth (hμ : ∀ j, ADR par s C (μ j))
    (hd : ∀ j, Below par (μ j) 1) (hν : ν.Regular)
    (hw : Inputs.WeakOn μ ν (ball par 0 3)) :
    ∀ p ∈ ν.support ∩ ball par 0 2, ∀ r : ℝ, 0 < r → r < 1 →
      ENNReal.ofReal (r ^ s / C) ≤ ν (ball par p r) ∧
      ν (ball par p r) ≤ ENNReal.ofReal (C * r ^ s) := by
  intro p hp r hr hr1
  obtain ⟨x, hx, ht⟩ := weakOn_support_approx hμ hν hw p hp
  exact weakOn_par_bounds_of_tendsto hμ hd hν hw hx ht hp.2 hr hr1

/-- The two support conclusions supply exactly the hypotheses for passing
the time projection estimate to the limit in the inner unit ball. -/
theorem weakOn_projection_local (hμ : ∀ j, ADR par s C (μ j))
    (hd : ∀ j, Below par (μ j) 1) (hν : ν.Regular)
    (hw : Inputs.WeakOn μ ν (ball par 0 3)) (hproj : ∀ j, Projection (μ j) c) :
    ∀ p ∈ ν.support ∩ ball par 0 1, ∀ r : ℝ, 0 < r → r < 1 →
      ENNReal.ofReal (c * r ^ 2) ≤ volume (Prod.snd '' (ν.support ∩ closedBall par p r)) :=
  projection_limit_local hproj hd (weakOn_support_approx hμ hν hw)
    (weakOn_support_limit hμ hd hν hw)

end Parabolic
