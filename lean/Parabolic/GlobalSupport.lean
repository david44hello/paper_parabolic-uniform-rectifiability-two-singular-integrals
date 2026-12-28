-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Supports

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ : ℕ → Measure (Point d)} {ν : Measure (Point d)}
  {s C c r : ℝ} {p : Point d}

/-- A single compactly supported test compares the mass of a compact set
with the mass of any open neighborhood, along the entire sequence. -/
theorem Inputs.WeakOn.mass_cutoff_global (hw : Inputs.WeakOn μ ν univ)
    {K O : Set (Point d)} (hK : IsCompact K) (ho : IsOpen O) (hsub : K ⊆ O) :
    ∃ F : Measure (Point d) → ℝ≥0∞, Tendsto (fun j => F (μ j)) atTop (𝓝 (F ν)) ∧
      ∀ ρ : Measure (Point d), ρ.Regular → ρ K ≤ F ρ ∧ F ρ ≤ ρ O := by
  obtain ⟨f, h1, hc, hs, h01⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK ho hsub
  refine ⟨fun ρ => ENNReal.ofReal (∫ q, f q ∂ρ),
    ENNReal.tendsto_ofReal (hw f f.continuous hc (subset_univ _)), ?_⟩
  intro ρ hρ
  have hi : Integrable f ρ := f.continuous.integrable_of_hasCompactSupport hc
  have hn : 0 ≤ᵐ[ρ] f := Eventually.of_forall fun q => (h01 q).1
  dsimp only
  rw [ofReal_integral_eq_lintegral_ofReal hi hn]
  constructor
  · rw [← lintegral_indicator_one hK.measurableSet]
    apply lintegral_mono
    intro q
    by_cases hq : q ∈ K
    · have he : f q = 1 := h1 hq
      simp [hq, he]
    · simp [hq]
  · refine le_trans ?_ (lintegral_indicator_one_le (μ := ρ) O)
    apply lintegral_mono
    intro q
    by_cases hq : q ∈ O
    · rw [indicator_of_mem hq, Pi.one_apply, ← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (h01 q).2
    · have he : f q = 0 := by
        by_contra h
        exact hq (hs (subset_tsupport _ h))
      simp [hq, he]

/-- Nearest support points converge along the full sequence. No diameter
divergence hypothesis is needed for this direction. -/
theorem weakOn_support_approx_global (hμ : ∀ j, ADR par s C (μ j)) (hν : ν.Regular)
    (hw : Inputs.WeakOn μ ν univ) :
    ∀ p ∈ ν.support, ∃ x : ℕ → Point d,
      (∀ j, x j ∈ (μ j).support) ∧ Tendsto x atTop (𝓝 p) := by
  intro p hp
  have hne (j : ℕ) : (μ j).support.Nonempty := by
    obtain ⟨x, hx, _⟩ := (hμ j).diameter
    exact ⟨x, hx⟩
  choose x hx he using fun j => (μ j).isClosed_support.exists_infDist_eq_dist (hne j) p
  refine ⟨x, hx, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  obtain ⟨F, ht, hF⟩ := hw.mass_cutoff_global (isCompact_closedBall p (ε / 2))
    Metric.isOpen_ball (Metric.closedBall_subset_ball (half_lt_self hε))
  have hpos : 0 < F ν :=
    ((Measure.mem_support_iff_forall p).mp hp _
      (Metric.closedBall_mem_nhds p (half_pos hε))).trans_le (hF ν hν).1
  filter_upwards [ht.eventually_const_lt hpos] with j hj
  obtain ⟨y, hy, hys⟩ :=
    Measure.nonempty_inter_support_of_pos (hj.trans_le (hF _ (hμ j).regular).2)
  rw [dist_comm, ← he j]
  exact (Metric.infDist_le_dist_of_mem hys).trans_lt ((dist_comm _ _).trans_lt hy)

private theorem global_radial_cutoff (hw : Inputs.WeakOn μ ν univ)
    (p : Point d) {a b : ℝ} (hab : a < b) :
    ∃ F : Measure (Point d) → ℝ≥0∞, Tendsto (fun j => F (μ j)) atTop (𝓝 (F ν)) ∧
      ∀ ρ : Measure (Point d), ρ.Regular →
        ρ (closedBall par p a) ≤ F ρ ∧ F ρ ≤ ρ (ball par p b) := by
  apply hw.mass_cutoff_global (isCompact_closedBall_par p a)
  · exact isOpen_Iio.preimage (continuous_gauge.comp (continuous_const.sub continuous_id))
  · exact fun q hq => (show gauge (par p q) ≤ a from hq).trans_lt hab

/-- At each comparison radius the approximating ADR bounds hold eventually.
The center and the cutoff width can therefore be perturbed before taking the
limit from either side of the desired radius. -/
theorem weakOn_par_bounds_below {R : ℝ} (hμ : ∀ j, ADR par s C (μ j))
    (hd : ∀ᶠ j in atTop, Below par (μ j) R) (hν : ν.Regular)
    (hw : Inputs.WeakOn μ ν univ) {x : ℕ → Point d}
    (hx : ∀ j, x j ∈ (μ j).support) (ht : Tendsto x atTop (𝓝 p))
    (hr : 0 < r) (hrR : r < R) :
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
    obtain ⟨F, hF, hm⟩ := global_radial_cutoff hw p hbr
    refine le_trans (ge_of_tendsto hF ?_) (hm ν hν).2
    filter_upwards [eventually_closedBall_par_subset ht htb, hd] with j hj hd'
    have hsub : ball par (x j) t ⊆ closedBall par p b := fun q hq =>
      hj (show gauge (par (x j) q) < t from hq).le
    exact ((hμ j).bounds _ (hx j) t ht'.1 (hd'.mono (ht'.2.trans hrR).le)).1.trans
      ((measure_mono hsub).trans (hm _ (hμ j).regular).1)
  · have hu : Tendsto (fun t : ℝ => t ^ s) (𝓝[>] r) (𝓝 (r ^ s)) :=
      tendsto_nhdsWithin_of_tendsto_nhds hpow
    apply ge_of_tendsto (ENNReal.tendsto_ofReal (hu.const_mul C))
    filter_upwards [Ioo_mem_nhdsGT hrR] with t ht'
    have hrt : r < t := ht'.1
    obtain ⟨b, hrb, hbt⟩ := exists_between hrt
    obtain ⟨F, hF, hm⟩ := global_radial_cutoff hw p hrb
    have hsub : ball par p r ⊆ closedBall par p r :=
      fun q hq => (show gauge (par p q) < r from hq).le
    refine ((measure_mono hsub).trans (hm ν hν).1).trans (le_of_tendsto hF ?_)
    have hg : Tendsto (fun j => gauge (par (x j) p)) atTop (𝓝 0) := by
      have he : gauge (p - p) = 0 := by simp [gauge]
      rw [← he]
      exact (continuous_gauge.tendsto _).comp (ht.sub tendsto_const_nhds)
    filter_upwards [hg.eventually_lt_const (sub_pos.mpr hbt), hd] with j hj hd'
    have hsub' : ball par p b ⊆ ball par (x j) t := by
      intro q hq
      exact (par_triangle (x j) p q).trans_lt
        (by linarith [show gauge (par p q) < b from hq])
    exact (hm _ (hμ j).regular).2.trans ((measure_mono hsub').trans
      ((hμ j).bounds _ (hx j) t (hr.trans hrt) (hd'.mono ht'.2.le)).2)

theorem weakOn_par_global_bounds_of_tendsto (hμ : ∀ j, ADR par s C (μ j))
    (hd : ∀ R : ℝ, ∀ᶠ j in atTop, Below par (μ j) R) (hν : ν.Regular)
    (hw : Inputs.WeakOn μ ν univ) {x : ℕ → Point d}
    (hx : ∀ j, x j ∈ (μ j).support) (ht : Tendsto x atTop (𝓝 p))
    (hr : 0 < r) :
    ENNReal.ofReal (r ^ s / C) ≤ ν (ball par p r) ∧
      ν (ball par p r) ≤ ENNReal.ofReal (C * r ^ s) :=
  weakOn_par_bounds_below hμ (hd (r+1)) hν hw hx ht hr (lt_add_one _)

theorem weakOn_adr_of_positive_diameter (hμ : ∀ j, ADR par s C (μ j)) (hν : ν.Regular)
    (hw : Inputs.WeakOn μ ν univ) (hd : Below par ν 0) : ADR par s C ν := by
  have ha := weakOn_support_approx_global hμ hν hw
  refine ⟨hν,hd,(hμ 0).positive,?_⟩
  intro p hp r hr hbelow
  obtain ⟨x,hx,ht⟩ := ha p hp
  obtain ⟨u,hu,v,hv,hlt⟩ := hbelow
  obtain ⟨R,hrR,hR⟩ := exists_between hlt
  have hdR : Below par ν R := ⟨u,hu,v,hv,hR⟩
  exact weakOn_par_bounds_below hμ (hdR.eventually_par_of_support_approx ha) hν hw hx ht hr hrR

/-- All subsequential limits of support points belong to the limiting support. -/
theorem weakOn_support_limit_global (hμ : ∀ j, ADR par s C (μ j))
    (hd : ∀ R : ℝ, ∀ᶠ j in atTop, Below par (μ j) R) (hν : ν.Regular)
    (hw : Inputs.WeakOn μ ν univ) :
    ∀ σ : ℕ → ℕ, StrictMono σ → ∀ (q : ℕ → Point d) (z : Point d),
      (∀ j, q j ∈ (μ (σ j)).support) → Tendsto q atTop (𝓝 z) → z ∈ ν.support := by
  intro σ hσ q z hq ht
  have hw' : Inputs.WeakOn (μ ∘ σ) ν univ :=
    fun f hf hc hs => (hw f hf hc hs).comp hσ.tendsto_atTop
  have hd' : ∀ R : ℝ, ∀ᶠ j in atTop, Below par ((μ ∘ σ) j) R :=
    fun R => hσ.tendsto_atTop.eventually (hd R)
  apply (Measure.mem_support_iff_forall _).mpr
  intro S hS
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp hS
  let b := min (ε / 2) 1
  have hb : 0 < b := by unfold b; positivity
  have hb4 : b ≤ 4 := (min_le_right _ _).trans (by norm_num)
  have hbe : b < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hball : ball par z b ⊆ S := by
    intro y hy
    have h : gauge (z - y) < b := hy
    have hdist := Metric.mem_closedBall.mp (box_of_small_gauge hb hb4 h.le)
    apply hsub
    rw [Metric.mem_ball, dist_comm, dist_eq_norm, ← dist_zero_right (z - y)]
    exact hdist.trans_lt hbe
  have hlow := (weakOn_par_global_bounds_of_tendsto (μ := μ ∘ σ)
    (fun j => hμ (σ j)) hd' hν hw' hq ht hb).1
  have hC := (hμ 0).positive
  exact (ENNReal.ofReal_pos.mpr (by positivity)).trans_le (hlow.trans (measure_mono hball))

/-- Both bounds hold for every positive radius with the original constant. -/
theorem weakOn_par_global_growth (hμ : ∀ j, ADR par s C (μ j))
    (hd : ∀ R : ℝ, ∀ᶠ j in atTop, Below par (μ j) R) (hν : ν.Regular)
    (hw : Inputs.WeakOn μ ν univ) :
    ∀ p ∈ ν.support, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (r ^ s / C) ≤ ν (ball par p r) ∧
      ν (ball par p r) ≤ ENNReal.ofReal (C * r ^ s) := by
  intro p hp r hr
  obtain ⟨x, hx, ht⟩ := weakOn_support_approx_global hμ hν hw p hp
  exact weakOn_par_global_bounds_of_tendsto hμ hd hν hw hx ht hr

theorem weakOn_projection_global (hμ : ∀ j, ADR par s C (μ j))
    (hd : ∀ R : ℝ, ∀ᶠ j in atTop, Below par (μ j) R) (hν : ν.Regular)
    (hw : Inputs.WeakOn μ ν univ) (hproj : ∀ j, Projection (μ j) c) :
    Projection ν c :=
  projection_limit hproj (weakOn_support_approx_global hμ hν hw)
    (weakOn_support_limit_global hμ hd hν hw)

/-- Global growth at even one support point rules out bounded support in
positive dimension. Otherwise one ball of finite mass contains the support
while the lower bounds for larger balls diverge. -/
theorem below_of_global_growth (hs : 0 < s) (hC : 0 < C) (hp : p ∈ ν.support)
    (hg : ∀ r : ℝ, 0 < r → ENNReal.ofReal (r ^ s / C) ≤ ν (ball par p r) ∧
      ν (ball par p r) ≤ ENNReal.ofReal (C * r ^ s)) :
    ∀ R : ℝ, Below par ν R := by
  intro R
  by_contra h
  let t := max R 0 + 1
  have ht : 0 < t := by unfold t; positivity
  have hRt : R < t := (le_max_left _ _).trans_lt (lt_add_one _)
  have hsub : ν.support ⊆ ball par p t := by
    intro q hq
    have hle : gauge (par p q) ≤ R :=
      le_of_not_gt fun hgt => h ⟨p, hp, q, hq, hgt⟩
    exact hle.trans_lt hRt
  have hmass : ν univ ≤ ENNReal.ofReal (C * t ^ s) := by
    refine le_trans (measure_mono_ae ?_) (hg t ht).2
    filter_upwards [Measure.support_mem_ae (μ := ν)] with q hq
    exact fun _ => hsub hq
  obtain ⟨r, hr, hlarge⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((tendsto_rpow_atTop hs).eventually (eventually_gt_atTop (C * t ^ s * C)))).exists
  have hle := (hg r hr).1.trans ((measure_mono (subset_univ _)).trans hmass)
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ C * t ^ s)).mp hle
  exact hlarge.not_ge ((div_le_iff₀ hC).mp hreal)

theorem weakOn_par_global_below (hs : 0 < s) (hμ : ∀ j, ADR par s C (μ j))
    (hd : ∀ R : ℝ, ∀ᶠ j in atTop, Below par (μ j) R) (hν : ν.Regular)
    (hw : Inputs.WeakOn μ ν univ) (hz : 0 ∈ ν.support) :
    ∀ R : ℝ, Below par ν R :=
  below_of_global_growth hs (hμ 0).positive hz (weakOn_par_global_growth hμ hd hν hw 0 hz)

theorem weakOn_par_global_adr (hs : 0 < s) (hμ : ∀ j, ADR par s C (μ j))
    (hd : ∀ R : ℝ, ∀ᶠ j in atTop, Below par (μ j) R) (hν : ν.Regular)
    (hw : Inputs.WeakOn μ ν univ) (hz : 0 ∈ ν.support) :
    ADR par s C ν :=
  ⟨hν, weakOn_par_global_below hs hμ hd hν hw hz 0, (hμ 0).positive,
    fun p hp r hr _ => weakOn_par_global_growth hμ hd hν hw p hp r hr⟩

/-- For normalized sequences the common support point zero survives in the limit. -/
theorem weakOn_zero_mem_support_global (hμ : ∀ j, ADR par s C (μ j))
    (hd : ∀ R : ℝ, ∀ᶠ j in atTop, Below par (μ j) R) (hν : ν.Regular)
    (hw : Inputs.WeakOn μ ν univ) (hz : ∀ j, 0 ∈ (μ j).support) :
    0 ∈ ν.support :=
  weakOn_support_limit_global hμ hd hν hw id strictMono_id (fun _ => 0) 0 hz tendsto_const_nhds

end Parabolic
