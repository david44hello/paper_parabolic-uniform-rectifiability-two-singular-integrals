-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Exclusion
public import Parabolic.ScalarTest
public import Parabolic.LimitKernel
public import Parabolic.EvenLimit
public import Parabolic.Restrict

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
noncomputable section
namespace Parabolic
variable {d : ℕ} {δ : Diff d}

/-- Recover a weakly convergent subsequence by retaining the masses alongside the
normalized probability measures. All measures are supported in the same compact set. -/
theorem finite_subsequence {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    (μ : ℕ → FiniteMeasure X) {K : Set X} (hK : IsCompact K) {M : ℝ≥0}
    (hb : ∀ j, (μ j).mass ≤ M) (hn : ∀ j, μ j ≠ 0) (hs : ∀ j, μ j Kᶜ = 0) :
    ∃ (ν : FiniteMeasure X) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun j => μ (φ j)) atTop (𝓝 ν) := by
  let pairs := fun j => ((μ j).mass, (μ j).normalize)
  have hcomp := isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
    (K := fun _ => K) (u := fun _ => 0) tendsto_const_nhds (fun _ => hK)
    (Or.inr monotone_const)
  have hprod := (isCompact_Icc (a := (0 : ℝ≥0)) (b := M)).prod hcomp
  have hmem : ∀ j, pairs j ∈ Icc (0 : ℝ≥0) M ×ˢ
      {ρ : ProbabilityMeasure X | ∀ _ : ℕ, ρ Kᶜ ≤ 0} := by
    intro j
    refine ⟨⟨bot_le,hb j⟩,?_⟩
    intro _
    change (μ j).normalize Kᶜ ≤ 0
    rw [FiniteMeasure.normalize_eq_of_ne_zero _ (hn j), hs j, mul_zero]
  obtain ⟨q,_,φ,hφ,hl⟩ := hprod.isSeqCompact hmem
  refine ⟨q.1 • q.2.toFiniteMeasure, φ, hφ, ?_⟩
  have hcont : Continuous (fun t : ℝ≥0 × ProbabilityMeasure X => t.1 • t.2.toFiniteMeasure) :=
    continuous_fst.smul (ProbabilityMeasure.toFiniteMeasure_continuous.comp continuous_snd)
  have ht := (hcont.tendsto q).comp hl
  refine ht.congr' (Eventually.of_forall ?_)
  intro j
  exact (μ (φ j)).self_eq_mass_smul_normalize.symm

theorem weakOn_of_restrict {X : Set (Point d)} {μ : ℕ → Measure (Point d)}
    {ρ : ℕ → FiniteMeasure (Point d)} {ν : FiniteMeasure (Point d)}
    (hρ : ∀ j, (ρ j : Measure (Point d)) = (μ j).restrict X)
    (ht : Tendsto ρ atTop (𝓝 ν)) :
    Inputs.WeakOn μ (ν : Measure (Point d)) X := by
  intro f hf hc hsub
  let F : CompactlySupportedContinuousMap (Point d) ℝ := ⟨⟨f,hf⟩,hc⟩
  have hz : ∀ x ∉ X, f x = 0 := by
    intro x hx
    by_contra hne
    exact hx (hsub (subset_tsupport f hne))
  have h := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp ht F.toBoundedContinuousFunction
  refine h.congr' (Eventually.of_forall ?_)
  intro j
  change (∫ x, f x ∂(ρ j : Measure (Point d))) = ∫ x, f x ∂μ j
  rw [hρ j, setIntegral_eq_integral_of_forall_compl_eq_zero hz]

/-- At radii at most four, the parabolic ball at zero lies in the
ordinary product closed ball of the same radius. -/
theorem box_of_small_gauge {p : Point d} {R : ℝ} (hR : 0 < R) (hle : R ≤ 4)
    (hp : gauge p ≤ R) : p ∈ Metric.closedBall (0 : Point d) R := by
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  refine ⟨(spatial_le_gauge _).trans hp, ?_⟩
  have h := pow_le_pow_left₀ (show 0 ≤ gauge p from Real.sqrt_nonneg _) hp 4
  rw [gauge_fourth] at h
  apply le_of_sq_le_sq _ hR.le
  rw [sq_abs]
  have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR.le hle 2) (sq_nonneg R)
  nlinarith [show 0 ≤ ‖p.1‖^4 by positivity]


/-- A normalized sequence with uniform upper growth and a noncollapsing center
has a subsequential limit in the triple ball, with the origin still in its support. -/
theorem normalized_subsequence_operators (hδ : Homogeneous δ)
    (h0 : ∀ p : Point d, gauge (δ 0 p) = gauge p)
    {s C : ℝ} (hs : 0 < s) (hC : 0 < C)
    {μ : ℕ → Measure (Point d)} (hμ : ∀ j, ADR δ s C (μ j))
    (hz : ∀ j, 0 ∈ (μ j).support)
    (hdiam : ∀ j, Below δ (μ j) 1) :
    ∃ (ν : Measure (Point d)) (φ : ℕ → ℕ), StrictMono φ ∧ ν.Regular ∧
      0 ∈ ν.support ∧ Inputs.WeakOn (μ ∘ φ) ν (ball δ 0 3) ∧
      (∀ M : ℝ, 0 ≤ M → (∀ i, Annular δ (μ i) (scalar s) M) →
        Annular δ ν (scalar s) M) ∧
      (∀ M : ℝ, 0 ≤ M → (∀ i, Annular δ (μ i) (evenHeat s) M) →
        Annular δ ν (evenHeat s) M) := by
  let B := ball δ 0 3
  have hsub : B ⊆ Metric.closedBall (0 : Point d) 3 := by
    intro p hp
    apply box_of_small_gauge (by norm_num) (by norm_num)
    rw [← h0]
    exact (show gauge (δ 0 p) < 3 from hp).le
  obtain ⟨A,hA,hupper⟩ := hδ.upper_growth hs.le hC
  have hb (j : ℕ) : μ j B ≤ ENNReal.ofReal (A * (3:ℝ)^s) :=
    hupper (μ j) (hμ j) 0 (hz j) 3 (by norm_num)
  let ρ : ℕ → FiniteMeasure (Point d) := fun j =>
    ⟨(μ j).restrict B, ⟨by
      rw [Measure.restrict_apply_univ]
      exact (hb j).trans_lt ENNReal.ofReal_lt_top⟩⟩
  have hmass (j : ℕ) : (ρ j).mass ≤ (ENNReal.ofReal (A * (3:ℝ)^s)).toNNReal := by
    rw [← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass, ENNReal.coe_toNNReal ENNReal.ofReal_ne_top]
    change (μ j).restrict B univ ≤ _
    rw [Measure.restrict_apply_univ]
    exact hb j
  have hpos (j : ℕ) : ρ j ≠ 0 := by
    apply (FiniteMeasure.mass_ne_zero_iff (ρ j)).mp
    intro he
    have hzero : (μ j).restrict B univ = 0 := by
      change (ρ j : Measure (Point d)) univ = 0
      rw [← FiniteMeasure.ennreal_mass, he]
      simp
    rw [Measure.restrict_apply_univ] at hzero
    have hne : B ∈ 𝓝 (0 : Point d) := Filter.mem_of_superset hδ.unit_nhds
      (fun _ h => lt_trans (show _ < (1:ℝ) from h) (by norm_num))
    exact ((Measure.mem_support_iff_forall _).mp (hz j) B hne).ne' hzero
  have hsupp (j : ℕ) : ρ j (Metric.closedBall 0 3)ᶜ = 0 := by
    rw [FiniteMeasure.coeFn_def]
    change ((μ j).restrict B (Metric.closedBall 0 3)ᶜ).toNNReal = 0
    rw [Measure.restrict_apply measurableSet_closedBall.compl,
      Set.disjoint_iff_inter_eq_empty.mp (disjoint_compl_left.mono_right hsub), measure_empty]
    simp
  obtain ⟨ν,φ,hφ,ht⟩ := finite_subsequence ρ (isCompact_closedBall 0 3) hmass hpos hsupp
  have hpass (M : ℝ) (hM : 0 ≤ M) (h : ∀ i, Annular δ (μ i) (scalar s) M) :
      Annular δ (ν : Measure (Point d)) (scalar s) M := by
    have hB : MeasurableSet B := measurableSet_gauge_mem hδ.continuous.measurable measurableSet_Iio _
    exact scalar_annular_of_tendsto hδ hs hM ht fun i => (h (φ i)).restrict hB
  have hheat (M : ℝ) (hM : 0 ≤ M) (h : ∀ i, Annular δ (μ i) (evenHeat s) M) :
      Annular δ (ν : Measure (Point d)) (evenHeat s) M := by
    have hB : MeasurableSet B := measurableSet_gauge_mem hδ.continuous.measurable measurableSet_Iio _
    exact annular_of_tendsto_of_extension hδ (EvenLimit.heat_extension hs) hM ht
      fun i => (h (φ i)).restrict hB
  refine ⟨ν,φ,hφ,by infer_instance,?_,weakOn_of_restrict (fun _ => rfl) ht,hpass,hheat⟩
  apply (Measure.mem_support_iff_forall _).mpr
  intro U hu
  obtain ⟨r,hr,hrU⟩ := Metric.mem_nhds_iff.mp hu
  let a := min (r/2) 1
  have ha : 0 < a := by unfold a; positivity
  have ha1 : a ≤ 1 := min_le_right _ _
  have har : a < r := (min_le_left _ _).trans_lt (by linarith)
  let F := Metric.closedBall (0 : Point d) a
  have hFU : F ⊆ U := (Metric.closedBall_subset_ball har).trans hrU
  have hsmall (j : ℕ) : ENNReal.ofReal (a ^ s / C) ≤ (ρ (φ j) : Measure (Point d)) F := by
    change _ ≤ (μ (φ j)).restrict B F
    rw [Measure.restrict_apply measurableSet_closedBall]
    refine ((hμ _).bounds _ (hz _) a ha ((hdiam _).mono ha1)).1.trans (measure_mono ?_)
    intro p hp
    have hgp : gauge (δ 0 p) < a := hp
    exact ⟨box_of_small_gauge ha (by linarith) (by rw [← h0]; exact hgp.le),
      hgp.trans (by linarith : a < 3)⟩
  have hclosed := FiniteMeasure.limsup_measure_closed_le_of_tendsto ht
    (show IsClosed F from Metric.isClosed_closedBall)
  have hl : ENNReal.ofReal (a ^ s / C) ≤ (ν : Measure (Point d)) F :=
    (le_limsup_of_frequently_le (Eventually.of_forall hsmall).frequently).trans hclosed
  exact (ENNReal.ofReal_pos.mpr (by positivity)).trans_le (hl.trans (measure_mono hFU))

theorem normalized_subsequence_annular (hδ : Homogeneous δ)
    (h0 : ∀ p : Point d, gauge (δ 0 p) = gauge p)
    {s C : ℝ} (hs : 0 < s) (hC : 0 < C)
    {μ : ℕ → Measure (Point d)} (hμ : ∀ j, ADR δ s C (μ j))
    (hz : ∀ j, 0 ∈ (μ j).support)
    (hdiam : ∀ j, Below δ (μ j) 1) :
    ∃ (ν : Measure (Point d)) (φ : ℕ → ℕ), StrictMono φ ∧ ν.Regular ∧
      0 ∈ ν.support ∧ Inputs.WeakOn (μ ∘ φ) ν (ball δ 0 3) ∧
      ∀ M : ℝ, 0 ≤ M → (∀ i, Annular δ (μ i) (scalar s) M) →
        Annular δ ν (scalar s) M := by
  obtain ⟨ν,φ,hφ,hν,hn,hw,hq,_⟩ := normalized_subsequence_operators hδ h0 hs hC hμ hz hdiam
  exact ⟨ν,φ,hφ,hν,hn,hw,hq⟩

theorem normalized_subsequence (hδ : Homogeneous δ)
    (h0 : ∀ p : Point d, gauge (δ 0 p) = gauge p)
    {s C : ℝ} (hs : 0 < s) (hC : 0 < C)
    {μ : ℕ → Measure (Point d)} (hμ : ∀ j, ADR δ s C (μ j))
    (hz : ∀ j, 0 ∈ (μ j).support)
    (hdiam : ∀ j, Below δ (μ j) 1) :
    ∃ (ν : Measure (Point d)) (φ : ℕ → ℕ), StrictMono φ ∧ ν.Regular ∧
      0 ∈ ν.support ∧ Inputs.WeakOn (μ ∘ φ) ν (ball δ 0 3) := by
  obtain ⟨ν,φ,hφ,hr,hn,hw,_⟩ := normalized_subsequence_annular hδ h0 hs hC hμ hz hdiam
  exact ⟨ν,φ,hφ,hr,hn,hw⟩

end Parabolic
