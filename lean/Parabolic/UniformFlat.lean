-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.PullFlat

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology ENNReal
noncomputable section
namespace Parabolic

variable {d k : ℕ} {s C ε b : ℝ} {μ ν : Measure (Point d)} {ρ : ℕ → Measure (Point d)}

/-- A strict closed-ball witness with clearance inside the unit ball. -/
def InsideFlat (μ : Measure (Point d)) (k : ℕ) (ε : ℝ) : Prop :=
  ∃ y ∈ μ.support, ∃ r : ℝ, 0 < r ∧ gauge (par 0 y) + 2*r < 1 ∧
    ∃ (a : Space d) (V : Submodule ℝ (Space d)), Module.finrank ℝ V = k ∧
      ∃ e : ℝ, e < ε*r ∧ ∀ q ∈ μ.support ∩ closedBall par y r, spatialDistance a V q ≤ e

/-- The quantitative version used on the normalized measures. -/
def InsideFlatAtLeast (μ : Measure (Point d)) (k : ℕ) (ε b : ℝ) : Prop :=
  ∃ y ∈ μ.support, ∃ r : ℝ, b ≤ r ∧ gauge (par 0 y) + 2*r < 1 ∧
    ∃ (a : Space d) (V : Submodule ℝ (Space d)), Module.finrank ℝ V = k ∧
      ∃ e : ℝ, e < ε*r ∧ ∀ q ∈ μ.support ∩ closedBall par y r, spatialDistance a V q ≤ e

theorem InsideFlatAtLeast.mono (h : InsideFlatAtLeast μ k ε b) {b' : ℝ} (hb : b' ≤ b) :
    InsideFlatAtLeast μ k ε b' := by
  obtain ⟨y, hy, r, hr, hw⟩ := h
  exact ⟨y, hy, r, hb.trans hr, hw⟩

/-- With global weak convergence, a fixed lower bound on the diameters
suffices for support limits everywhere. Only radii less than one are tested. -/
theorem weakOn_support_limit_below_one (hρ : ∀ i, ADR par s C (ρ i))
    (hd : ∀ i, Below par (ρ i) 1) (hν : ν.Regular) (hw : Inputs.WeakOn ρ ν univ) :
    ∀ φ : ℕ → ℕ, StrictMono φ → ∀ (q : ℕ → Point d) (z : Point d),
      (∀ i, q i ∈ (ρ (φ i)).support) → Tendsto q atTop (𝓝 z) → z ∈ ν.support := by
  intro φ hφ q z hq ht
  have hw' : Inputs.WeakOn (ρ ∘ φ) ν univ :=
    fun f hf hc hs => (hw f hf hc hs).comp hφ.tendsto_atTop
  apply (Measure.mem_support_iff_forall z).mpr
  intro S hS
  obtain ⟨η, hη, hsub⟩ := Metric.mem_nhds_iff.mp hS
  let r := min (η / 2) (1 / 2)
  have hr : 0 < r := by unfold r; positivity
  have hr1 : r < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hrη : r < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  have hball : ball par z r ⊆ S := by
    intro y hy
    have h : gauge (z - y) < r := hy
    have hdist := Metric.mem_closedBall.mp (box_of_small_gauge hr (by linarith) h.le)
    apply hsub
    rw [Metric.mem_ball, dist_comm, dist_eq_norm, ← dist_zero_right (z - y)]
    exact hdist.trans_lt hrη
  have hlow := (weakOn_par_bounds_below (μ := ρ ∘ φ) (fun i => hρ (φ i))
    (Eventually.of_forall fun i => hd (φ i)) hν hw' hq ht hr hr1).1
  have hC := (hρ 0).positive
  exact (ENNReal.ofReal_pos.mpr (by positivity)).trans_le (hlow.trans (measure_mono hball))

/-- The limit's radius works on a whole tail, including the strict
clearance after perturbing the center. -/
theorem InsideFlat.eventually_atLeast (hf : InsideFlat ν k ε)
    (hρ : ∀ i, ADR par s C (ρ i)) (hd : ∀ i, Below par (ρ i) 1)
    (hν : ν.Regular) (hw : Inputs.WeakOn ρ ν univ) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ i in atTop, InsideFlatAtLeast (ρ i) k ε b := by
  obtain ⟨p, hp, r, hr, hin, a, V, hk, e, he, hflat⟩ := hf
  obtain ⟨x, hx, ht⟩ := weakOn_support_approx_global hρ hν hw p hp
  obtain ⟨e', hle, hlt⟩ := exists_between he
  have hfit := eventually_flat_closedBall
    (weakOn_support_limit_below_one hρ hd hν hw) ht hle hflat
  have hc : Continuous (fun z : Point d => gauge (par 0 z) + 2*r) :=
    (continuous_gauge.comp (continuous_const.sub continuous_id)).add continuous_const
  refine ⟨r, hr, ?_⟩
  filter_upwards [hfit, ((hc.tendsto p).comp ht).eventually_lt_const hin] with i hi hi'
  exact ⟨x i, hx i, r, le_rfl, hi', a, V, hk, e', hlt, hi⟩

theorem InsideFlatAtLeast.pull (p : Point d) {R : ℝ} (hR : 0 < R)
    (h : InsideFlatAtLeast (normalizeMeasure par s μ p R) k ε b) :
    ∃ y ∈ μ.support, ∃ r : ℝ, b * R ≤ r ∧ ball par y (2*r) ⊆ ball par p R ∧
      ∃ (a : Space d) (V : Submodule ℝ (Space d)), Module.finrank ℝ V = k ∧
        ∃ e : ℝ, e < ε*r ∧ ∀ q ∈ μ.support ∩ ball par y r, spatialDistance a V q ≤ e := by
  obtain ⟨z, hz, r, hr, hin, a, V, hk, e, he, hflat⟩ := h
  obtain ⟨y, hy, t, ht, hw⟩ :=
    pull_flat_inside_unit hR hz (flat_closedBall_subset hin) hk he hflat
  exact ⟨y, hy, t, (mul_le_mul_of_nonneg_right hr hR.le).trans ht, hw⟩

section Compactness

variable (P : Measure (Point d) → Prop)
  (hlim : ∀ ρ : ℕ → Measure (Point d),
    (∀ i, ADR par s C (ρ i)) → (∀ i, P (ρ i)) → (∀ i, 0 ∈ (ρ i).support) →
    (∀ i, Below par (ρ i) 1) →
    ∃ (φ : ℕ → ℕ) (ν : Measure (Point d)), StrictMono φ ∧ ν.Regular ∧
      Inputs.WeakOn (ρ ∘ φ) ν univ ∧ ∀ ε : ℝ, 0 < ε → InsideFlat ν k ε)
include hlim

/-- For a fixed tolerance, a common positive witness radius lower bound
works for all normalized measures in the class. -/
theorem uniform_inside_flat (hε : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ μ : Measure (Point d), ADR par s C μ → P μ →
      0 ∈ μ.support → Below par μ 1 → InsideFlatAtLeast μ k ε b := by
  let u := fun i : ℕ => 1 / ((i : ℝ) + 1)
  have hu (i) : 0 < u i := by unfold u; positivity
  have ht : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  by_contra hn
  have hbad (i : ℕ) : ∃ μ : Measure (Point d), ADR par s C μ ∧ P μ ∧
      0 ∈ μ.support ∧ Below par μ 1 ∧ ¬InsideFlatAtLeast μ k ε (u i) := by
    by_contra! hall
    exact hn ⟨u i, hu i, hall⟩
  choose ρ hρ hP hz hd hfail using hbad
  obtain ⟨φ, ν, hφ, hν, hw, hf⟩ := hlim ρ hρ hP hz hd
  obtain ⟨b, hb, he⟩ := (hf ε hε).eventually_atLeast (ρ := ρ ∘ φ)
    (fun i => hρ (φ i)) (fun i => hd (φ i)) hν hw
  obtain ⟨i, hi, hi'⟩ := (he.and ((ht.comp hφ.tendsto_atTop).eventually_lt_const hb)).exists
  exact hfail (φ i) (hi.mono hi'.le)

/-- Compactness of normalized sequences and preservation of the class under
normalization give a single relative-radius function for every support ball. -/
theorem uniform_flat_of_compactness
    (hnorm : ∀ μ : Measure (Point d), ADR par s C μ → P μ → ∀ p ∈ μ.support,
      ∀ R : ℝ, 0 < R → Below par μ R → P (normalizeMeasure par s μ p R)) :
    ∃ c : ℝ → ℝ, (∀ ε : ℝ, 0 < ε → 0 < c ε) ∧ ∀ μ : Measure (Point d), ADR par s C μ → P μ → Flat μ k c := by
  choose! c hc hfit using fun ε (hε : 0 < ε) => uniform_inside_flat P hlim hε
  refine ⟨c, hc, ?_⟩
  intro μ hμ hP
  refine ⟨hc, ?_⟩
  intro ε hε p hp R hR hb
  obtain ⟨hadr, hz, hd⟩ := hμ.normalize_at par_homogeneous hp hR hb
  have hw := hfit ε hε (normalizeMeasure par s μ p R) hadr
    (hnorm μ hμ hP p hp R hR hb) hz hd
  exact hw.pull p hR

end Compactness
end Parabolic
