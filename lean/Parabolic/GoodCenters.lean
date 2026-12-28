-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeatTest

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section
namespace Parabolic

variable {d : ℕ} {ρ : ℕ → Measure (Point d)} {ν : Measure (Point d)}
  {G : ℕ → Set (Point d)} {s C M : ℝ}

/-- A neighborhood of a limit support point eventually has positive mass
on the good sets. Only the discarded mass in one fixed ball is needed. -/
theorem Inputs.WeakOn.eventually_pos_inter_good (hw : Inputs.WeakOn ρ ν univ)
    (hρ : ∀ j, (ρ j).Regular) (hν : ν.Regular)
    (hbad : ∀ R : ℝ, 0 < R →
      Tendsto (fun j => ρ j (ball par 0 R \ G j)) atTop (𝓝 0))
    {p : Point d} (hp : p ∈ ν.support) {O : Set (Point d)} (ho : IsOpen O) (hpo : p ∈ O) :
    ∀ᶠ j in atTop, 0 < ρ j (O ∩ G j) := by
  let R := gauge (par 0 p) + 1
  have hR : 0 < R := add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) zero_lt_one
  have hpR : p ∈ ball par 0 R := by
    change gauge (par 0 p) < gauge (par 0 p) + 1
    exact lt_add_one _
  have hball : IsOpen (ball (par : Diff d) 0 R) :=
    isOpen_Iio.preimage (continuous_gauge.comp (continuous_const.sub continuous_id))
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp (ho.inter hball) p ⟨hpo, hpR⟩
  obtain ⟨F, ht, hF⟩ := hw.mass_cutoff_global (isCompact_closedBall p (ε / 2))
    (ho.inter hball) ((Metric.closedBall_subset_ball (half_lt_self hε)).trans hsub)
  have hpos : 0 < F ν :=
    ((Measure.mem_support_iff_forall p).mp hp _
      (Metric.closedBall_mem_nhds p (half_pos hε))).trans_le (hF ν hν).1
  filter_upwards [(hbad R hR).eventually_lt ht hpos] with j hj
  apply pos_of_ne_zero
  intro hz
  have hcover : O ∩ ball par 0 R ⊆ (O ∩ G j) ∪ (ball par 0 R \ G j) := by
    intro q hq
    by_cases hqG : q ∈ G j
    · exact Or.inl ⟨hq.1, hqG⟩
    · exact Or.inr ⟨hq.2, hqG⟩
  apply hj.not_ge
  refine (hF _ (hρ j)).2.trans ((measure_mono hcover).trans ?_)
  exact (measure_union_le _ _).trans (by rw [hz, zero_add])

/-- Choose a nearest good center at every index. The same sequence works
for every annular test at the limit point. -/
theorem weakOn_good_centers (hρ : ∀ j, ADR par s C (ρ j)) (hν : ν.Regular)
    (hw : Inputs.WeakOn ρ ν univ) (hG : ∀ j, IsCompact (G j)) (hne : ∀ j, (G j).Nonempty)
    (hbad : ∀ R : ℝ, 0 < R →
      Tendsto (fun j => ρ j (ball par 0 R \ G j)) atTop (𝓝 0)) :
    ∀ p ∈ ν.support, ∃ x : ℕ → Point d, (∀ j, x j ∈ G j) ∧ Tendsto x atTop (𝓝 p) := by
  intro p hp
  choose x hx he using fun j => (hG j).exists_infDist_eq_dist (hne j) p
  refine ⟨x, hx, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have hpos := hw.eventually_pos_inter_good (fun j => (hρ j).regular) hν hbad hp
    Metric.isOpen_ball (Metric.mem_ball_self hε)
  filter_upwards [hpos] with j hj
  obtain ⟨y, hy, hyG⟩ := nonempty_of_measure_ne_zero hj.ne'
  rw [dist_comm, ← he j]
  exact (Metric.infDist_le_dist_of_mem hyG).trans_lt ((dist_comm _ _).trans_lt hy)

/-- Weak convergence on all compactly supported tests bounds the masses of
each fixed compact set uniformly, even without a growth hypothesis. -/
theorem Inputs.WeakOn.good_centers_mass_bound (hw : Inputs.WeakOn ρ ν univ)
    (hρ : ∀ j, (ρ j).Regular) (K : Set (Point d)) (hK : IsCompact K) :
    ∃ A : ℝ, ∀ j, ρ j K ≤ ENNReal.ofReal A := by
  obtain ⟨f, h1, hc, _, h01⟩ :=
    exists_continuousMap_one_of_isCompact_subset_isOpen hK isOpen_univ (subset_univ K)
  have ht := hw f f.continuous hc (subset_univ _)
  obtain ⟨A, hA⟩ := ht.isCompact_insert_range.bddAbove
  refine ⟨A, ?_⟩
  intro j
  have := hρ j
  have hi : Integrable f (ρ j) := f.continuous.integrable_of_hasCompactSupport hc
  have hn : 0 ≤ᵐ[ρ j] f := Eventually.of_forall fun q => (h01 q).1
  have hb : (∫ q, f q ∂ρ j) ≤ A := hA (mem_insert_of_mem _ (mem_range_self j))
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hb)
  rw [ofReal_integral_eq_lintegral_ofReal hi hn, ← lintegral_indicator_one hK.measurableSet]
  apply lintegral_mono
  intro q
  by_cases hq : q ∈ K
  · simp [hq, show f q = 1 from h1 hq]
  · simp [hq]

/-- Heat control passes to the limit if each fixed test is eventually
controlled on the good centers. The conclusion expands HeatControl and
HeatControlAt, so no common starting index for the tests is required. -/
theorem HeatControl.weak_limit_good_centers (hs : 0 < s)
    (hρ : ∀ j, ADR par s C (ρ j)) (hν : ν.Regular) (hw : Inputs.WeakOn ρ ν univ)
    (hG : ∀ j, IsCompact (G j)) (hne : ∀ j, (G j).Nonempty)
    (hbad : ∀ R : ℝ, 0 < R →
      Tendsto (fun j => ρ j (ball par 0 R \ G j)) atTop (𝓝 0))
    (hh : ∀ a b : ℝ, 0 < a → a < b → ∀ e : Space d, ∀ᶠ j in atTop, ∀ x ∈ G j,
      |∫ q, heatTest s a b e (par q x) ∂ρ j| ≤ M * ‖e‖) :
    ∀ p ∈ ν.support, ∀ a b : ℝ, 0 < a → a < b → ∀ e : Space d,
      |∫ q, heatTest s a b e (par q p) ∂ν| ≤ M * ‖e‖ := by
  intro p hp
  obtain ⟨x, hx, ht⟩ := weakOn_good_centers hρ hν hw hG hne hbad p hp
  intro a b ha hab e
  have hreg := fun j => (hρ j).regular
  have hlim := hw.tendsto_moving_test par_homogeneous par_invertibleTranslations zero_lt_one
    ht hreg (hw.good_centers_mass_bound hreg)
    (heatTest_continuous hs ha b e) (heatTest_compact s a (ha.trans hab) e) (subset_univ _)
  have he (p q : Point d) : normalizeMap par p 1 q = par q p := by simp [normalizeMap, scale]
  simp only [he] at hlim
  exact le_of_tendsto hlim.abs ((hh a b ha hab e).mono fun j hj => hj _ (hx j))

end Parabolic
