-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Maximal
public import Parabolic.Triangle

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ : ℕ → Measure (Point d)} {ν : Measure (Point d)}
  {c r t : ℝ} {p : Point d}

/-- A bounded parabolic radius bounds the ordinary product distance by
the maximum of the radius and its square. -/
theorem isCompact_closedBall_par (p : Point d) (r : ℝ) :
    IsCompact (closedBall par p r) := by
  have hc : Continuous (fun q => gauge (par p q)) :=
    continuous_gauge.comp (continuous_const.sub continuous_id)
  refine (isCompact_closedBall p (max r (r ^ 2))).of_isClosed_subset
    (isClosed_le hc continuous_const) ?_
  intro q hq
  have h : gauge (p - q) ≤ r := hq
  rw [Metric.mem_closedBall, dist_comm, dist_eq_norm, Prod.norm_def, max_le_iff]
  refine ⟨((spatial_le_gauge _).trans h).trans (le_max_left _ _), ?_⟩
  apply le_trans _ (le_max_right _ _)
  rw [Real.norm_eq_abs]
  have h4 := pow_le_pow_left₀ (show 0 ≤ gauge (p - q) from Real.sqrt_nonneg _) h 4
  rw [gauge_fourth] at h4
  apply le_of_sq_le_sq _ (sq_nonneg _)
  rw [sq_abs]
  nlinarith only [h4, show 0 ≤ ‖(p - q).1‖ ^ 4 by positivity, sq_nonneg (p - q).2]

/-- Compactness excludes excursions of the projected support outside any open
neighborhood of the limiting projection. Only limits in the fixed ball matter. -/
theorem eventually_projection_subset
    (hlim : ∀ σ : ℕ → ℕ, StrictMono σ → ∀ (q : ℕ → Point d) (z : Point d),
      (∀ j, q j ∈ (μ (σ j)).support) → Tendsto q atTop (𝓝 z) →
      z ∈ closedBall par p r → z ∈ ν.support)
    {O : Set ℝ} (ho : IsOpen O)
    (hsub : Prod.snd '' (ν.support ∩ closedBall par p r) ⊆ O) :
    ∀ᶠ j in atTop, Prod.snd '' ((μ j).support ∩ closedBall par p r) ⊆ O := by
  by_contra h
  obtain ⟨σ, hσ, hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp h)
  have hex (j : ℕ) : ∃ q ∈ (μ (σ j)).support, q ∈ closedBall par p r ∧ q.2 ∉ O := by
    obtain ⟨_, ⟨q, ⟨hq, hb⟩, rfl⟩, hout⟩ := Set.not_subset.mp (hbad j)
    exact ⟨q, hq, hb, hout⟩
  choose q hq hb hout using hex
  obtain ⟨z, hz, τ, hτ, ht⟩ := (isCompact_closedBall_par p r).isSeqCompact hb
  have hs := hlim (σ ∘ τ) (hσ.comp hτ) (q ∘ τ) z (fun j => hq (τ j)) ht hz
  have hzO : z.2 ∈ O := hsub ⟨z, ⟨hs, hz⟩, rfl⟩
  have htime : Tendsto (fun j => (q (τ j)).2) atTop (𝓝 z.2) :=
    (continuous_snd.tendsto z).comp ht
  obtain ⟨j, hj⟩ := (htime.eventually (ho.mem_nhds hzO)).exists
  exact hout (τ j) hj

/-- The strict margin in the radius absorbs perturbations of the center. -/
theorem eventually_closedBall_par_subset {x : ℕ → Point d} (hx : Tendsto x atTop (𝓝 p))
    (htr : t < r) : ∀ᶠ j in atTop, closedBall par (x j) t ⊆ closedBall par p r := by
  have ht : Tendsto (fun j => gauge (par p (x j))) atTop (𝓝 0) := by
    have hg : gauge (p - p) = 0 := by simp [gauge]
    rw [← hg]
    exact (continuous_gauge.tendsto _).comp (tendsto_const_nhds.sub hx)
  filter_upwards [ht.eventually_lt_const (sub_pos.mpr htr)] with j hj
  intro q hq
  have hq' : gauge (par (x j) q) ≤ t := hq
  exact (par_triangle p (x j) q).trans (by linarith)

/-- At a single center and radius, the lower projection bound persists as soon
as the centers can be approximated and the approximating diameters suffice. -/
theorem projection_limit_ball (hproj : ∀ j, Projection (μ j) c)
    {x : ℕ → Point d} (hsupp : ∀ j, x j ∈ (μ j).support)
    (hx : Tendsto x atTop (𝓝 p)) (hr : 0 < r)
    (hD : ∀ᶠ j in atTop, Below par (μ j) r)
    (hlim : ∀ σ : ℕ → ℕ, StrictMono σ → ∀ (q : ℕ → Point d) (z : Point d),
      (∀ j, q j ∈ (μ (σ j)).support) → Tendsto q atTop (𝓝 z) →
      z ∈ closedBall par p r → z ∈ ν.support) :
    ENNReal.ofReal (c * r ^ 2) ≤ volume (Prod.snd '' (ν.support ∩ closedBall par p r)) := by
  have ht : Tendsto (fun t : ℝ => c * t ^ 2) (𝓝[<] r) (𝓝 (c * r ^ 2)) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((tendsto_id.pow 2).const_mul c)
  apply le_of_tendsto (ENNReal.tendsto_ofReal ht)
  filter_upwards [Ioo_mem_nhdsLT hr] with t htr
  by_contra! hlt
  obtain ⟨O, hsub, ho, hO⟩ := Set.exists_isOpen_lt_of_lt _ _ hlt
  obtain ⟨j, hj, hjsub, hjO⟩ := (hD.and ((eventually_closedBall_par_subset hx htr.2).and
    (eventually_projection_subset hlim ho hsub))).exists
  have hd : Below par (μ j) t := by
    obtain ⟨u, hu, v, hv, huv⟩ := hj
    exact ⟨u, hu, v, hv, htr.2.trans huv⟩
  refine hO.not_ge ((hproj j (x j) (hsupp j) t htr.1 hd).trans (measure_mono ?_))
  exact (image_mono (inter_subset_inter_right _ hjsub)).trans hjO

/-- Local support convergence on the double ball preserves the projection
estimate throughout the unit ball at every radius strictly below one. -/
theorem projection_limit_local (hproj : ∀ j, Projection (μ j) c)
    (hD : ∀ j, Below par (μ j) 1)
    (happrox : ∀ p ∈ ν.support ∩ ball par 0 2, ∃ x : ℕ → Point d,
      (∀ j, x j ∈ (μ j).support) ∧ Tendsto x atTop (𝓝 p))
    (hlim : ∀ σ : ℕ → ℕ, StrictMono σ → ∀ (q : ℕ → Point d) (z : Point d),
      (∀ j, q j ∈ (μ (σ j)).support) → Tendsto q atTop (𝓝 z) →
      z ∈ ball par 0 2 → z ∈ ν.support) :
    ∀ p ∈ ν.support ∩ ball par 0 1, ∀ r : ℝ, 0 < r → r < 1 →
      ENNReal.ofReal (c * r ^ 2) ≤ volume (Prod.snd '' (ν.support ∩ closedBall par p r)) := by
  intro p hp r hr hr1
  have hp1 : gauge (par 0 p) < 1 := hp.2
  obtain ⟨x, hsupp, hx⟩ := happrox p ⟨hp.1, hp1.trans one_lt_two⟩
  apply projection_limit_ball hproj hsupp hx hr
  · apply Eventually.of_forall
    intro j
    obtain ⟨u, hu, v, hv, huv⟩ := hD j
    exact ⟨u, hu, v, hv, hr1.trans huv⟩
  · intro σ hσ q z hq ht hz
    apply hlim σ hσ q z hq ht
    have hz' : gauge (par p z) ≤ r := hz
    exact (par_triangle 0 p z).trans_lt (by linarith)

/-- Approximate both diameter witnesses. Strict inequality leaves room to
retain the very same radius along the sequence. -/
theorem Below.eventually_par_of_support_approx (hd : Below par ν r)
    (happrox : ∀ p ∈ ν.support, ∃ x : ℕ → Point d,
      (∀ j, x j ∈ (μ j).support) ∧ Tendsto x atTop (𝓝 p)) :
    ∀ᶠ j in atTop, Below par (μ j) r := by
  obtain ⟨p, hp, q, hq, hpq⟩ := hd
  obtain ⟨x, hx, hxt⟩ := happrox p hp
  obtain ⟨y, hy, hyt⟩ := happrox q hq
  have ht : Tendsto (fun j => gauge (par (x j) (y j))) atTop (𝓝 (gauge (par p q))) :=
    (continuous_gauge.tendsto _).comp (hxt.sub hyt)
  filter_upwards [ht.eventually_const_lt hpq] with j hj
  exact ⟨x j, hx j, y j, hy j, hj⟩

/-- The global result needs no uniform lower bound on the diameters. -/
theorem projection_limit (hproj : ∀ j, Projection (μ j) c)
    (happrox : ∀ p ∈ ν.support, ∃ x : ℕ → Point d,
      (∀ j, x j ∈ (μ j).support) ∧ Tendsto x atTop (𝓝 p))
    (hlim : ∀ σ : ℕ → ℕ, StrictMono σ → ∀ (q : ℕ → Point d) (z : Point d),
      (∀ j, q j ∈ (μ (σ j)).support) → Tendsto q atTop (𝓝 z) → z ∈ ν.support) :
    Projection ν c := by
  intro p hp r hr hd
  obtain ⟨x, hsupp, hx⟩ := happrox p hp
  exact projection_limit_ball hproj hsupp hx hr (hd.eventually_par_of_support_approx happrox)
    (fun σ hσ q z hq ht _ => hlim σ hσ q z hq ht)

end Parabolic
