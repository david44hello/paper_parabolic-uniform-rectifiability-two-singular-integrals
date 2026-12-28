-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.GlobalSupport

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section
namespace Parabolic

variable {d : ℕ} {ν : Measure (Point d)} {μ : ℕ → Measure (Point d)}
  {s b b' C r : ℝ} {e : Space d} {p : Point d}

theorem heat_pos_of_time_ne_zero (s : ℝ) {q : Point d} (ht : q.2 ≠ 0) :
    0 < heat s q := by
  rw [heat, ite_eq_right ht]
  exact mul_pos (Real.rpow_pos_of_pos (abs_pos.mpr ht) _) (Real.exp_pos _)

/-- The heat kernel detects the spatial component away from the time-zero
slice. The union with that slice is closed, so a.e. vanishing suffices. -/
theorem support_wall_or_time_zero
    (hvan : ∀ᵐ q ∂ν, inner ℝ e (evenHeat s q) = 0) :
    ν.support ⊆ {q | inner ℝ e q.1 = 0 ∨ q.2 = 0} := by
  have hc : Continuous (fun q : Point d => inner ℝ e q.1) :=
    continuous_const.inner continuous_fst
  have hclosed : IsClosed {q : Point d | inner ℝ e q.1 = 0 ∨ q.2 = 0} :=
    (isClosed_eq hc continuous_const).union (isClosed_eq continuous_snd continuous_const)
  apply Measure.support_subset_of_isClosed hclosed
  change ∀ᵐ q ∂ν, inner ℝ e q.1 = 0 ∨ q.2 = 0
  filter_upwards [hvan] with q hq
  by_cases ht : q.2 = 0
  · exact Or.inr ht
  · rw [evenHeat, inner_smul_right] at hq
    exact Or.inl ((mul_eq_zero.mp hq).resolve_left (heat_pos_of_time_ne_zero s ht).ne')

/-- A positive spread constant rules out any relatively open patch of the
support contained in the time-zero slice. -/
theorem Spread.dense_off_time_zero (hsp : Spread ν b) (hb : 0 < b)
    (hd : Below par ν 0) :
    ν.support ⊆ closure {q ∈ ν.support | q.2 ≠ 0} := by
  obtain ⟨u, hu, v, hv, huv⟩ := hd
  intro p hp
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  let r := min (ε / 2) (min 1 (gauge (par u v) / 2))
  have hr : 0 < r := by unfold r; positivity
  have hε' : r < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
  have hr4 : r ≤ 4 := ((min_le_right _ _).trans (min_le_left _ _)).trans (by norm_num)
  have hD : Below par ν r := ⟨u, hu, v, hv,
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self huv)⟩
  have hdist (q : Point d) (hq : q ∈ ball par p r) : dist p q < ε := by
    have h : gauge (p - q) < r := hq
    rw [dist_eq_norm, ← dist_zero_right (p - q)]
    exact (Metric.mem_closedBall.mp (box_of_small_gauge hr hr4 h.le)).trans_lt hε'
  obtain ⟨x, hx, y, hy, hxy⟩ := hsp p hp r hr hD
  by_cases ht : x.2 = 0
  · refine ⟨y, ⟨hy.1, ?_⟩, hdist y hy.2⟩
    intro ht'
    rw [ht, ht', sub_zero, abs_zero] at hxy
    exact (not_le.mpr (by positivity : 0 < b * r ^ 2)) hxy
  · exact ⟨x, ⟨hx.1, ht⟩, hdist x hx.2⟩

/-- The spatial sign assumption is unnecessary at this last step of the
wall argument. -/
theorem Spread.support_wall_of_ae (hsp : Spread ν b) (hb : 0 < b)
    (hd : Below par ν 0) (hvan : ∀ᵐ q ∂ν, inner ℝ e (evenHeat s q) = 0) :
    ν.support ⊆ {q | inner ℝ e q.1 = 0} := by
  have hc : Continuous (fun q : Point d => inner ℝ e q.1) :=
    continuous_const.inner continuous_fst
  refine (hsp.dense_off_time_zero hb hd).trans
    (closure_minimal ?_ (isClosed_eq hc continuous_const))
  rintro q ⟨hq, ht⟩
  exact (support_wall_or_time_zero hvan hq).resolve_right ht

theorem Spread.support_wall (hsp : Spread ν b) (hb : 0 < b) (hd : Below par ν 0)
    (hvan : ∀ q ∈ ν.support, inner ℝ e (evenHeat s q) = 0) :
    ν.support ⊆ {q | inner ℝ e q.1 = 0} := by
  apply hsp.support_wall_of_ae (s := s) hb hd
  filter_upwards [Measure.support_mem_ae (μ := ν)] with q hq
  exact hvan q hq

/-- Compactness of pairs of witnesses retains the original constant on
closed balls. No uniform diameter bound on the sequence is needed here. -/
theorem spread_limit_closed (hsp : ∀ j, Spread (μ j) b)
    (happrox : ∀ p ∈ ν.support, ∃ x : ℕ → Point d,
      (∀ j, x j ∈ (μ j).support) ∧ Tendsto x atTop (𝓝 p))
    (hlim : ∀ σ : ℕ → ℕ, StrictMono σ → ∀ (q : ℕ → Point d) (z : Point d),
      (∀ j, q j ∈ (μ (σ j)).support) → Tendsto q atTop (𝓝 z) → z ∈ ν.support)
    (hp : p ∈ ν.support) (hr : 0 < r) (hd : Below par ν r) :
    ∃ u ∈ ν.support ∩ closedBall par p r, ∃ v ∈ ν.support ∩ closedBall par p r,
      b * r ^ 2 ≤ |u.2 - v.2| := by
  obtain ⟨x, hx, ht⟩ := happrox p hp
  obtain ⟨σ, hσ, hgood⟩ := extraction_of_eventually_atTop
    ((hd.eventually_par_of_support_approx happrox).and
      (eventually_closedBall_par_subset ht (lt_add_one r)))
  choose u hu v hv huv using fun j => hsp (σ j) _ (hx (σ j)) r hr (hgood j).1
  let K := closedBall par p (r + 1)
  have hK := isCompact_closedBall_par p (r + 1)
  have hpair (j) : (u j, v j) ∈ K ×ˢ K :=
    ⟨(hgood j).2 (show gauge (par (x (σ j)) (u j)) < r from (hu j).2).le,
      (hgood j).2 (show gauge (par (x (σ j)) (v j)) < r from (hv j).2).le⟩
  obtain ⟨z, _, τ, hτ, hzt⟩ := (hK.prod hK).isSeqCompact hpair
  have htu : Tendsto (u ∘ τ) atTop (𝓝 z.1) := (continuous_fst.tendsto z).comp hzt
  have htv : Tendsto (v ∘ τ) atTop (𝓝 z.2) := (continuous_snd.tendsto z).comp hzt
  have hst := hσ.comp hτ
  have htx := ht.comp hst.tendsto_atTop
  have hball (w : ℕ → Point d) {q : Point d} (hw : Tendsto (w ∘ τ) atTop (𝓝 q))
      (hmem : ∀ j, w j ∈ (μ (σ j)).support ∩ ball par (x (σ j)) r) :
      q ∈ ν.support ∩ closedBall par p r := by
    refine ⟨hlim (σ ∘ τ) hst _ q (fun j => (hmem (τ j)).1) hw, ?_⟩
    have hg : Tendsto (fun j => gauge (par (x (σ (τ j))) (w (τ j))))
        atTop (𝓝 (gauge (par p q))) := (continuous_gauge.tendsto _).comp (htx.sub hw)
    exact le_of_tendsto hg (Eventually.of_forall fun j =>
      (show gauge (par (x (σ (τ j))) (w (τ j))) < r from (hmem (τ j)).2).le)
  refine ⟨z.1, hball u htu hu, z.2, hball v htv hv, ?_⟩
  have hsep : Tendsto (fun j => |(u (τ j)).2 - (v (τ j)).2|) atTop
      (𝓝 |z.1.2 - z.2.2|) :=
    (((continuous_snd.tendsto z.1).comp htu).sub
      ((continuous_snd.tendsto z.2).comp htv)).abs
  exact ge_of_tendsto hsep (Eventually.of_forall fun j => huv (τ j))

/-- Shrinking the test radius gives open-ball spread with any smaller
constant. -/
theorem spread_limit (hsp : ∀ j, Spread (μ j) b)
    (happrox : ∀ p ∈ ν.support, ∃ x : ℕ → Point d,
      (∀ j, x j ∈ (μ j).support) ∧ Tendsto x atTop (𝓝 p))
    (hlim : ∀ σ : ℕ → ℕ, StrictMono σ → ∀ (q : ℕ → Point d) (z : Point d),
      (∀ j, q j ∈ (μ (σ j)).support) → Tendsto q atTop (𝓝 z) → z ∈ ν.support)
    (hb : b' < b) : Spread ν b' := by
  intro p hp r hr hd
  have ht : Tendsto (fun t : ℝ => b * t ^ 2) (𝓝[<] r) (𝓝 (b * r ^ 2)) :=
    tendsto_nhdsWithin_of_tendsto_nhds ((tendsto_id.pow 2).const_mul b)
  have hlt := mul_lt_mul_of_pos_right hb (sq_pos_of_pos hr)
  obtain ⟨t, ht', hsep⟩ := ((show ∀ᶠ t in 𝓝[<] r, t ∈ Ioo 0 r from Ioo_mem_nhdsLT hr).and
    (ht.eventually_const_lt hlt)).exists
  obtain ⟨u, hu, v, hv, huv⟩ :=
    spread_limit_closed hsp happrox hlim hp ht'.1 (hd.mono ht'.2.le)
  have hsub : closedBall par p t ⊆ ball par p r :=
    fun q hq => (show gauge (par p q) ≤ t from hq).trans_lt ht'.2
  exact ⟨u, ⟨hu.1, hsub hu.2⟩, v, ⟨hv.1, hsub hv.2⟩, hsep.le.trans huv⟩

theorem weakOn_spread_global (hμ : ∀ j, ADR par s C (μ j))
    (hd : ∀ R : ℝ, ∀ᶠ j in atTop, Below par (μ j) R) (hν : ν.Regular)
    (hw : Inputs.WeakOn μ ν univ) (hsp : ∀ j, Spread (μ j) b) (hb : b' < b) :
    Spread ν b' :=
  spread_limit hsp (weakOn_support_approx_global hμ hν hw)
    (weakOn_support_limit_global hμ hd hν hw) hb

end Parabolic
