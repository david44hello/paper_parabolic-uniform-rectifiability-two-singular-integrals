-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Gap

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d n : ℕ} {δ : Diff d} {s C A : ℝ} {μ : Measure (Point d)}

theorem gauge_eq_zero_iff (p : Point d) : gauge p = 0 ↔ p = 0 := by
  constructor
  · intro h
    refine Prod.ext (norm_eq_zero.mp (le_antisymm ((spatial_le_gauge p).trans_eq h)
      (norm_nonneg _))) ?_
    have ht := four_mul_abs_snd_le_gauge_sq p
    rw [h, zero_pow (by norm_num : 2 ≠ 0)] at ht
    exact abs_eq_zero.mp (le_antisymm (by linarith) (abs_nonneg _))
  · rintro rfl
    exact gauge_zero

theorem Homogeneous.metricData (hδ : Homogeneous δ) (hi : InvertibleTranslations δ)
    (symm : ∀ p q, gauge (δ p q) = gauge (δ q p))
    (tri : ∀ p q z, gauge (δ p z) ≤ gauge (δ p q) + gauge (δ q z)) :
    ∃ N : ℕ, Inputs.MetricData δ N := by
  classical
  obtain ⟨I,U,hI,hpair⟩ := hδ.cover
  refine ⟨I.card, hδ.continuous, ?_, symm, tri, ?_, ?_⟩
  · intro p q
    rw [gauge_eq_zero_iff, ← hδ.diag q]
    exact (show Function.Injective (fun x => δ x q) from
      Function.LeftInverse.injective (g := fun x => δ x (-q)) (fun x => hi x q)).eq_iff
  · obtain ⟨D,hD,hd⟩ := TopologicalSpace.exists_countable_dense (Point d)
    refine ⟨D,hD,?_⟩
    intro p r hr
    have hc : Continuous (fun q => gauge (δ p q)) :=
      continuous_gauge.comp (hδ.continuous.comp (continuous_const.prodMk continuous_id))
    have hp : p ∈ ball δ p r := by simp [ball, hδ.diag, gauge_zero, hr]
    obtain ⟨q,hmem,hq⟩ := hd.exists_mem_open (U := ball δ p r)
      (isOpen_Iio.preimage hc) ⟨p,hp⟩
    exact ⟨q,hmem,hq⟩
  · intro p r hr
    let S := fun i => ball δ p r ∩ (normalizeMap δ p r ⁻¹' U i)
    have hex (i : Point d) : ∃ q, (S i).Nonempty → q ∈ S i := by
      by_cases h : (S i).Nonempty
      · exact ⟨h.choose, fun _ => h.choose_spec⟩
      · exact ⟨p, fun h' => (h h').elim⟩
    choose c hc using hex
    refine ⟨I.image c, Finset.card_image_le, ?_⟩
    intro x hx
    have hs : gauge (normalizeMap δ p r x) ≤ 1 := by
      rw [normalizeMap, gauge_scale (by positivity), inv_mul_le_iff₀ hr, mul_one, symm x p]
      exact le_of_lt hx
    obtain ⟨i,hi',hiu⟩ := hI _ hs
    have hc' := hc i ⟨x,hx,hiu⟩
    refine mem_iUnion₂.mpr ⟨c i,Finset.mem_image_of_mem _ hi',?_⟩
    have h := hpair i (normalizeMap δ p r (c i)) hc'.2 (normalizeMap δ p r x) hiu
    rw [hδ.gauge_normalizeMap hr, inv_mul_lt_iff₀ hr] at h
    change gauge (δ (c i) x) < r/2
    linarith

theorem Homogeneous.growth_all (hδ : Homogeneous δ)
    (symm : ∀ p q, gauge (δ p q) = gauge (δ q p))
    (tri : ∀ p q z, gauge (δ p z) ≤ gauge (δ p q) + gauge (δ q z))
    (hs : 0 ≤ s) (hC : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ μ : Measure (Point d), ADR δ s C μ →
      ∀ p r, 0 < r → μ (ball δ p r) ≤ ENNReal.ofReal (A * r ^ s) := by
  obtain ⟨B,hB,hgrowth⟩ := hδ.upper_growth hs hC
  refine ⟨B * 2^s, by positivity, ?_⟩
  intro μ hμ p r hr
  by_cases h : (μ.support ∩ ball δ p r).Nonempty
  · obtain ⟨q,hq,hqp⟩ := h
    have hin : ball δ p r ⊆ ball δ q (2*r) := by
      intro x hx
      change gauge (δ p x) < r at hx
      change gauge (δ p q) < r at hqp
      exact (tri q p x).trans_lt (by rw [symm q p]; linarith)
    refine (measure_mono hin).trans ((hgrowth μ hμ q hq _ (by positivity)).trans_eq ?_)
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le, mul_assoc]
  · have hm : μ (ball δ p r) ≤ μ (∅ : Set (Point d)) := by
      apply measure_mono_ae
      filter_upwards [Measure.support_mem_ae (μ := μ)] with q hq
      exact fun hq' => (h ⟨q,hq,hq'⟩).elim
    exact hm.trans (by simp)

theorem Homogeneous.null_singletons (hδ : Homogeneous δ) (hs : 0 < s)
    (hg : ∀ p r, 0 < r → μ (ball δ p r) ≤ ENNReal.ofReal (A * r ^ s)) :
    ∀ p, μ {p} = 0 := by
  intro p
  have ht : Tendsto (fun r : ℝ => ENNReal.ofReal (A * r ^ s)) (𝓝[>] 0) (𝓝 0) := by
    have h := ENNReal.tendsto_ofReal
      ((tendsto_id.rpow_const (Or.inr hs.le)).const_mul A : Tendsto (fun r : ℝ => A * r ^ s)
        (𝓝 0) (𝓝 (A * (0:ℝ)^s)))
    simpa [Real.zero_rpow hs.ne'] using tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi (0:ℝ)) h
  apply le_antisymm _ zero_le
  refine le_of_tendsto_of_tendsto tendsto_const_nhds ht ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  refine (measure_mono (singleton_subset_iff.mpr ?_)).trans (hg p r hr)
  simpa [ball, hδ.diag, gauge_zero] using (show 0 < r from hr)

theorem group_metricData (n : ℕ) : ∃ N : ℕ, Inputs.MetricData (groupDiff n) N :=
  (group_homogeneous n).metricData (group_invertibleTranslations n)
    gauge_groupDiff_comm (group_triangle n)

theorem par_metricData (d : ℕ) : ∃ N : ℕ, Inputs.MetricData (par : Diff d) N :=
  par_homogeneous.metricData par_invertibleTranslations gauge_par_comm par_triangle

end Parabolic
