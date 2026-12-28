-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Symmetrize
public import Parabolic.ScalarTest

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Parabolic

private theorem subset_triple_of_intersect {d : ℕ} {x y : Point d} {r s : ℝ}
    (hle : r ≤ s) (h : ¬ Disjoint (ball par x r) (ball par y s)) :
    ball par x r ⊆ ball par y (3 * s) := by
  obtain ⟨w, hx, hy⟩ := Set.not_disjoint_iff.mp h
  intro z hz
  change gauge (par x w) < r at hx
  change gauge (par y w) < s at hy
  change gauge (par x z) < r at hz
  have hwy := par_triangle y w x
  rw [gauge_par_comm w x] at hwy
  exact (par_triangle y x z).trans_lt (by linarith)

/-- Keep a largest ball, discard every ball meeting it, and recurse. -/
private theorem finite_select {d : ℕ} (r : Point d → ℝ) (I : Finset (Point d))
    (hr : ∀ x ∈ I, 0 < r x) :
    ∃ J : Finset (Point d), J ⊆ I ∧
      (↑J : Set (Point d)).PairwiseDisjoint (fun x => ball par x (r x)) ∧
      ∀ x ∈ I, ∃ y ∈ J, ball par x (r x) ⊆ ball par y (3 * r y) := by
  classical
  induction I using Finset.strongInductionOn with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl | hI
    · exact ⟨∅, by simp⟩
    obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image I r hI
    let T := I.filter fun x => Disjoint (ball par x (r x)) (ball par y (r y))
    have hsub : T ⊆ I := Finset.filter_subset _ _
    have hyT : y ∉ T := by
      intro h
      have hm : y ∈ ball par y (r y) := by simpa [ball, par] using hr y hy
      exact Set.disjoint_left.mp (Finset.mem_filter.mp h).2 hm hm
    have hss : T ⊂ I := ⟨hsub, fun h => hyT (h hy)⟩
    obtain ⟨J, hJ, hd, hcov⟩ := ih T hss (fun x hx => hr x (hsub hx))
    refine ⟨insert y J, Finset.insert_subset hy (hJ.trans hsub), ?_, ?_⟩
    · intro x hx z hz hxz
      rcases Finset.mem_insert.mp hx with hxy | hx
      · subst x
        have hz' := (Finset.mem_insert.mp hz).resolve_left (Ne.symm hxz)
        exact (Finset.mem_filter.mp (hJ hz')).2.symm
      rcases Finset.mem_insert.mp hz with hzy | hz
      · subst z
        exact (Finset.mem_filter.mp (hJ hx)).2
      exact hd hx hz hxz
    · intro x hx
      by_cases h : Disjoint (ball par x (r x)) (ball par y (r y))
      · obtain ⟨z, hz, hzx⟩ := hcov x (Finset.mem_filter.mpr ⟨hx, h⟩)
        exact ⟨z, Finset.mem_insert_of_mem hz, hzx⟩
      exact ⟨y, Finset.mem_insert_self _ _, subset_triple_of_intersect (hmax x hx) h⟩

/-- Select disjoint balls whose triples cover a compact set. -/
theorem compact_select {d : ℕ} {K : Set (Point d)} (hK : IsCompact K)
    (r : Point d → ℝ) (hr : ∀ x ∈ K, 0 < r x) :
    ∃ J : Finset (Point d), (↑J : Set (Point d)) ⊆ K ∧
      (↑J : Set (Point d)).PairwiseDisjoint (fun x => ball par x (r x)) ∧
      K ⊆ ⋃ x ∈ J, ball par x (3 * r x) := by
  have ho : ∀ x ∈ K, IsOpen (ball par x (r x)) := by
    intro x _
    exact isOpen_Iio.preimage (continuous_gauge.comp (continuous_const.sub continuous_id))
  have hc : K ⊆ ⋃ x ∈ K, ball par x (r x) := by
    intro x hx
    exact mem_iUnion₂.mpr ⟨x, hx, by simpa [ball, par] using hr x hx⟩
  obtain ⟨I, hIK, hI, hcov⟩ := hK.elim_finite_subcover_image ho hc
  obtain ⟨J, hJ, hd, htr⟩ := finite_select r hI.toFinset
    (fun x hx => hr x (hIK (hI.mem_toFinset.mp hx)))
  refine ⟨J, fun _ hx => hIK (hI.mem_toFinset.mp (hJ hx)), hd, ?_⟩
  intro p hp
  obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.mp (hcov hp)
  obtain ⟨y, hy, hxy⟩ := htr x (hI.mem_toFinset.mpr hx)
  exact mem_iUnion₂.mpr ⟨y, hy, hxy hpx⟩

/-- Local estimates on triple balls imply a global measure estimate, even
when the set has infinite measure. -/
theorem measure_le_of_local_triple {d : ℕ} {μ : Measure (Point d)}
    {V E : Set (Point d)} {c : ℝ≥0∞} (hμ : μ.Regular)
    (_hV : IsOpen V) (hE : MeasurableSet E)
    (h : ∀ x ∈ μ.support ∩ E, ∃ r : ℝ, 0 < r ∧ ball par x r ⊆ V ∧
      μ (E ∩ ball par x (3 * r)) ≤ c * μ (ball par x r)) :
    μ E ≤ c * μ V := by
  have he : μ E ≤ μ (μ.support ∩ E) := by
    apply measure_mono_ae
    filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
    exact fun hxE => ⟨hx, hxE⟩
  refine he.trans ?_
  have hm : MeasurableSet (μ.support ∩ E) := Measure.isClosed_support.measurableSet.inter hE
  rw [hm.measure_eq_iSup_isCompact μ]
  refine iSup_le fun K => iSup_le fun hK => iSup_le fun hcompact => ?_
  choose! r hr hsub hcost using h
  obtain ⟨J, hJK, hdis, hcov⟩ := compact_select hcompact r (fun x hx => hr x (hK hx))
  have hJ (x) (hx : x ∈ J) : x ∈ μ.support ∩ E := hK (hJK hx)
  let F := fun x => E ∩ ball par x (3 * r x)
  let B := fun x => ball par x (r x)
  have hcontain : K ⊆ ⋃ x ∈ J, F x := by
    intro p hp
    obtain ⟨x, hx, hpx⟩ := mem_iUnion₂.mp (hcov hp)
    exact mem_iUnion₂.mpr ⟨x, hx, (hK hp).2, hpx⟩
  have hV : ⋃ x ∈ J, B x ⊆ V := iUnion₂_subset fun x hx => hsub x (hJ x hx)
  calc
    μ K ≤ ∑ x ∈ J, μ (F x) := (measure_mono hcontain).trans (measure_biUnion_finset_le J F)
    _ ≤ ∑ x ∈ J, c * μ (B x) := Finset.sum_le_sum fun x hx => hcost x (hJ x hx)
    _ = c * μ (⋃ x ∈ J, B x) := by
      rw [← Finset.mul_sum]
      exact congrArg (c * ·) (measure_biUnion_finset hdis (fun x _ => measurable_ball x _)).symm
    _ ≤ c * μ V := mul_le_mul_of_nonneg_left (measure_mono hV) zero_le

end Parabolic
