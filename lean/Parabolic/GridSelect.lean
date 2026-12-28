-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.StopGrid

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic
namespace StopGrid

variable {X : Type} [MeasurableSpace X] {S B : Set X} {μ : Measure X} (G : StopGrid S)

/-- The union of any collection of cells at one level is measurable,
even when the set of indexing points is not measurable. -/
theorem measurable_cell_union (i : ℕ) (hB : B ⊆ S) :
    MeasurableSet (⋃ p ∈ B, G.cell i p) := by
  rw [← sUnion_image]
  refine MeasurableSet.sUnion ((G.finite i).subset (image_mono hB)).countable ?_
  rintro _ ⟨p, hp, rfl⟩
  exact G.meas i p (hB hp)

theorem measurable_saturated (i : ℕ) (hB : B ⊆ S) (hsat : ∀ p ∈ B, G.cell i p ⊆ B) :
    MeasurableSet B := by
  have he : (⋃ p ∈ B, G.cell i p) = B :=
    Subset.antisymm (iUnion₂_subset hsat)
      (fun p hp => mem_iUnion₂.mpr ⟨p, hp, G.mem i p (hB hp)⟩)
  exact he ▸ G.measurable_cell_union i hB

/-- Finite representatives for a saturated set. The indexed cells partition
B and the representative of each point is unique. -/
theorem exists_cell_reps (i : ℕ) (hB : B ⊆ S) (hsat : ∀ p ∈ B, G.cell i p ⊆ B) :
    ∃ J : Finset X, (↑J : Set X) ⊆ B ∧ (↑J : Set X).PairwiseDisjoint (G.cell i) ∧
      (⋃ a ∈ J, G.cell i a) = B ∧ ∀ p ∈ B, ∃! a, a ∈ J ∧ p ∈ G.cell i a := by
  classical
  obtain ⟨T, hTB, ht⟩ := Set.exists_subset_bijOn B (G.cell i)
  have hTS := hTB.trans hB
  have hfin : T.Finite :=
    ((G.finite i).subset (image_mono hTS)).of_finite_image ht.injOn
  let J := hfin.toFinset
  have hJ : (J : Set X) = T := hfin.coe_toFinset
  have hJB : (J : Set X) ⊆ B := by rwa [hJ]
  have hd : (J : Set X).PairwiseDisjoint (G.cell i) := by
    rw [hJ]
    intro a ha b hb hne
    refine Set.disjoint_left.mpr fun p hpa hpb => hne (ht.injOn ha hb ?_)
    exact (G.same i a (hTS ha) p hpa).symm.trans (G.same i b (hTS hb) p hpb)
  have he : (⋃ a ∈ J, G.cell i a) = B := by
    refine Subset.antisymm (iUnion₂_subset fun a ha => hsat a (hJB ha)) ?_
    intro p hp
    obtain ⟨a, ha, hcell⟩ := ht.surjOn (mem_image_of_mem (G.cell i) hp)
    have haJ : a ∈ J := hfin.mem_toFinset.mpr ha
    exact mem_iUnion₂.mpr ⟨a, haJ, hcell.symm ▸ G.mem i p (hB hp)⟩
  refine ⟨J, hJB, hd, he, ?_⟩
  intro p hp
  obtain ⟨a, ha, hpa⟩ := mem_iUnion₂.mp (he.symm ▸ hp : p ∈ ⋃ a ∈ J, G.cell i a)
  exact ⟨a, ⟨ha, hpa⟩, fun b hb => hd.elim_set hb.1 ha p hb.2 hpa⟩

/-- Select one measurable good piece in each distinct cell. All chosen
pieces are disjoint, so the relative mass bound survives their union. -/
theorem select_good (hfin : μ S < ∞) (i : ℕ) (hB : B ⊆ S)
    (hsat : ∀ p ∈ B, G.cell i p ⊆ B) {c : ℝ} {Good : X → Prop}
    (hgood : ∀ p ∈ B, ∃ E : Set X, MeasurableSet E ∧ E ⊆ G.cell i p ∧
      c * μ.real (G.cell i p) ≤ μ.real E ∧ ∀ q ∈ E, Good q) :
    ∃ X' : Set X, MeasurableSet X' ∧ X' ⊆ B ∧ c * μ.real B ≤ μ.real X' ∧
      ∀ q ∈ X', Good q := by
  classical
  obtain ⟨J, hJ, hd, he, _⟩ := G.exists_cell_reps i hB hsat
  choose! E hm hs hmass hg using hgood
  have hdisj : (J : Set X).PairwiseDisjoint E := hd.mono_on fun _ ha => hs _ (hJ ha)
  have hf (a) (ha : a ∈ J) : μ (G.cell i a) ≠ ∞ :=
    measure_ne_top_of_subset (G.sub i a (hB (hJ ha))) hfin.ne
  refine ⟨⋃ a ∈ J, E a, J.measurableSet_biUnion (fun a ha => hm a (hJ ha)),
    iUnion₂_subset (fun a ha => (hs a (hJ ha)).trans (hsat a (hJ ha))), ?_, ?_⟩
  · rw [← he, measureReal_biUnion_finset hd (fun a ha => G.meas i a (hB (hJ ha))) hf,
      measureReal_biUnion_finset hdisj (fun a ha => hm a (hJ ha))
        (fun a ha => measure_ne_top_of_subset (hs a (hJ ha)) (hf a ha)), Finset.mul_sum]
    exact Finset.sum_le_sum fun a ha => hmass a (hJ ha)
  · intro q hq
    obtain ⟨a, ha, hqa⟩ := mem_iUnion₂.mp hq
    exact hg a (hJ ha) q hqa

/-- One choice of representatives integrates every function constant on
these cells. The function may be arbitrary outside B. -/
theorem exists_integral_reps (hfin : μ S < ∞) (i : ℕ) (hB : B ⊆ S)
    (hsat : ∀ p ∈ B, G.cell i p ⊆ B) :
    ∃ J : Finset X, (↑J : Set X) ⊆ B ∧ (↑J : Set X).PairwiseDisjoint (G.cell i) ∧
      (⋃ a ∈ J, G.cell i a) = B ∧ (∀ p ∈ B, ∃! a, a ∈ J ∧ p ∈ G.cell i a) ∧
      ∀ F : X → ℝ, (∀ p ∈ B, ∀ q ∈ G.cell i p, F q = F p) →
        IntegrableOn F B μ ∧ (∫ p in B, F p ∂μ) = ∑ a ∈ J, μ.real (G.cell i a) * F a := by
  obtain ⟨J, hJ, hd, he, hu⟩ := G.exists_cell_reps i hB hsat
  refine ⟨J, hJ, hd, he, hu, ?_⟩
  intro F hF
  have hm (a) (ha : a ∈ J) := G.meas i a (hB (hJ ha))
  have hconst (a) (ha : a ∈ J) : EqOn F (fun _ => F a) (G.cell i a) :=
    fun q hq => hF a (hJ ha) q hq
  have hi (a) (ha : a ∈ J) : IntegrableOn F (G.cell i a) μ := by
    have hf := measure_ne_top_of_subset (G.sub i a (hB (hJ ha))) hfin.ne
    exact (integrableOn_const hf).congr_fun (hconst a ha).symm (hm a ha)
  rw [← he]
  refine ⟨integrableOn_finset_iUnion.mpr hi, ?_⟩
  rw [integral_biUnion_finset J hm hd hi]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [setIntegral_congr_fun (hm a ha) (hconst a ha), setIntegral_const, smul_eq_mul]

theorem integral_saturated (hfin : μ S < ∞) (i : ℕ) (hB : B ⊆ S)
    (hsat : ∀ p ∈ B, G.cell i p ⊆ B) (F : X → ℝ)
    (hF : ∀ p ∈ B, ∀ q ∈ G.cell i p, F q = F p) :
    IntegrableOn F B μ ∧ ∃ J : Finset X, (↑J : Set X) ⊆ B ∧
      (∀ p ∈ B, ∃! a, a ∈ J ∧ p ∈ G.cell i a) ∧
      (∫ p in B, F p ∂μ) = ∑ a ∈ J, μ.real (G.cell i a) * F a := by
  obtain ⟨J, hJ, _, _, hu, hsum⟩ := G.exists_integral_reps hfin i hB hsat
  obtain ⟨hi, he⟩ := hsum F hF
  exact ⟨hi, J, hJ, hu, he⟩

end StopGrid
end Parabolic
