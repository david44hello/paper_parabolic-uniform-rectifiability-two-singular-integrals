-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.StoppingCount

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set X}
  {B Y E : ℕ → Set X} {n m : ℕ} {c : ℝ}

/-- Natural levels in the finite stopping count. An intermediate mark
automatically belongs to the range since it precedes the second level. -/
theorem stopping_measure_sum_nat (μ : Measure X) (hS : MeasurableSet S)
    (hE : ∀ i < n, MeasurableSet (E i)) (hY : ∀ i < n, MeasurableSet (Y i))
    (hES : ∀ i < n, E i ⊆ S)
    (hsep : ∀ p ∈ S, ∀ i < n, p ∈ E i → ∀ j < n, p ∈ E j →
      i + m < j → ∃ t, i < t ∧ t < j ∧ p ∈ Y t) :
    ∑ i ∈ Finset.range n, μ (E i) ≤
      (m + 1 : ℝ≥0∞) * (μ S + ∑ i ∈ Finset.range n, μ (Y i)) := by
  let I : Finset ℤ := (Finset.range n).map Nat.castEmbedding
  have hI (i : ℤ) : i ∈ I ↔ 0 ≤ i ∧ i.toNat < n := by
    simp only [I, Finset.mem_map, Nat.castEmbedding_apply, Finset.mem_range]
    constructor
    · rintro ⟨a,ha,rfl⟩
      omega
    · exact fun h => ⟨i.toNat,h.2,Int.toNat_of_nonneg h.1⟩
  have h := stopping_measure_sum (P := I) (T := I) (m₀ := m)
    (X := fun i => E i.toNat) (Y := fun i => Y i.toNat) μ hS
    (fun i hi => hE _ ((hI i).mp hi).2) (fun i hi => hY _ ((hI i).mp hi).2)
    (fun i hi => hES _ ((hI i).mp hi).2) (by
      intro p hp i hi hpi j hj hpj hij
      obtain ⟨hi₀,hi'⟩ := (hI i).mp hi
      obtain ⟨hj₀,hj'⟩ := (hI j).mp hj
      obtain ⟨t,hit,htj,hpt⟩ := hsep p hp _ hi' hpi _ hj' hpj (by omega)
      refine ⟨(t:ℤ),(hI _).mpr (by omega),by omega,by omega,?_⟩
      simpa using hpt)
  simpa [I, Finset.sum_map] using h

/-- Sum the retained-mass inequalities and use the stopping count on S.
The real comparison with the retained sets is the only input about B. -/
theorem stopping_mass (hS : MeasurableSet S) (hfin : μ S < ∞)
    (hE : ∀ i < n, MeasurableSet (E i)) (hY : ∀ i < n, MeasurableSet (Y i))
    (hES : ∀ i < n, E i ⊆ S) (hYS : ∀ i < n, Y i ⊆ S)
    (hlower : ∀ i < n, c * μ.real (B i) ≤ μ.real (E i))
    (hsep : ∀ p ∈ S, ∀ i < n, p ∈ E i → ∀ j < n, p ∈ E j →
      i + m < j → ∃ t, i < t ∧ t < j ∧ p ∈ Y t) :
    c * (∑ i ∈ Finset.range n, μ.real (B i)) ≤
      ((m:ℝ) + 1) * (μ.real S + ∑ i ∈ Finset.range n, μ.real (Y i)) := by
  have hEf (i) (hi : i ∈ Finset.range n) : μ (E i) ≠ ∞ :=
    ((measure_mono (hES i (Finset.mem_range.mp hi))).trans_lt hfin).ne
  have hYf (i) (hi : i ∈ Finset.range n) : μ (Y i) ≠ ∞ :=
    ((measure_mono (hYS i (Finset.mem_range.mp hi))).trans_lt hfin).ne
  have ht : (∑ i ∈ Finset.range n, μ (Y i)) ≠ ∞ :=
    (ENNReal.sum_lt_top.mpr fun i hi => (hYf i hi).lt_top).ne
  have h := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by finiteness : (m + 1 : ℝ≥0∞) ≠ ∞)
      (ENNReal.add_ne_top.mpr ⟨hfin.ne,ht⟩))
    (stopping_measure_sum_nat μ hS hE hY hES hsep)
  rw [ENNReal.toReal_sum hEf, ENNReal.toReal_mul, ENNReal.toReal_add hfin.ne ht,
    ENNReal.toReal_sum hYf, ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_natCast, ENNReal.toReal_one] at h
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum fun i hi => hlower i (Finset.mem_range.mp hi)).trans h

end Parabolic
