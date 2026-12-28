-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.DominanceSum

@[expose] public section
open MeasureTheory Finset
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {X : Type*} {n : ℕ} {S : Set X} {D : ℕ → Set X}
  {β α Θ : ℕ → X → ℝ} {ρ M b a τ A : ℝ}

private def maskedSum (n : ℕ) (D : ℕ → Set X) (f : ℕ → X → ℝ) (p : X) : ℝ :=
  ∑ i ∈ range n, (D i).indicator (f i) p

/-- Masking by the decreasing active sets keeps the entire ancestry
of every active level and makes the large-beta term vanish after stopping. -/
private theorem masked_dominance (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hM : 1 < M)
    (hb : 0 < b) (ha : 0 < a) (hτ : 0 < τ)
    (hsmall : (M ^ 2)⁻¹ * (1 - ρ ^ 2)⁻¹ ≤ 1 / 4)
    (hdec : ∀ i < n, ∀ j ≤ i, D i ⊆ D j)
    (hβ : ∀ i < n, ∀ p ∈ D i, 0 ≤ β i p ∧ β i p ≤ A)
    (hdetect : ∀ p ∈ S, ∀ i < n, p ∈ D i → 0 < β i p → β i p ≤ τ →
      M * ρ ^ i ≤ β i p → (∀ j ≤ i, ρ ^ (i - j) * β j p ≤ M * β i p) →
        b * β i p ≤ Θ i p ∨ a ≤ α i p) (p : X) (hp : p ∈ S) :
    (3 / 4 : ℝ) * maskedSum n D (fun i x => (β i x) ^ 2) p ≤
      M ^ 2 / (1 - ρ ^ 2) + maskedSum n D (fun i x => (Θ i x) ^ 2) p / b ^ 2 +
      τ ^ 2 / a ^ 2 * maskedSum n D (fun i x => (α i x) ^ 2) p +
      maskedSum n (fun i => D i ∩ {x | τ < β i x}) (fun _ _ => A ^ 2) p := by
  have hlo (i : ℕ) (hi : i < n) : 0 ≤ (D i).indicator (β i) p := by
    by_cases hpi : p ∈ D i
    · rw [Set.indicator_of_mem hpi]
      exact (hβ i hi p hpi).1
    · rw [Set.indicator_of_notMem hpi]
  have hup (i : ℕ) (hi : i < n) : (D i).indicator (β i) p ≤ |A| := by
    by_cases hpi : p ∈ D i
    · rw [Set.indicator_of_mem hpi]
      exact (hβ i hi p hpi).2.trans (le_abs_self _)
    · rw [Set.indicator_of_notMem hpi]
      exact abs_nonneg _
  have hd (i : ℕ) (hi : i < n) (hpos : 0 < (D i).indicator (β i) p)
      (ht : (D i).indicator (β i) p ≤ τ) (hm : M * ρ ^ i ≤ (D i).indicator (β i) p)
      (hanc : ∀ j ≤ i, ρ ^ (i - j) * (D j).indicator (β j) p ≤ M * (D i).indicator (β i) p) :
      b * (D i).indicator (β i) p ≤ (D i).indicator (Θ i) p ∨ a ≤ (D i).indicator (α i) p := by
    have hpi : p ∈ D i := by
      by_contra hn
      rw [Set.indicator_of_notMem hn] at hpos
      exact lt_irrefl _ hpos
    simp only [Set.indicator_of_mem hpi] at hpos ht hm hanc ⊢
    refine hdetect p hp i hi hpi hpos ht hm fun j hj => ?_
    simpa only [Set.indicator_of_mem (hdec i hi j hj hpi)] using hanc j hj
  have h := dominance_sum (β := fun i => (D i).indicator (β i) p)
    (α := fun i => (D i).indicator (α i) p) (Θ := fun i => (D i).indicator (Θ i) p)
    hρ hρ₁ hM hb ha hτ hsmall hlo hup hd
  have hsq (i : ℕ) (f : X → ℝ) :
      ((D i).indicator f p) ^ 2 = (D i).indicator (fun x => (f x) ^ 2) p := by
    by_cases hi : p ∈ D i <;> simp [hi]
  have htail (i : ℕ) :
      (if τ < (D i).indicator (β i) p then |A| ^ 2 else 0) =
        (D i ∩ {x | τ < β i x}).indicator (fun _ => A ^ 2) p := by
    by_cases hi : p ∈ D i
    · by_cases ht : τ < β i p <;> simp [hi, ht]
    · simp [hi, not_lt.mpr hτ.le]
  simpa only [maskedSum, hsq, htail, sum_add_distrib, sum_div, mul_sum, add_assoc] using h

variable [MeasurableSpace X] {μ : Measure X}

private theorem maskedSum_integral {f : ℕ → X → ℝ}
    (hm : ∀ i < n, MeasurableSet (D i)) (hsub : ∀ i < n, D i ⊆ S)
    (hf : ∀ i < n, IntegrableOn (f i) (D i) μ) :
    IntegrableOn (maskedSum n D f) S μ ∧
      (∫ p in S, maskedSum n D f p ∂μ) = ∑ i ∈ range n, ∫ p in D i, f i p ∂μ := by
  have hi (i) (hi : i ∈ range n) : Integrable ((D i).indicator (f i)) (μ.restrict S) :=
    ((hf i (mem_range.mp hi)).integrable_indicator (hm i (mem_range.mp hi))).integrableOn
  refine ⟨integrable_finsetSum (range n) hi, ?_⟩
  unfold maskedSum
  rw [integral_finsetSum (range n) hi]
  refine sum_congr rfl fun i hi => ?_
  rw [setIntegral_indicator (hm i (mem_range.mp hi)),
    Set.inter_eq_self_of_subset_right (hsub i (mem_range.mp hi))]

private theorem integrate_charges {f g h k : X → ℝ} {u c v w : ℝ}
    (hS : MeasurableSet S) (hfin : μ S ≠ ∞)
    (hf : IntegrableOn f S μ) (hg : IntegrableOn g S μ)
    (hh : IntegrableOn h S μ) (hk : IntegrableOn k S μ)
    (hle : ∀ p ∈ S, c * f p ≤ u + g p / v + w * h p + k p) :
    c * (∫ p in S, f p ∂μ) ≤ u * μ.real S + (∫ p in S, g p ∂μ) / v +
      w * (∫ p in S, h p ∂μ) + (∫ p in S, k p ∂μ) := by
  have h₀ : IntegrableOn (fun _ => u) S μ := integrableOn_const hfin
  have h₁ : IntegrableOn (fun p => g p / v) S μ := Integrable.div_const hg v
  have h₂ : IntegrableOn (fun p => w * h p) S μ := Integrable.const_mul hh w
  have h₃ : IntegrableOn (fun p => u + g p / v) S μ := h₀.add h₁
  have h₄ : IntegrableOn (fun p => u + g p / v + w * h p) S μ := h₃.add h₂
  have hi : (∫ p in S, c * f p ∂μ) ≤ ∫ p in S, u + g p / v + w * h p + k p ∂μ :=
    setIntegral_mono_on (Integrable.const_mul hf c) (h₄.add hk) hS hle
  rw [integral_const_mul, integral_add h₄ hk, integral_add h₃ h₂, integral_add h₀ h₁,
    setIntegral_const, smul_eq_mul, mul_comm (μ.real S), integral_div, integral_const_mul] at hi
  exact hi

/-- Integrated dominance estimate for a finite stopped chain. All the
level hypotheses concern only indices strictly below n. -/
theorem dominance_integral (hρ : 0 < ρ) (hρ₁ : ρ < 1) (hM : 1 < M)
    (hb : 0 < b) (ha : 0 < a) (hτ : 0 < τ)
    (hsmall : (M ^ 2)⁻¹ * (1 - ρ ^ 2)⁻¹ ≤ 1 / 4)
    (hS : MeasurableSet S) (hfin : μ S ≠ ∞)
    (hD : ∀ i < n, MeasurableSet (D i)) (hsub : ∀ i < n, D i ⊆ S)
    (hdec : ∀ i < n, ∀ j ≤ i, D i ⊆ D j)
    (hm : ∀ i < n, Measurable (β i))
    (hβ : ∀ i < n, ∀ p ∈ D i, 0 ≤ β i p ∧ β i p ≤ A)
    (hβ₂ : ∀ i < n, IntegrableOn (fun p => (β i p) ^ 2) (D i) μ)
    (hα₂ : ∀ i < n, IntegrableOn (fun p => (α i p) ^ 2) (D i) μ)
    (hΘ₂ : ∀ i < n, IntegrableOn (fun p => (Θ i p) ^ 2) (D i) μ)
    (hdetect : ∀ p ∈ S, ∀ i < n, p ∈ D i → 0 < β i p → β i p ≤ τ →
      M * ρ ^ i ≤ β i p → (∀ j ≤ i, ρ ^ (i - j) * β j p ≤ M * β i p) →
        b * β i p ≤ Θ i p ∨ a ≤ α i p) :
    (3 / 4 : ℝ) * (∑ i ∈ range n, ∫ p in D i, (β i p) ^ 2 ∂μ) ≤
      M ^ 2 / (1 - ρ ^ 2) * μ.real S +
      (∑ i ∈ range n, ∫ p in D i, (Θ i p) ^ 2 ∂μ) / b ^ 2 +
      τ ^ 2 / a ^ 2 * (∑ i ∈ range n, ∫ p in D i, (α i p) ^ 2 ∂μ) +
      A ^ 2 * ∑ i ∈ range n, μ.real (D i ∩ {p | τ < β i p}) := by
  let E (i : ℕ) := D i ∩ {p | τ < β i p}
  have hE (i) (hi : i < n) : MeasurableSet (E i) :=
    (hD i hi).inter (measurableSet_lt measurable_const (hm i hi))
  have hES (i) (hi : i < n) : E i ⊆ S := Set.inter_subset_left.trans (hsub i hi)
  have hA₂ (i) (hi : i < n) : IntegrableOn (fun _ => A ^ 2) (E i) μ :=
    integrableOn_const (ne_top_of_le_ne_top hfin (measure_mono (hES i hi)))
  obtain ⟨hiβ, heβ⟩ := maskedSum_integral hD hsub hβ₂
  obtain ⟨hiΘ, heΘ⟩ := maskedSum_integral hD hsub hΘ₂
  obtain ⟨hiα, heα⟩ := maskedSum_integral hD hsub hα₂
  obtain ⟨hiE, heE⟩ := maskedSum_integral hE hES hA₂
  have hcharge := masked_dominance hρ hρ₁ hM hb ha hτ hsmall hdec hβ hdetect
  have h := integrate_charges hS hfin hiβ hiΘ hiα hiE hcharge
  rw [heβ, heΘ, heα, heE] at h
  refine h.trans_eq (congrArg₂ (· + ·) rfl ?_)
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [setIntegral_const, smul_eq_mul, mul_comm]

end Parabolic
