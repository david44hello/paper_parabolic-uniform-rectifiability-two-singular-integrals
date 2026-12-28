-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

theorem exists_shell_ratio {s C : ℝ} (hs : 0 < s) (hC : 0 < C) :
    ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ C * τ ^ s ≤ 1 / (2*C) := by
  let x := min (1/2 : ℝ) (1/(2*C^2))
  have hx : 0 < x := by unfold x; positivity
  have hlt : x < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨x ^ s⁻¹, by positivity, Real.rpow_lt_one hx.le hlt (by positivity), ?_⟩
  rw [Real.rpow_inv_rpow hx.le hs.ne']
  calc
    _ ≤ C * (1/(2*C^2)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC.le
    _ = _ := by field_simp

variable {X : Type} [MeasurableSpace X] {μ : Measure X} {ρ f : X → ℝ}
  {s C τ R : ℝ}

def shell (ρ : X → ℝ) (a b : ℝ) : Set X := {q | a ≤ ρ q ∧ ρ q < b}

theorem measurable_shell (hρ : Measurable ρ) (a b : ℝ) : MeasurableSet (shell ρ a b) :=
  (measurableSet_le measurable_const hρ).inter (measurableSet_lt hρ measurable_const)

/-- A shell of fixed relative thickness contributes at least 1/(4C) whenever
the integrand dominates half the reciprocal s-power of the distance. -/
theorem shell_lower (hρ : Measurable ρ) (hs : 0 < s) (hC : 0 < C)
    (hτ : 0 < τ) (hlt : τ < 1) (hcost : C * τ ^ s ≤ 1 / (2*C)) (hR : 0 < R)
    (hfin : μ {x | ρ x < R} ≠ ∞)
    (hlow : R ^ s / C ≤ μ.real {x | ρ x < R})
    (hup : μ.real {x | ρ x < τ * R} ≤ C * (τ * R) ^ s)
    (hint : IntegrableOn f (shell ρ (τ * R) R) μ)
    (hf : ∀ᵐ x ∂μ, x ∈ shell ρ (τ * R) R → (ρ x) ^ (-s) / 2 ≤ f x) :
    1 / (4*C) ≤ ∫ x in shell ρ (τ * R) R, f x ∂μ := by
  have hrad : τ * R < R := mul_lt_of_lt_one_left hR hlt
  have sub : {x | ρ x < τ * R} ⊆ {x | ρ x < R} := fun _ h => lt_trans h hrad
  have eq : shell ρ (τ * R) R = {x | ρ x < R} \ {x | ρ x < τ * R} := by
    ext x
    simp only [shell, mem_ofPred_eq, mem_sdiff, not_lt, and_comm]
  have hmass : R ^ s / (2*C) ≤ μ.real (shell ρ (τ * R) R) := by
    rw [eq, measureReal_sdiff sub (measurableSet_lt hρ measurable_const) hfin]
    rw [Real.mul_rpow hτ.le hR.le, ← mul_assoc] at hup
    have hb := hup.trans (mul_le_mul_of_nonneg_right hcost (Real.rpow_nonneg hR.le s))
    linarith [show R ^ s / C = R ^ s / (2*C) + 1/(2*C) * R ^ s by ring]
  have hfinite : μ (shell ρ (τ * R) R) ≠ ∞ :=
    ne_top_of_le_ne_top hfin (measure_mono fun _ h => h.2)
  calc
    _ = R ^ s / (2*C) * (R ^ (-s) / 2) := by
      rw [Real.rpow_neg hR.le]
      have hpow := Real.rpow_pos_of_pos hR s
      field_simp
      norm_num
    _ ≤ μ.real (shell ρ (τ * R) R) * (R ^ (-s) / 2) :=
      mul_le_mul_of_nonneg_right hmass (by positivity)
    _ = ∫ _x in shell ρ (τ * R) R, R ^ (-s) / 2 ∂μ := by
      rw [setIntegral_const, smul_eq_mul]
    _ ≤ _ := by
      apply setIntegral_mono_on_ae (integrableOn_const hfinite) hint (measurable_shell hρ _ _)
      filter_upwards [hf] with x hx
      intro h
      exact le_trans (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos ((mul_pos hτ hR).trans_le h.1) h.2.le (by linarith))
        (by norm_num)) (hx h)


/-- A lower cutoff at relative scale τⁿ captures n disjoint shells.
Using half-open shells counts any mass on an intermediate sphere exactly once. -/
theorem shell_sum_lower (hρ : Measurable ρ) (hs : 0 < s) (hC : 0 < C)
    (hτ : 0 < τ) (hlt : τ < 1) (hcost : C * τ ^ s ≤ 1 / (2*C)) (hR : 0 < R)
    (hb : ∀ r : ℝ, 0 < r → r ≤ R → μ {x | ρ x < r} ≠ ∞ ∧
       r ^ s / C ≤ μ.real {x | ρ x < r} ∧ μ.real {x | ρ x < r} ≤ C * r ^ s)
    (n : ℕ) (hint : IntegrableOn f (shell ρ (τ ^ n * R) R) μ)
    (hf : ∀ᵐ x ∂μ, x ∈ shell ρ (τ ^ n * R) R → (ρ x) ^ (-s) / 2 ≤ f x) :
    (n : ℝ) / (4*C) ≤ ∫ x in shell ρ (τ ^ n * R) R, f x ∂μ := by
  induction n with
  | zero =>
    have he : shell ρ (τ^0 * R) R = ∅ := by
      ext x
      simp [shell, ← not_le]
    rw [he, setIntegral_empty]
    simp
  | succ n ih =>
    let r := τ ^ n * R
    have hr : 0 < r := by unfold r; positivity
    have hrR : r ≤ R := mul_le_of_le_one_left hR.le (pow_le_one₀ hτ.le hlt.le)
    have hinner : τ * r < r := mul_lt_of_lt_one_left hr hlt
    rw [pow_succ', mul_assoc] at hint hf ⊢
    have sub₁ : shell ρ (τ*r) r ⊆ shell ρ (τ*r) R := fun _ h => ⟨h.1,h.2.trans_le hrR⟩
    have sub₂ : shell ρ r R ⊆ shell ρ (τ*r) R := fun _ h => ⟨hinner.le.trans h.1,h.2⟩
    have split : shell ρ (τ*r) R = shell ρ (τ*r) r ∪ shell ρ r R := by
      refine Set.Subset.antisymm ?_ (union_subset sub₁ sub₂)
      intro x hx
      rcases lt_or_ge (ρ x) r with h|h
      · exact Or.inl ⟨hx.1,h⟩
      · exact Or.inr ⟨h,hx.2⟩
    have disj : Disjoint (shell ρ (τ*r) r) (shell ρ r R) :=
      Set.disjoint_left.mpr fun _ h₁ h₂ => h₁.2.not_ge h₂.1
    have first := shell_lower hρ hs hC hτ hlt hcost hr (hb r hr hrR).1 (hb r hr hrR).2.1
      (hb (τ*r) (mul_pos hτ hr) (hinner.le.trans hrR)).2.2 (hint.mono_set sub₁)
      (hf.mono fun _ h hx => h (sub₁ hx))
    have rest := ih (hint.mono_set sub₂) (hf.mono fun _ h hx => h (sub₂ hx))
    rw [split, setIntegral_union disj (measurable_shell hρ _ _) (hint.mono_set sub₁)
      (hint.mono_set sub₂), Nat.cast_succ, add_div, add_comm]
    exact add_le_add first rest

end Parabolic
