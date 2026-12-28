-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Propagation
public import Parabolic.Seeds
public import Parabolic.ProjectionSeeds
public import Parabolic.ScalarSeeds

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d k : ℕ} {s M C ε : ℝ} {μ : Measure (Point d)}

theorem Annular.increase {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Point d → E} {N : ℝ} (h : Annular par μ K M) (hle : M ≤ N) :
    Annular par μ K N := by
  intro a b ha hab f hf
  obtain ⟨h₁,h₂,h₃⟩ := h a b ha hab f hf
  exact ⟨h₁,h₂,h₃.trans (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hle) zero_le)⟩

theorem Square.increase {N : ℝ} (h : Square par μ s k M) (hle : M ≤ N) :
    Square par μ s k N := by
  intro p hp R hR
  exact (h p hp R hR).trans (ENNReal.ofReal_le_ofReal
    (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hR.le _)))

theorem either_heat_even (hs : 0 < s) (hM : 0 < M) (hμ : ADR par s C μ)
    (h : Annular par μ (forwardHeat s) M ∨ Annular par μ (evenHeat s) M) :
    Annular par μ (evenHeat s) ((1+Real.sqrt d)*M) :=
  h.elim (annular_evenHeat_of_forwardHeat' hs hμ hM.le) fun he =>
    he.increase (le_mul_of_one_le_left hM.le (le_add_of_nonneg_right (Real.sqrt_nonneg _)))

/-- The uniform flatness function may be chosen before it is known that
any measure satisfies the testing hypotheses. -/
theorem propagation_from_seeds (hCao : Inputs.Cao31 d k) (hkd : k < d)
    (he : s = (k:ℝ)+2) (hC : 0 < C) (hM : 0 < M)
    (F : Measure (Point d) → Prop) {b : ℝ} (hb : 0 < b) (f : ℝ → ℝ)
    (hseed : ∀ μ, ADR par s C μ → F μ →
      Annular par μ (evenHeat s) M ∧ Spread μ b ∧ Flat μ k f) :
    ∃ K : ℝ, 0 < K ∧ ∀ μ, ADR par s C μ → F μ → Square par μ s k K := by
  subst s
  by_cases hex : ∃ μ, ADR par ((k:ℝ)+2) C μ ∧ F μ
  · obtain ⟨ν,hν,hF⟩ := hex
    obtain ⟨K,hK,hprop⟩ := propagation hCao hkd hC hb hM (hseed ν hν hF).2.2.1
    refine ⟨K,hK,?_⟩
    intro μ hμ ht
    obtain ⟨hop,hsp,hflat⟩ := hseed μ hμ ht
    exact hprop μ hμ hsp hflat hop
  exact ⟨1,one_pos,fun μ hμ ht => (hex ⟨μ,hμ,ht⟩).elim⟩

/-- Theorem 1.2, implication from HSDC and either heat estimate to
the vertical square estimate in codimension one or two. -/
theorem low_codimension_square (hh : Inputs.HLYY11i (groupDiff d))
    (hj : Inputs.ProductLimit (par : Diff d)) (hCao : Inputs.Cao31 d k)
    (hk : k < d) (hd : d ≤ k+2) (hC : 0 < C) (hM : 0 < M) (hε : 0 < ε) :
    let s := (k:ℝ)+2
    ∃ N : ℝ, 0 < N ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      HSDC par μ s C k ε M →
      (Annular par μ (forwardHeat s) M ∨ Annular par μ (evenHeat s) M) →
      Square par μ s k N := by
  intro s
  have hs : 0 < s := by unfold s; positivity
  have hsd : (d:ℝ) ≤ s := by unfold s; exact_mod_cast hd
  let A := (1+Real.sqrt d)*M
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨b,f,hb,_,hseed⟩ := hsdc_flat hh hj hk (rfl : s = (k:ℝ)+2) hsd hA hC hε M hM
  let F := fun μ : Measure (Point d) => HSDC par μ s C k ε M ∧
    (Annular par μ (forwardHeat s) M ∨ Annular par μ (evenHeat s) M)
  have h (μ) (hμ : ADR par s C μ) (ht : F μ) :
      Annular par μ (evenHeat s) A ∧ Spread μ b ∧ Flat μ k f := by
    have hop := either_heat_even hs hM hμ ht.2
    exact ⟨hop,hseed _ hμ hop ht.1⟩
  obtain ⟨N,hN,hprop⟩ := propagation_from_seeds hCao hk rfl hC hA F hb f h
  exact ⟨N,hN,fun μ hμ he ht => hprop μ hμ ⟨he,ht⟩⟩


/-- The projection alternative needs no product-limit input. -/
theorem projection_square (hh : Inputs.HLYY11i (groupDiff d))
    (hCao : Inputs.Cao31 d k) (hk : k < d) (he : s = (k:ℝ)+2)
    (hC : 0 < C) (hM : 0 < M) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      (Annular par μ (forwardHeat s) M ∨ Annular par μ (evenHeat s) M) →
      Projection μ ε → Square par μ s k K := by
  have hs : 0 < s := by rw [he]; positivity
  let A := (1+Real.sqrt d)*M
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨f,_,hseed⟩ := projection_flat hh hk he hA hε C hC
  let F := fun μ : Measure (Point d) =>
    (Annular par μ (forwardHeat s) M ∨ Annular par μ (evenHeat s) M) ∧ Projection μ ε
  have h (μ) (hμ : ADR par s C μ) (ht : F μ) :
      Annular par μ (evenHeat s) A ∧ Spread μ (ε/16) ∧ Flat μ k f := by
    have hop := either_heat_even hs hM hμ ht.1
    exact ⟨hop,hseed _ hμ hop ht.2⟩
  obtain ⟨N,hN,hprop⟩ := propagation_from_seeds hCao hk he hC hA F (by positivity) f h
  exact ⟨N,hN,fun μ hμ ha ht => hprop μ hμ ⟨ha,ht⟩⟩

/-- The scalar alternative gives the same square estimate. -/
theorem scalar_square (hh : Inputs.HLYY11i (groupDiff d))
    (hj : Inputs.ProductLimit (par : Diff d)) (hCao : Inputs.Cao31 d k)
    (hk : k < d) (he : s = (k:ℝ)+2) (hC : 0 < C) (hM : 0 < M) :
    ∃ K : ℝ, 0 < K ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      (Annular par μ (forwardHeat s) M ∨ Annular par μ (evenHeat s) M) →
      Annular par μ (scalar s) M → Square par μ s k K := by
  have hs : 0 < s := by rw [he]; positivity
  let A := (1+Real.sqrt d)*M
  have hA : 0 < A := by unfold A; positivity
  have hMA : M ≤ A := le_mul_of_one_le_left hM.le (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  obtain ⟨b,f,hb,_,hseed⟩ := scalar_flat hh hj hk he hA hC
  let F := fun μ : Measure (Point d) =>
    (Annular par μ (forwardHeat s) M ∨ Annular par μ (evenHeat s) M) ∧ Annular par μ (scalar s) M
  have h (μ) (hμ : ADR par s C μ) (ht : F μ) :
      Annular par μ (evenHeat s) A ∧ Spread μ b ∧ Flat μ k f := by
    have hop := either_heat_even hs hM hμ ht.1
    exact ⟨hop,hseed _ hμ hop (ht.2.increase hMA)⟩
  obtain ⟨N,hN,hprop⟩ := propagation_from_seeds hCao hk he hC hA F hb f h
  exact ⟨N,hN,fun μ hμ ha ht => hprop μ hμ ⟨ha,ht⟩⟩

theorem criterion_dimension (hh : Inputs.HLYY11i (groupDiff d))
    (hj : Inputs.ProductLimit (par : Diff d)) (hd : 0 < d)
    (hs : 0 < s) (hs' : s < (d:ℝ)+2) (hM : 0 < M)
    (hμ : ADR par s C μ) (h : Criterion μ s M) :
    ∃ k : ℕ, k < d ∧ s = (k:ℝ)+2 := by
  rcases h with ⟨k,hk,he,_⟩ | ⟨hheat,haux⟩
  · exact ⟨k,hk,he⟩
  have he := either_heat_even hs hM hμ hheat
  have hA : 0 < (1+Real.sqrt d)*M := by positivity
  rcases haux with hq | hp
  · exact scalar_dimension hh hj hd hs hs' hA hμ he (hq.increase
      (le_mul_of_one_le_left hM.le (le_add_of_nonneg_right (Real.sqrt_nonneg _))))
  · exact projection_dimension hh hd hs hs' hA hμ he (inv_pos.mpr hM) hp

/-- Theorem 1.1, all analytic alternatives imply the geometric condition.
The dimension is determined by s and the square bound is uniform. -/
theorem criterion_geometric (hh : Inputs.HLYY11i (groupDiff d))
    (hj : Inputs.ProductLimit (par : Diff d)) (hCao : ∀ k < d, Inputs.Cao31 d k)
    (hd : 0 < d) (hs : 0 < s) (hs' : s < (d:ℝ)+2) (hC : 0 < C) (hM : 0 < M) :
    ∃ N : ℝ, 0 < N ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      Criterion μ s M → Geometric μ s N := by
  by_cases hex : ∃ k : ℕ, k < d ∧ s = (k:ℝ)+2
  · obtain ⟨k,hk,he⟩ := hex
    obtain ⟨P,hP,hp⟩ := projection_square hh (hCao k hk) hk he hC hM (inv_pos.mpr hM)
    obtain ⟨Q,hQ,hq⟩ := scalar_square hh hj (hCao k hk) hk he hC hM
    refine ⟨max M (max P Q),lt_max_of_lt_left hM,?_⟩
    intro μ hμ h
    rcases h with ⟨j,hj,he',hS⟩ | ⟨hheat,haux⟩
    · exact ⟨j,hj,he',hS.increase (le_max_left _ _)⟩
    refine ⟨k,hk,he,?_⟩
    rcases haux with hu | hu
    · exact (hq μ hμ hheat hu).increase ((le_max_right _ _).trans (le_max_right _ _))
    · exact (hp μ hμ hheat hu).increase ((le_max_left _ _).trans (le_max_right _ _))
  exact ⟨1,one_pos,fun _ hμ h => (hex (criterion_dimension hh hj hd hs hs' hM hμ h)).elim⟩

end Parabolic
