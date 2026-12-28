-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Definitions

@[expose] public section
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {κ ι α : Type*}

/-- A finite sum of independent suprema is the supremum over simultaneous
admissible selections. The selection can be arbitrary outside the finset. -/
theorem sum_iSup_eq_iSup_choices [Nonempty α] (S : Finset κ) (U : κ → Set α)
    (f : κ → α → ℝ≥0∞) (hne : ∀ x ∈ S, (U x).Nonempty) :
    (∑ x ∈ S, ⨆ g ∈ U x, f x g) =
      ⨆ u : {u : κ → α // ∀ x ∈ S, u x ∈ U x}, ∑ x ∈ S, f x (u.val x) := by
  classical
  let V := {u : κ → α // ∀ x ∈ S, u x ∈ U x}
  choose! u₀ hu₀ using hne
  let F := fun x (u : V) => f x (u.val x)
  have he (x) (hx : x ∈ S) : (⨆ g ∈ U x, f x g) = ⨆ u : V, F x u := by
    refine le_antisymm (iSup₂_le fun g hg => ?_) (iSup_le fun u =>
      le_iSup₂_of_le (u.val x) (u.property x hx) le_rfl)
    have hu : ∀ y ∈ S, Function.update u₀ x g y ∈ U y := by
      intro y hy
      by_cases hyx : y = x
      · subst y
        simpa using hg
      · rw [Function.update_of_ne hyx]
        exact hu₀ y hy
    exact le_iSup_of_le (⟨Function.update u₀ x g, hu⟩ : V) (by simp [F])
  rw [Finset.sum_congr rfl he]
  apply ENNReal.finsetSum_iSup
  intro u v
  let w := fun x => if F x u ≤ F x v then v.val x else u.val x
  have hw : ∀ x ∈ S, w x ∈ U x := by
    intro x hx
    unfold w
    split
    · exact v.property x hx
    · exact u.property x hx
  refine ⟨⟨w, hw⟩, fun x => ?_⟩
  change F x u ≤ f x (w x) ∧ F x v ≤ f x (w x)
  unfold w
  split
  · exact ⟨by assumption, le_rfl⟩
  · exact ⟨le_rfl, le_of_not_ge (by assumption)⟩

variable {I : Finset ℤ} {J : ℤ → Finset ι} {U : ℤ → ι → Set α}
  {f : ℤ → ι → α → ℝ≥0∞} {A : ℝ≥0∞}

/-- A uniform bound for one test chosen independently at each level and
center bounds the sum of the individual test suprema. -/
theorem sum_iSup_le_of_choices [Nonempty α]
    (hne : ∀ i ∈ I, ∀ x ∈ J i, (U i x).Nonempty)
    (h : ∀ u : ℤ → ι → α, (∀ i ∈ I, ∀ x ∈ J i, u i x ∈ U i x) →
      ∑ i ∈ I, ∑ x ∈ J i, f i x (u i x) ≤ A) :
    ∑ i ∈ I, ∑ x ∈ J i, ⨆ g ∈ U i x, f i x g ≤ A := by
  have hpair : ∀ z ∈ I.sigma J, (U z.1 z.2).Nonempty := by
    intro z hz
    obtain ⟨hi, hx⟩ := Finset.mem_sigma.mp hz
    exact hne _ hi _ hx
  rw [Finset.sum_sigma', sum_iSup_eq_iSup_choices (I.sigma J)
    (fun z => U z.1 z.2) (fun z => f z.1 z.2) hpair]
  refine iSup_le fun u => ?_
  rw [Finset.sum_sigma]
  exact h (fun i x => u.val ⟨i, x⟩) fun i hi x hx =>
    u.property ⟨i, x⟩ (Finset.mem_sigma.mpr ⟨hi, hx⟩)

/-- A weighted counting bound for any family of nonnegative scores.
The threshold is finite and nonzero, but the total bound may be infinite. -/
theorem sum_superlevel_le {F : ℤ → ι → ℝ≥0∞} (w : ℤ → ι → ℝ≥0∞)
    {t : ℝ≥0∞} (ht : t ≠ 0) (ht' : t ≠ ∞)
    (hF : ∑ i ∈ I, ∑ x ∈ J i, F i x ≤ A) :
    (∑ i ∈ I, ∑ x ∈ (J i).filter (fun x => t * w i x ≤ F i x), w i x) ≤ A / t := by
  rw [ENNReal.le_div_iff_mul_le (.inl ht) (.inl ht'), mul_comm, Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) hF
  rw [Finset.mul_sum]
  refine le_trans (Finset.sum_le_sum fun x hx => (Finset.mem_filter.mp hx).2) ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun _ _ _ => zero_le)

/-- Independent finite testing followed by a superlevel estimate. The
weight can depend on both the depth and the center. -/
theorem sum_superlevel_iSup_le_of_choices [Nonempty α] (w : ℤ → ι → ℝ≥0∞)
    {t : ℝ≥0∞} (ht : t ≠ 0) (ht' : t ≠ ∞)
    (hne : ∀ i ∈ I, ∀ x ∈ J i, (U i x).Nonempty)
    (h : ∀ u : ℤ → ι → α, (∀ i ∈ I, ∀ x ∈ J i, u i x ∈ U i x) →
      ∑ i ∈ I, ∑ x ∈ J i, f i x (u i x) ≤ A) :
    (∑ i ∈ I, ∑ x ∈ (J i).filter (fun x => t * w i x ≤ ⨆ g ∈ U i x, f i x g), w i x)
      ≤ A / t :=
  sum_superlevel_le w ht ht' (sum_iSup_le_of_choices hne h)

/-- The Section 5 Bessel superlevel estimate with length weight ℓᵢ^s.
The non-strict threshold includes equality even for unattained suprema. -/
theorem bessel_superlevel_le [Nonempty α] (ℓ : ℤ → ℝ) (s : ℝ) {b : ℝ} (hb : 0 < b)
    (hne : ∀ i ∈ I, ∀ x ∈ J i, (U i x).Nonempty)
    (h : ∀ u : ℤ → ι → α, (∀ i ∈ I, ∀ x ∈ J i, u i x ∈ U i x) →
      ∑ i ∈ I, ∑ x ∈ J i, f i x (u i x) ≤ A) :
    (∑ i ∈ I, ∑ _x ∈ (J i).filter
      (fun x => ENNReal.ofReal (b ^ 2 * ℓ i ^ s) ≤ ⨆ g ∈ U i x, f i x g),
        ENNReal.ofReal (ℓ i ^ s)) ≤ A / ENNReal.ofReal (b ^ 2) := by
  simp_rw [ENNReal.ofReal_mul (sq_nonneg b)]
  exact sum_superlevel_iSup_le_of_choices (fun i _ => ENNReal.ofReal (ℓ i ^ s))
    (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hb)).ne' ENNReal.ofReal_ne_top hne h

end Parabolic
