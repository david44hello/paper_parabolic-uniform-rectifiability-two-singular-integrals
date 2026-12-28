-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.MainResult
public import Parabolic.HOddResult
public import Parabolic.OddFinite

@[expose] public section
open MeasureTheory Set
noncomputable section
namespace Parabolic

namespace Odd

/-- The common dyadic argument in the two geometries. Choose the block,
operator, standard kernel, annular and maximal constants before allowing
the higher seminorms of the kernel to vary. -/
private theorem max_three {d k : ℕ} {δ : Diff d} {s C M : ℝ}
    (hδ : Homogeneous δ) (hsym : ∀ x y, gauge (δ x y) = gauge (δ y x))
    (hs : 0 < s) (hC : 0 < C) (B : ℕ → ℝ)
    (hinterval : ∀ A : ℝ, 0 < A → ∃ N : ℝ, 0 < N ∧
      ∀ μ : Measure (Point d), ADR δ s C μ → Square δ μ s k M →
      ∀ (a b : ℤ) (H : ℤ → Point d → ℝ),
        (∀ i ∈ Finset.Ico a b, SmoothBlock A (H i) ∧ spatialOdd (H i) ∧
          ∀ z, gauge z ≤ 1 / 2 ∨ 2 ≤ gauge z → H i z = 0) →
        OpBound δ μ (blockSum s (Finset.Ico a b) H) N)
    (hkernel : ∀ (P : ℕ → ℝ) (K : Point d → ℝ) (D : ℝ),
      OddClass s P K → 0 < D → P 0 ≤ D → P 1 ≤ D →
      Inputs.StandardKernel δ s D K ∧
      (∀ z, z ≠ 0 → |K z| ≤ D * gauge z ^ (-s)) ∧
      ∀ i, LowerCut s D (dyadicRadius i) K (rawLower K i))
    (hmax : ∀ D T : ℝ, 0 < D → 0 < T → ∃ L : ℝ, 0 < L ∧
      ∀ μ : Measure (Point d), ADR δ s C μ →
      ∀ K : Point d → ℝ, Inputs.StandardKernel δ s D K →
      Annular δ μ K T → MaxBound δ μ K L) :
    ∃ L : ℝ, 0 < L ∧ ∀ μ : Measure (Point d), ADR δ s C μ → Square δ μ s k M →
      ∀ P : ℕ → ℝ, (∀ j : ℕ, j ≤ 2 → P j ≤ B j) →
      ∀ K : Point d → ℝ, OddClass s P K → MaxBound δ μ K L := by
  obtain ⟨A, hA, hraw⟩ := raw_uniform_three d s B
  obtain ⟨N, _, hop⟩ := hinterval A hA
  let D := max 1 (max (B 0) (B 1))
  have hD : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨T, hT, hsharp⟩ := hδ.annular_of_dyadic hsym hs hC D N
  obtain ⟨L, hL, hbound⟩ := hmax D T hD hT
  refine ⟨L, hL, ?_⟩
  intro μ hμ hsq P hP K hK
  have h₀ : P 0 ≤ D := (hP 0 (by decide)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have h₁ : P 1 ≤ D := (hP 1 (by decide)).trans ((le_max_right _ _).trans (le_max_right _ _))
  obtain ⟨hstd, hsize, hcut⟩ := hkernel P K D hK hD h₀ h₁
  apply hbound μ hμ K hstd
  apply hsharp μ hμ K hstd.1 hsize (rawLower K) hcut
  intro a b hab
  rw [← blockSum_raw s K hab.le]
  exact hop μ hμ hsq a b _ (fun i _ => hraw P hP K hK _ (dyadic_pos i))

end Odd

/-- Parabolic maximal bounds with common seminorm estimates only through order two. -/
theorem square_to_odd_three {d k : ℕ} {C M : ℝ} (ha : Inputs.AHPar d)
    (hc : Inputs.CaoBestOn d k (range (lifted (d := d)))) (hu : Inputs.HLYYUniform d)
    (hk : k < d) (hC : 0 < C) (hM : 0 < M) (B : ℕ → ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ μ : Measure (Point d), ADR par ((k:ℝ)+2) C μ →
      Square par μ ((k:ℝ)+2) k M →
      ∀ P : ℕ → ℝ, (∀ j : ℕ, j ≤ 2 → P j ≤ B j) →
      ∀ K : Point d → ℝ, OddClass ((k:ℝ)+2) P K → MaxBound par μ K L := by
  have hs : 0 < (k : ℝ) + 2 := by positivity
  have hI := Odd.interval_bounds ha hc hk rfl hC hM
  refine Odd.max_three par_homogeneous gauge_par_comm hs hC B
    (fun _ hA => hI.remove_parity hA) ?_ (fun _ _ => Odd.max_of_annular_uniform hu hC hs)
  intro P K D hK hD h₀ h₁
  have hstd := Odd.standardKernel_of_le hK h₀ h₁
  refine ⟨hstd, ?_, Odd.rawLower_cut hs hD hstd⟩
  intro z hz
  have hg : 0 < gauge z :=
    (gauge_nonneg z).lt_of_ne (Ne.symm (mt (gauge_eq_zero_iff z).mp hz))
  have h := hstd.2 z 0 z (by simpa [par] using hg)
    (by simp only [par, sub_self, gauge_zero, sub_zero]; positivity)
  simpa only [par, sub_zero, Real.norm_eq_abs] using h.1

/-- The group estimate of Theorem 3.1 is also uniform when the seminorms
of order three and higher vary with the kernel. -/
theorem uniform_group_odd_three {n k : ℕ} {C M : ℝ}
    (ha : Inputs.AH123On n univ) (hb : Inputs.AH123AntiOn n univ)
    (hc : Inputs.CaoFits n k) (hu : Inputs.HLYYGroup n)
    (hk : k < n+n) (hC : 0 < C) (hM : 0 < M) (B : ℕ → ℝ) :
    let s := (k:ℝ)+2
    ∃ L : ℝ, 0 < L ∧ ∀ μ : Measure (Point (n+n)), ADR (groupDiff n) s C μ →
      Square (groupDiff n) μ s k M →
      ∀ P : ℕ → ℝ, (∀ j : ℕ, j ≤ 2 → P j ≤ B j) →
      ∀ K : Point (n+n) → ℝ, OddClass s P K → MaxBound (groupDiff n) μ K L := by
  intro s
  have hs : 0 < s := by unfold s; positivity
  have hI : Odd.Heis.IntervalBounds n k s C M :=
    Odd.Heis.interval_of_local ha hb hc hk rfl hC hM
      (fun N _ _ _ hA hB hP => Odd.Heis.anti_l1 n k N rfl hA hB hC hP)
      (fun N _ _ _ hA hB hP => Odd.Heis.symmetric_l1 n k N rfl hA hB hC hP)
  refine Odd.max_three (group_homogeneous n) gauge_groupDiff_comm hs hC B
    (fun _ hA => hI.remove_parity hA) ?_ (fun _ _ => Odd.Heis.max_of_annular_uniform hu hC hs)
  intro P K D hK hD h₀ h₁
  have hstd := Odd.Heis.standardKernel_of_le hK h₀ h₁
  have hg : GroupKernelBounds n s K D := hstd.2
  exact ⟨hstd, group_size hg, Odd.Heis.rawLower_cut hs hD hstd⟩

end Parabolic
