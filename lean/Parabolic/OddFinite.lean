-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddRaw

@[expose] public section
open Set
open scoped ContDiff
noncomputable section
namespace Parabolic.Odd

private theorem finite_shell_smooth (d : ℕ) :
    ContDiffOn ℝ ∞ (fun z : Point d => shellCut (gauge z)) ({0}ᶜ : Set (Point d)) := by
  intro z hz
  have hpos := (gauge_nonneg z).lt_of_ne (Ne.symm (mt (gauge_eq_zero_iff z).mp hz))
  have hg := CutPrimitive.smooth_gauge hpos
  exact ((contDiff_χ.contDiffAt.comp z (contDiffAt_const.mul hg)).sub
    (contDiff_χ.contDiffAt.comp z hg)).contDiffWithinAt

private theorem finite_scaled_smooth {d : ℕ} {s r : ℝ} {P : ℕ → ℝ} {K : Point d → ℝ}
    (hK : OddClass s P K) (hr : 0 < r) :
    ContDiffOn ℝ ∞ (fun w => r ^ s * K (scale r w)) ({0}ᶜ : Set (Point d)) := by
  have hsc : ContDiff ℝ ∞ (scale r : Point d → Point d) := by unfold scale; fun_prop
  have hm : MapsTo (scale r) ({0}ᶜ : Set (Point d)) {0}ᶜ := by
    intro z hz he
    have h := scale_inv_scale hr z
    change scale r z = 0 at he
    rw [he] at h
    exact hz (h.symm.trans (by simp [scale]))
  exact contDiffOn_const.mul (hK.2.1.comp hsc.contDiffOn hm)

/-- The order-j bound for a cut block needs common seminorm estimates
only through order j. Higher bounds in the odd class may vary freely. -/
theorem raw_derivative_bound_of_le (d : ℕ) (s : ℝ) (B : ℕ → ℝ) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℕ → ℝ, (∀ i : ℕ, i ≤ j → P i ≤ B i) →
      ∀ K : Point d → ℝ, OddClass s P K → ∀ r : ℝ, 0 < r →
      ∀ z, ‖iteratedFDeriv ℝ j (raw s r K) z‖ ≤ C := by
  choose C hC using fun i : ℕ => odd_annulus_derivative_bound (finite_shell_smooth d) i
  let M := ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * |C i| * |B (j - i)|
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨M + 1, by positivity, ?_⟩
  intro P hP K hK r hr z
  by_cases hz : gauge z ∈ Icc (1 / 2) 2
  · have h₀ : z ∈ ({0}ᶜ : Set (Point d)) := by
      change z ≠ 0
      rintro rfl
      have h := hz.1
      norm_num [gauge_zero] at h
    have hopen : IsOpen ({0}ᶜ : Set (Point d)) := isOpen_compl_singleton
    have hmul := norm_iteratedFDerivWithin_mul_le (finite_shell_smooth d)
      (finite_scaled_smooth hK hr) hopen.uniqueDiffOn h₀ (n := j) (by simp)
    have he (i : ℕ) (f : Point d → ℝ) :
        iteratedFDerivWithin ℝ i f {0}ᶜ z = iteratedFDeriv ℝ i f z :=
      iteratedFDerivWithin_of_isOpen i hopen h₀
    simp_rw [he] at hmul
    refine hmul.trans (le_trans ?_ (le_add_of_nonneg_right zero_le_one : M ≤ M + 1))
    refine Finset.sum_le_sum fun i _ => ?_
    have hc := (hC i z hz).trans (le_abs_self _)
    have hb := (hK.2.2 (j - i) r hr z hz).trans (hP (j - i) (Nat.sub_le j i))
    exact mul_le_mul (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))
      (hb.trans (le_abs_self _)) (norm_nonneg _) (by positivity)
  · have hzero : iteratedFDeriv ℝ j (raw s r K) z = 0 := by
      by_contra hn
      exact hz (raw_tsupport s r K
        (support_iteratedFDeriv_subset (𝕜 := ℝ) (f := raw s r K) j hn))
    rw [hzero, norm_zero]
    positivity

/-- A single block constant for all kernels with the same three upper
bounds on the normalized annular seminorms of orders zero, one and two. -/
theorem raw_uniform_three (d : ℕ) (s : ℝ) (B : ℕ → ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ P : ℕ → ℝ, (∀ j : ℕ, j ≤ 2 → P j ≤ B j) →
      ∀ K : Point d → ℝ, OddClass s P K → ∀ r : ℝ, 0 < r →
      SmoothBlock A (raw s r K) ∧ spatialOdd (raw s r K) ∧
      ∀ z, gauge z ≤ 1 / 2 ∨ 2 ≤ gauge z → raw s r K z = 0 := by
  obtain ⟨A₀, h₀, H₀⟩ := raw_derivative_bound_of_le d s B 0
  obtain ⟨A₁, h₁, H₁⟩ := raw_derivative_bound_of_le d s B 1
  obtain ⟨A₂, h₂, H₂⟩ := raw_derivative_bound_of_le d s B 2
  refine ⟨A₀ + A₁ + A₂, by positivity, ?_⟩
  intro P hP K hK r hr
  refine ⟨⟨raw_smooth hK hr, ?_, ?_, ?_⟩, raw_spatialOdd hK hr, raw_zero s r K⟩
  · intro z
    have h := H₀ P (fun i hi => hP i (by omega)) K hK r hr z
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact h.trans (by linarith)
  · intro z
    rw [← norm_iteratedFDeriv_one]
    exact (H₁ P (fun i hi => hP i (by omega)) K hK r hr z).trans (by linarith)
  · intro z
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact (H₂ P hP K hK r hr z).trans (by linarith)

end Parabolic.Odd
