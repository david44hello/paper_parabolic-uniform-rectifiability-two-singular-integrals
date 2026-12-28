-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeatSmooth
public import Parabolic.AnnularScale

@[expose] public section
open Set
open scoped ContDiff
noncomputable section
namespace Parabolic

variable {d : ℕ} {s : ℝ}

theorem forwardHeat_scale (s : ℝ) {a : ℝ} (ha : 0 < a) (z : Point d) :
    forwardHeat s (scale a z) = (a ^ (-s)) • forwardHeat s z := by
  have ht : 0 < (scale a z).2 ↔ 0 < z.2 := mul_pos_iff_of_pos_left (sq_pos_of_pos ha)
  by_cases h : 0 < z.2
  · simp [forwardHeat, ht.mpr h, h, evenHeat_scale s ha]
  · simp [forwardHeat, mt ht.mp h, h]

theorem evenHeat_spatial_odd (s : ℝ) (x : Space d) (t : ℝ) :
    evenHeat s (-x, t) = -evenHeat s (x, t) := by
  simp [evenHeat, heat]

theorem forwardHeat_spatial_odd (s : ℝ) (x : Space d) (t : ℝ) :
    forwardHeat s (-x, t) = -forwardHeat s (x, t) := by
  by_cases h : 0 < t <;> simp [forwardHeat, h, evenHeat_spatial_odd]

theorem isCompact_odd_annulus (d : ℕ) :
    IsCompact {z : Point d | gauge z ∈ Icc (1 / 2) 2} := by
  refine (isCompact_closedBall (0 : Point d) 2).of_isClosed_subset
    (isClosed_Icc.preimage continuous_gauge) ?_
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  refine ⟨(spatial_le_gauge z).trans hz.2, ?_⟩
  have h4 := pow_le_pow_left₀ (show 0 ≤ gauge z from Real.sqrt_nonneg _) hz.2 4
  rw [gauge_fourth] at h4
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sq_abs]
  nlinarith [show 0 ≤ ‖z.1‖ ^ 4 by positivity]

/-- The derivatives of a smooth function away from zero are bounded on
the closed annulus used in the odd kernel class. -/
theorem odd_annulus_derivative_bound {f : Point d → ℝ}
    (hf : ContDiffOn ℝ ∞ f ({0}ᶜ : Set (Point d))) (j : ℕ) :
    ∃ B : ℝ, ∀ z : Point d, gauge z ∈ Icc (1 / 2) 2 →
      ‖iteratedFDeriv ℝ j f z‖ ≤ B := by
  have hc : ContinuousOn (iteratedFDeriv ℝ j f) ({0}ᶜ : Set (Point d)) :=
    ContinuousOn.continuousOn_iteratedFDeriv hf isClosed_singleton.isOpen_compl (by simp)
  apply (isCompact_odd_annulus d).exists_bound_of_continuousOn
  apply hc.mono
  intro z hz he
  have hz' : 1 / 2 ≤ gauge z := hz.1
  have h0 : z = 0 := he
  rw [h0] at hz'
  norm_num [gauge] at hz'

theorem OddClass.mono {B B' : ℕ → ℝ} {K : Point d → ℝ}
    (h : OddClass s B K) (hle : ∀ j, B j ≤ B' j) : OddClass s B' K :=
  ⟨h.1, h.2.1, fun j r hr z hz => (h.2.2 j r hr z hz).trans (hle j)⟩

/-- Homogeneity makes every rescaled coordinate identical to the original
function on the whole space, so all iterated derivative bounds are uniform. -/
theorem oddClass_coordinates_of_homogeneous {K : Point d → Space d}
    (hodd : ∀ x t, K (-x, t) = -K (x, t))
    (hsmooth : ContDiffOn ℝ ∞ K ({0}ᶜ : Set (Point d)))
    (hscale : ∀ r : ℝ, 0 < r → ∀ z, K (scale r z) = r ^ (-s) • K z) :
    ∃ B : ℕ → ℝ, (∀ j, 0 < B j) ∧ ∀ i : Fin d, OddClass s B (fun z => K z i) := by
  have hc (i : Fin d) :
      ContDiffOn ℝ ∞ (fun z => K z i) ({0}ᶜ : Set (Point d)) :=
    (EuclideanSpace.proj i : StrongDual ℝ (Space d)).contDiff.comp_contDiffOn hsmooth
  choose b hb using fun (i : Fin d) (j : ℕ) => odd_annulus_derivative_bound (hc i) j
  let B := fun j => 1 + ∑ i : Fin d, |b i j|
  have hsum (j) : 0 ≤ ∑ i : Fin d, |b i j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨B, fun j => add_pos_of_pos_of_nonneg zero_lt_one (hsum j), ?_⟩
  intro i
  refine ⟨?_, hc i, ?_⟩
  · intro x t _
    simp only [hodd, PiLp.neg_apply]
  intro j r hr z hz
  have he : (fun w => r ^ s * K (scale r w) i) = fun w => K w i := by
    funext w
    rw [hscale r hr, PiLp.smul_apply, smul_eq_mul, ← mul_assoc, ← Real.rpow_add hr,
      add_neg_cancel, Real.rpow_zero, one_mul]
  rw [he]
  refine (hb i j z hz).trans ((le_abs_self _).trans ?_)
  exact le_add_of_nonneg_of_le zero_le_one (Finset.single_le_sum
    (f := fun l => |b l j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))

/-- One positive sequence controls all coordinates of both spatial heat
kernels, uniformly over positive dilations. -/
theorem exists_heat_oddClass (d : ℕ) (s : ℝ) :
    ∃ B : ℕ → ℝ, (∀ j, 0 < B j) ∧
      (∀ i : Fin d, OddClass s B (fun z : Point d => evenHeat s z i)) ∧
      (∀ i : Fin d, OddClass s B (fun z : Point d => forwardHeat s z i)) := by
  obtain ⟨E, hE, he⟩ := oddClass_coordinates_of_homogeneous (d := d) (s := s)
    (evenHeat_spatial_odd s) (contDiffOn_evenHeat s) (fun _ hr => evenHeat_scale s hr)
  obtain ⟨F, _, hf⟩ := oddClass_coordinates_of_homogeneous (d := d) (s := s)
    (forwardHeat_spatial_odd s) (contDiffOn_forwardHeat s) (fun _ hr => forwardHeat_scale s hr)
  exact ⟨fun j => max (E j) (F j), fun j => lt_max_of_lt_left (hE j),
    fun i => (he i).mono (fun _ => le_max_left _ _),
    fun i => (hf i).mono (fun _ => le_max_right _ _)⟩

end Parabolic
