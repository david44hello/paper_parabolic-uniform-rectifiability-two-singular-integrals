-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Symmetrize

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Parabolic

/-- Local strong measurability and a common L² bound on an increasing
exhaustion imply the same global bound. -/
theorem eLpNorm_two_le_of_exhaust {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {S : ℕ → Set α} {f : α → E} {L : ℝ≥0∞}
    (hmono : Monotone S) (hcover : (⋃ n, S n) = univ)
    (hmeas : ∀ n, AEStronglyMeasurable f (μ.restrict (S n)))
    (hb : ∀ n, eLpNorm f 2 (μ.restrict (S n)) ≤ L) :
    AEStronglyMeasurable f μ ∧ eLpNorm f 2 μ ≤ L := by
  have hm := aestronglyMeasurable_iUnion_iff.mpr hmeas
  rw [hcover, Measure.restrict_univ] at hm
  refine ⟨hm, ennreal_le_of_sq_le_sq ?_⟩
  rw [eLpNorm_two_sq_eq_lintegral hm]
  have hd : Directed (· ⊆ ·) S := hmono.directed_le
  calc
    _ = ∫⁻ x in ⋃ n, S n, ‖f x‖ₑ ^ 2 ∂μ := by rw [hcover, Measure.restrict_univ]
    _ ≤ L ^ 2 := by
      rw [setLIntegral_iUnion_of_directed _ hd]
      refine iSup_le fun n => ?_
      rw [← eLpNorm_two_sq_eq_lintegral (hmeas n)]
      exact pow_le_pow_left (hb n) 2

variable {d : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {μ : Measure (Point d)} {K : Point d → F} {a b R M : ℝ} {f : Point d → ℝ}

/-- An annulus of outer radius b based in the R-ball only uses the measure
inside the concentric ball of radius R + b. -/
theorem annulus_restrict_eq (μ : Measure (Point d)) {p : Point d}
    (hp : p ∈ ball par 0 R) (a b : ℝ) :
    (μ.restrict (ball par 0 (R + b))).restrict {q | gauge (par p q) ∈ Ioo a b} =
      μ.restrict {q | gauge (par p q) ∈ Ioo a b} := by
  apply Measure.restrict_restrict_of_subset
  intro q hq
  exact (par_triangle 0 p q).trans_lt (add_lt_add (show gauge (par 0 p) < R from hp) hq.2)

/-- Transfer all three annular conclusions from the larger restricted measure
to the global integral evaluated on the inner ball. -/
theorem annular_on_inner_ball (ha : 0 < a) (hab : a < b) (hf : MemLp f 2 μ)
    (h : Annular par (μ.restrict (ball par 0 (R + b))) K M) :
    (∀ᵐ p ∂μ.restrict (ball par 0 R),
      IntegrableOn (fun q => f q • K (par p q)) {q | gauge (par p q) ∈ Ioo a b} μ) ∧
    AEStronglyMeasurable (integralOn par μ K f (Ioo a b)) (μ.restrict (ball par 0 R)) ∧
    eLpNorm (integralOn par μ K f (Ioo a b)) 2 (μ.restrict (ball par 0 R)) ≤
      ENNReal.ofReal M * eLpNorm f 2 μ := by
  let S := ball par (0 : Point d) R
  let T := ball par (0 : Point d) (R + b)
  have hs : MeasurableSet S :=
    isOpen_Iio.measurableSet.preimage
      (measurable_gauge.comp (measurable_const.sub measurable_id))
  have hsub : S ⊆ T := fun p hp =>
    (show gauge (par 0 p) < R from hp).trans (lt_add_of_pos_right _ (ha.trans hab))
  have hle : μ.restrict S ≤ μ.restrict T := Measure.restrict_mono hsub le_rfl
  obtain ⟨hc, hm, hu⟩ := h a b ha hab f (hf.restrict T)
  have he : integralOn par (μ.restrict T) K f (Ioo a b) =ᵐ[μ.restrict S]
      integralOn par μ K f (Ioo a b) := by
    filter_upwards [ae_restrict_mem hs] with p hp
    unfold integralOn T
    rw [annulus_restrict_eq μ hp a b]
  refine ⟨?_, (hm.aestronglyMeasurable.mono_measure hle).congr he, ?_⟩
  · unfold Converges at hc
    filter_upwards [ae_restrict_mem hs, ae_restrict_of_ae_restrict_of_subset hsub hc] with p hp hi
    rw [IntegrableOn, annulus_restrict_eq μ hp a b] at hi
    exact hi
  · rw [← eLpNorm_congr_ae he]
    exact (eLpNorm_mono_measure _ hle).trans (hu.trans
      (mul_le_mul_of_nonneg_left (eLpNorm_restrict_le _ _ _ _) zero_le))

/-- Uniform annular estimates on all concentric restrictions pass to the
whole measure, with the same operator constant and the same endpoints. -/
theorem annular_exhaust
    (h : ∀ R : ℝ, 0 < R → Annular par (μ.restrict (ball par 0 R)) K M) :
    Annular par μ K M := by
  intro a b ha hab f hf
  let S := fun n : ℕ => ball par (0 : Point d) (n : ℝ)
  have hmono : Monotone S := by
    intro i j hij p hp
    exact (show gauge (par 0 p) < (i : ℝ) from hp).trans_le (Nat.cast_le.mpr hij)
  have hcover : (⋃ n, S n) = univ := by
    apply eq_univ_of_forall
    intro p
    obtain ⟨n, hn⟩ := exists_nat_gt (gauge (par 0 p))
    exact mem_iUnion.mpr ⟨n, hn⟩
  have hb := ha.trans hab
  have hlocal (n : ℕ) := annular_on_inner_ball (R := (n : ℝ)) ha hab hf
    (h (n + b) (by positivity))
  have hc : Converges par μ K f (Ioo a b) := by
    have hc' := (ae_restrict_iUnion_iff (μ := μ) S
      (fun p => IntegrableOn (fun q => f q • K (par p q))
        {q | gauge (par p q) ∈ Ioo a b} μ)).mpr (fun n => (hlocal n).1)
    rw [hcover, Measure.restrict_univ] at hc'
    exact hc'
  obtain ⟨_, hu⟩ := eLpNorm_two_le_of_exhaust hmono hcover
    (fun n => (hlocal n).2.1) (fun n => (hlocal n).2.2)
  refine ⟨hc, (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr ?_, hu⟩
  exact hu.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)

end Parabolic
