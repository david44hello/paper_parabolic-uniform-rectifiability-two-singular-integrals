-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Compactness

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology CompactlySupported
noncomputable section
namespace Parabolic

/-- A single subsequence works simultaneously on all the compact sets.
Keeping both the mass and the normalized probability measure allows the
limiting mass of an individual restriction to vanish. -/
theorem simultaneous_finite_limits {X : Type} [MetricSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    (ρ : ℕ → ℕ → FiniteMeasure X) (K : ℕ → Set X) (hK : ∀ n, IsCompact (K n))
    (M : ℕ → ℝ≥0) (hb : ∀ n j, (ρ n j).mass ≤ M n) (hn : ∀ n j, ρ n j ≠ 0)
    (hs : ∀ n j, ρ n j (K n)ᶜ = 0) :
    ∃ (ν : ℕ → FiniteMeasure X) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ n, Tendsto (fun j => ρ n (φ j)) atTop (𝓝 (ν n)) := by
  let F := fun j n => ((ρ n j).mass,(ρ n j).normalize)
  let S : ℕ → Set (ℝ≥0 × ProbabilityMeasure X) := fun n =>
    Icc 0 (M n) ×ˢ {q | ∀ _ : ℕ, q (K n)ᶜ ≤ 0}
  have hS (n) : IsCompact (S n) := by
    apply isCompact_Icc.prod
    exact isCompact_setOfPred_probabilityMeasure_mass_eq_compl_isCompact_le
      (K := fun _ => K n) (u := fun _ => 0) tendsto_const_nhds
      (fun _ => hK n) (Or.inr monotone_const)
  have hmem (j) : F j ∈ univ.pi S := by
    intro n _
    refine ⟨⟨bot_le,hb n j⟩,?_⟩
    intro _
    change (ρ n j).normalize (K n)ᶜ ≤ 0
    rw [FiniteMeasure.normalize_eq_of_ne_zero _ (hn n j), hs n j, mul_zero]
  obtain ⟨q,_,φ,hφ,ht⟩ := (isCompact_univ_pi hS).isSeqCompact hmem
  refine ⟨fun n => (q n).1 • (q n).2.toFiniteMeasure,φ,hφ,?_⟩
  intro n
  have hc : Continuous (fun t : ℝ≥0 × ProbabilityMeasure X => t.1 • t.2.toFiniteMeasure) :=
    continuous_fst.smul (ProbabilityMeasure.toFiniteMeasure_continuous.comp continuous_snd)
  refine ((hc.tendsto (q n)).comp (tendsto_pi_nhds.mp ht n)).congr' (Eventually.of_forall ?_)
  exact fun j => (ρ n (φ j)).self_eq_mass_smul_normalize.symm

variable {d : ℕ} {μ : ℕ → Measure (Point d)}

/-- Represent the limit of integrals on compact tests by a regular measure.
No consistency of the restrictions on their boundaries is assumed. -/
theorem weakOn_global_of_integrals (hμ : ∀ j, (μ j).Regular)
    (h : ∀ f : C_c(Point d, ℝ), ∃ t : ℝ,
      Tendsto (fun j => ∫ x, f x ∂μ j) atTop (𝓝 t)) :
    ∃ ν : Measure (Point d), ν.Regular ∧ Inputs.WeakOn μ ν univ := by
  choose F hF using h
  have (j : ℕ) : (μ j).Regular := hμ j
  let T := fun j => CompactlySupportedContinuousMap.integralPositiveLinearMap (μ j)
  have ht (f) : Tendsto (fun j => T j f) atTop (𝓝 (F f)) := hF f
  let Λ : C_c(Point d, ℝ) →ₚ[ℝ] ℝ :=
    { toFun := F
      map_add' := fun f g => tendsto_nhds_unique (ht (f+g)) (by
        simpa only [map_add] using (ht f).add (ht g))
      map_smul' := fun c f => tendsto_nhds_unique (ht (c • f)) (by
        simpa only [map_smul, RingHom.id_apply] using (ht f).const_smul c)
      monotone' := fun f g h => le_of_tendsto_of_tendsto (ht f) (ht g)
        (Eventually.of_forall fun i => (T i).monotone h) }
  refine ⟨RealRMK.rieszMeasure Λ,by infer_instance,?_⟩
  intro f hf hc _
  let g : C_c(Point d,ℝ) := ⟨⟨f,hf⟩,hc⟩
  change Tendsto (fun j => ∫ x, g x ∂μ j) atTop (𝓝 (∫ x, g x ∂RealRMK.rieszMeasure Λ))
  rw [RealRMK.integral_rieszMeasure]
  exact hF g

def exhaustionBall (d n : ℕ) := Metric.closedBall (0 : Point d) ((n:ℝ)+1)

/-- Global subsequence compactness with all finite restrictions kept.
Uniform bounds on each compact suffice, without any global mass bound. -/
theorem weak_global_subsequence (hμ : ∀ j, (μ j).Regular) (hz : ∀ j, 0 ∈ (μ j).support)
    (hb : ∀ K : Set (Point d), IsCompact K → ∃ A : ℝ, ∀ j, μ j K ≤ ENNReal.ofReal A) :
    ∃ (ν : Measure (Point d)) (φ : ℕ → ℕ) (ω : ℕ → FiniteMeasure (Point d)),
      StrictMono φ ∧ ν.Regular ∧ Inputs.WeakOn (μ ∘ φ) ν univ ∧
      ∀ n, Inputs.WeakOn (μ ∘ φ) (ω n) (exhaustionBall d n) ∧
        ∀ M : ℝ, 0 ≤ M → ∀ E : Type, ∀ [NormedAddCommGroup E] [InnerProductSpace ℝ E]
          [CompleteSpace E] [SecondCountableTopology E],
          ∀ K : Point d → E, HasExteriorExtension K →
            (∀ j, Annular par (μ j) K M) → Annular par (ω n) K M := by
  let B := exhaustionBall d
  have hc (n) : IsCompact (B n) := isCompact_closedBall _ _
  choose A hA using fun n => hb _ (hc n)
  let ρ : ℕ → ℕ → FiniteMeasure (Point d) := fun n j =>
    ⟨(μ j).restrict (B n),⟨by
      rw [Measure.restrict_apply_univ]
      exact (hA n j).trans_lt ENNReal.ofReal_lt_top⟩⟩
  have hmass (n j) : (ρ n j).mass ≤ (ENNReal.ofReal (A n)).toNNReal := by
    rw [← ENNReal.coe_le_coe,FiniteMeasure.ennreal_mass,ENNReal.coe_toNNReal ENNReal.ofReal_ne_top]
    change (μ j).restrict (B n) univ ≤ _
    rw [Measure.restrict_apply_univ]
    exact hA n j
  have hpos (n j) : ρ n j ≠ 0 := by
    apply (FiniteMeasure.mass_ne_zero_iff _).mp
    intro he
    have hzero : (μ j).restrict (B n) univ = 0 := by
      change (ρ n j : Measure (Point d)) univ = 0
      rw [← FiniteMeasure.ennreal_mass,he]
      simp
    rw [Measure.restrict_apply_univ] at hzero
    exact ((Measure.mem_support_iff_forall _).mp (hz j) _
      (Metric.closedBall_mem_nhds 0 (by positivity : 0 < (n:ℝ)+1))).ne' hzero
  have hs (n j) : ρ n j (B n)ᶜ = 0 := by
    rw [FiniteMeasure.coeFn_def]
    change ((μ j).restrict (B n) (B n)ᶜ).toNNReal = 0
    rw [Measure.restrict_apply' (hc n).measurableSet,compl_inter_self,measure_empty]
    simp
  obtain ⟨ω,φ,hφ,ht⟩ := simultaneous_finite_limits ρ B hc _ hmass hpos hs
  have hw (n) : Inputs.WeakOn (μ ∘ φ) (ω n) (B n) :=
    weakOn_of_restrict (fun _ => rfl) (ht n)
  have hl (f : C_c(Point d,ℝ)) : ∃ t : ℝ,
      Tendsto (fun j => ∫ x, f x ∂(μ ∘ φ) j) atTop (𝓝 t) := by
    obtain ⟨R,hR⟩ := f.hasCompactSupport.isCompact.isBounded.subset_closedBall (0 : Point d)
    obtain ⟨n,hn⟩ := exists_nat_gt R
    exact ⟨_,hw n f f.continuous f.hasCompactSupport
      (hR.trans (Metric.closedBall_subset_closedBall (by linarith : R ≤ (n:ℝ)+1)))⟩
  obtain ⟨ν,hν,hw'⟩ := weakOn_global_of_integrals (μ := μ ∘ φ) (fun j => hμ _) hl
  refine ⟨ν,φ,ω,hφ,hν,hw',fun n => ⟨hw n,?_⟩⟩
  intro M hM E _ _ _ _ K hK hh
  exact annular_of_tendsto_of_extension par_homogeneous hK hM (ht n)
    (fun j => (hh (φ j)).restrict (hc n).measurableSet)

end Parabolic
