-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Maximal

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d m : ℕ} {δ : Diff d} {μ : Measure (Point d)} {f : Point d → ℝ} {M : ℝ}

section Cuts
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Point d → F}

/-- A single conull set works for every positive real cut, by restriction
from smaller positive rational cuts. -/
theorem ae_integrableOn_all_Ioi (hc : ∀ a : ℝ, 0 < a → Converges δ μ K f (Ioi a)) :
    ∀ᵐ p ∂μ, ∀ a : ℝ, 0 < a →
      IntegrableOn (fun q => f q • K (δ p q)) {q | gauge (δ p q) ∈ Ioi a} μ := by
  have hrat : ∀ᵐ p ∂μ, ∀ b : {b : ℚ // 0 < (b : ℝ)},
      IntegrableOn (fun q => f q • K (δ p q)) {q | gauge (δ p q) ∈ Ioi (b : ℝ)} μ :=
    ae_all_iff.mpr fun b => hc _ b.property
  filter_upwards [hrat] with p hp
  intro a ha
  obtain ⟨b, hb, hba⟩ := exists_rat_btwn ha
  exact (hp ⟨b, hb⟩).mono_set fun _ hq => hba.trans hq

/-- Approaching from above exhausts the strict tail, including for measures
that charge the boundary of a truncation. -/
theorem tendsto_integralOn_Ioi {a : ℝ} {p : Point d} {u : ℕ → ℝ}
    (hδ : Measurable (Function.uncurry δ)) (hu : Antitone u) (ha : ∀ n, a < u n)
    (ht : Tendsto u atTop (𝓝 a))
    (hi : IntegrableOn (fun q => f q • K (δ p q)) {q | gauge (δ p q) ∈ Ioi a} μ) :
    Tendsto (fun n => integralOn δ μ K f (Ioi (u n)) p) atTop
      (𝓝 (integralOn δ μ K f (Ioi a) p)) := by
  let S := fun n => {q | gauge (δ p q) ∈ Ioi (u n)}
  have hm : Monotone S := fun _ _ hij _ hq => lt_of_le_of_lt (hu hij) hq
  have he : (⋃ n, S n) = {q | gauge (δ p q) ∈ Ioi a} := by
    ext q
    rw [mem_iUnion]
    constructor
    · rintro ⟨n, hn⟩
      exact (ha n).trans hn
    · intro hq
      exact (ht.eventually (eventually_lt_nhds hq)).exists
  rw [← he] at hi
  unfold integralOn
  rw [← he]
  exact tendsto_setIntegral_of_monotone
    (fun _ => measurableSet_gauge_mem hδ measurableSet_Ioi p) hm hi

/-- The uncountable supremum of the lower truncations agrees almost everywhere
with the supremum over positive rational cuts. -/
theorem maximal_ae_eq_iSup_rat (hδ : Measurable (Function.uncurry δ))
    (hc : ∀ a : ℝ, 0 < a → Converges δ μ K f (Ioi a)) :
    maximal δ μ K f =ᵐ[μ] fun p => ⨆ b : {b : ℚ // 0 < (b : ℝ)},
      ENNReal.ofReal ‖integralOn δ μ K f (Ioi (b : ℝ)) p‖ := by
  filter_upwards [ae_integrableOn_all_Ioi hc] with p hp
  refine le_antisymm (iSup₂_le fun a ha => ?_)
    (iSup_le fun b => le_iSup₂_of_le (b : ℝ) b.property le_rfl)
  obtain ⟨u, hu, hlt, ht⟩ := Real.exists_seq_rat_strictAnti_tendsto a
  have hlim := tendsto_integralOn_Ioi hδ
    (Rat.cast_strictMono.monotone.comp_antitone hu.antitone) hlt ht (hp a ha)
  apply le_of_tendsto' (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim.norm)
  intro n
  exact le_iSup_of_le ⟨u n, ha.trans (hlt n)⟩ le_rfl

theorem aestronglyMeasurable_maximal [SigmaFinite μ]
    (hδ : Measurable (Function.uncurry δ)) (hK : StronglyMeasurable K)
    (hf : AEStronglyMeasurable f μ) (hc : ∀ a : ℝ, 0 < a → Converges δ μ K f (Ioi a)) :
    AEStronglyMeasurable (maximal δ μ K f) μ := by
  refine AEStronglyMeasurable.congr ?_ (maximal_ae_eq_iSup_rat hδ hc).symm
  apply AEMeasurable.aestronglyMeasurable
  apply AEMeasurable.iSup
  intro b
  exact (aestronglyMeasurable_integralOn_of_stronglyMeasurable hδ hK hf
    measurableSet_Ioi).norm.aemeasurable.ennreal_ofReal

end Cuts

variable {K : Point d → Space m} {I : Set ℝ}

theorem Converges.coord (hc : Converges δ μ K f I) (i : Fin m) :
    Converges δ μ (fun z => K z i) f I := by
  filter_upwards [hc] with p hp
  exact integrable_piLp_iff.mp hp i

theorem converges_of_coord (hc : ∀ i, Converges δ μ (fun z => K z i) f I) :
    Converges δ μ K f I := by
  unfold Converges at hc
  filter_upwards [ae_all_iff.mpr hc] with p hp
  exact integrable_piLp_iff.mpr hp

/-- Evaluation commutes with each Bochner integral on its set of convergence. -/
theorem integralOn_coord {p : Point d}
    (hi : IntegrableOn (fun q => f q • K (δ p q)) {q | gauge (δ p q) ∈ I} μ)
    (i : Fin m) :
    integralOn δ μ K f I p i = integralOn δ μ (fun z => K z i) f I p := by
  unfold IntegrableOn at hi
  exact eval_integral_piLp (integrable_piLp_iff.mp hi) i

private theorem eNorm_le_sum_coord (x : Space m) :
    ‖x‖ₑ ≤ ∑ i : Fin m, ‖x i‖ₑ := by
  let b := EuclideanSpace.basisFun (Fin m) ℝ
  have h := eNorm_sum_le Finset.univ (fun i => b.repr x i • b i)
  rw [b.sum_repr] at h
  have hb (i : Fin m) : b.repr x i = x i := rfl
  simpa only [← ofReal_norm, norm_smul, b.orthonormal.1, mul_one, hb] using h

private theorem memLp_two_of_bound {E : Type} [TopologicalSpace E] [ENorm E]
    {g : Point d → E} (hf : MemLp f 2 μ)
    (hg : eLpNorm g 2 μ ≤ ENNReal.ofReal M * eLpNorm f 2 μ) : MemLp g 2 μ := by
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num)] at hf ⊢
  exact hg.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf)

/-- A common summation estimate for the annular integrals and the maximal functions. -/
private theorem eLpNorm_two_le_sum_coord {E G : Type}
    [TopologicalSpace E] [ENorm E] [TopologicalSpace G] [ContinuousENorm G]
    {g : Point d → E} (v : Fin m → Point d → G) (hg : AEStronglyMeasurable g μ)
    (hle : ∀ᵐ p ∂μ, ‖g p‖ₑ ≤ ∑ i, ‖v i p‖ₑ)
    (hv : ∀ i, MemLp (v i) 2 μ ∧ eLpNorm (v i) 2 μ ≤ ENNReal.ofReal M * eLpNorm f 2 μ) :
    eLpNorm g 2 μ ≤ ENNReal.ofReal ((m : ℝ) * M) * eLpNorm f 2 μ := by
  let w := fun i p => ‖v i p‖ₑ
  calc
    _ ≤ eLpNorm (∑ i, w i) 2 μ := by
      apply eLpNorm_mono_eNorm_ae hg
      simpa only [Finset.sum_apply, w] using! hle
    _ ≤ ∑ i, eLpNorm (w i) 2 μ := eLpNorm_sum_le (by norm_num)
    _ ≤ ∑ _i : Fin m, ENNReal.ofReal M * eLpNorm f 2 μ := by
      refine Finset.sum_le_sum fun i _ => ?_
      unfold w
      rw [eLpNorm_eNorm _ (hv i).1.aestronglyMeasurable]
      exact (hv i).2
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ENNReal.ofReal_mul (Nat.cast_nonneg m), ENNReal.ofReal_natCast, mul_assoc]

theorem Converges.integralOn_coord_ae (hc : Converges δ μ K f I) (i : Fin m) :
    (fun p => integralOn δ μ K f I p i) =ᵐ[μ] integralOn δ μ (fun z => K z i) f I := by
  filter_upwards [hc] with p hp
  exact integralOn_coord hp i

/-- Coordinate projection preserves the annular bound with the same constant. -/
theorem Annular.coord (h : Annular δ μ K M) (i : Fin m) :
    Annular δ μ (fun z => K z i) M := by
  intro a b ha hab f hf
  obtain ⟨hc, hm, hn⟩ := h a b ha hab f hf
  have he := hc.integralOn_coord_ae i
  refine ⟨hc.coord i, (memLp_congr_ae he).mp (hm.eval_piLp i), ?_⟩
  rw [← eLpNorm_congr_ae he]
  refine le_trans (eLpNorm_mono_ae (hm.eval_piLp i).aestronglyMeasurable ?_) hn
  exact Eventually.of_forall fun p => PiLp.norm_apply_le _ i

/-- Uniform real annular bounds assemble with a factor equal to the target dimension. -/
theorem Annular.of_coord (h : ∀ i, Annular δ μ (fun z => K z i) M) :
    Annular δ μ K ((m : ℝ) * M) := by
  intro a b ha hab f hf
  have hs := fun i => h i a b ha hab f hf
  have hc : Converges δ μ K f (Ioo a b) := converges_of_coord fun i => (hs i).1
  have hm : MemLp (integralOn δ μ K f (Ioo a b)) 2 μ :=
    memLp_piLp_iff.mpr fun i => (memLp_congr_ae (hc.integralOn_coord_ae i)).mpr (hs i).2.1
  refine ⟨hc, hm, eLpNorm_two_le_sum_coord
    (fun i => integralOn δ μ (fun z => K z i) f (Ioo a b)) hm.aestronglyMeasurable ?_
    (fun i => (hs i).2)⟩
  filter_upwards [hc] with p hp
  simpa only [integralOn_coord hp] using eNorm_le_sum_coord (integralOn δ μ K f (Ioo a b) p)

/-- The same exceptional set suffices for projection at all thresholds. -/
theorem maximal_coord_le_ae (hc : ∀ a : ℝ, 0 < a → Converges δ μ K f (Ioi a)) (i : Fin m) :
    ∀ᵐ p ∂μ, maximal δ μ (fun z => K z i) f p ≤ maximal δ μ K f p := by
  filter_upwards [ae_integrableOn_all_Ioi hc] with p hp
  refine iSup₂_le fun a ha => le_iSup₂_of_le a ha ?_
  rw [← integralOn_coord (hp a ha) i]
  exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le _ i)

theorem maximal_le_sum_coord_ae (hc : ∀ a : ℝ, 0 < a → Converges δ μ K f (Ioi a)) :
    ∀ᵐ p ∂μ, maximal δ μ K f p ≤ ∑ i, maximal δ μ (fun z => K z i) f p := by
  filter_upwards [ae_integrableOn_all_Ioi hc] with p hp
  refine iSup₂_le fun a ha => ?_
  rw [ofReal_norm]
  refine (eNorm_le_sum_coord _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [integralOn_coord (hp a ha) i, ← ofReal_norm]
  exact le_iSup₂_of_le a ha le_rfl

variable [SigmaFinite μ]

/-- Projection preserves the maximal bound with no loss. -/
theorem MaxBound.coord (h : MaxBound δ μ K M)
    (hδ : Measurable (Function.uncurry δ)) (hK : Measurable K) (i : Fin m) :
    MaxBound δ μ (fun z => K z i) M := by
  intro f hf
  obtain ⟨hc, _, hn⟩ := h f hf
  have hci := fun a ha => (hc a ha).coord i
  have hKi : Measurable (fun z => K z i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin m => ℝ) i).measurable.comp hK
  have hm := aestronglyMeasurable_maximal hδ hKi.stronglyMeasurable hf.aestronglyMeasurable hci
  have hle : eLpNorm (maximal δ μ (fun z => K z i) f) 2 μ ≤
      ENNReal.ofReal M * eLpNorm f 2 μ := by
    refine le_trans (eLpNorm_mono_eNorm_ae hm ?_) hn
    exact maximal_coord_le_ae hc i
  exact ⟨hci, memLp_two_of_bound hf hle, hle⟩

/-- Assemble uniform scalar maximal bounds using the sum of the component maxima. -/
theorem MaxBound.of_coord (hδ : Measurable (Function.uncurry δ)) (hK : Measurable K)
    (h : ∀ i, MaxBound δ μ (fun z => K z i) M) :
    MaxBound δ μ K ((m : ℝ) * M) := by
  intro f hf
  have hs := fun i => h i f hf
  have hc : ∀ a : ℝ, 0 < a → Converges δ μ K f (Ioi a) :=
    fun a ha => converges_of_coord fun i => (hs i).1 a ha
  have hm := aestronglyMeasurable_maximal hδ hK.stronglyMeasurable hf.aestronglyMeasurable hc
  have hle := eLpNorm_two_le_sum_coord (fun i => maximal δ μ (fun z => K z i) f)
    hm (maximal_le_sum_coord_ae hc) (fun i => (hs i).2)
  exact ⟨hc, memLp_two_of_bound hf hle, hle⟩

end Parabolic
