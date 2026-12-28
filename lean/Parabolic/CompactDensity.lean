-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Definitions

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ ν : Measure (Point d)} {U : Set (Point d)} {A : ℝ}

/-- A dominated measure has a real density bounded at every point. -/
theorem bounded_real_density [SigmaFinite μ] [SigmaFinite ν]
    (hA : 0 < A) (hdom : ν ≤ ENNReal.ofReal A • μ) :
    ∃ g : Point d → ℝ, Measurable g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ A) ∧
      ν = μ.withDensity (fun x => ENNReal.ofReal (g x)) := by
  have hac : ν ≪ μ := by
    intro S hS
    refine le_antisymm ((hdom S).trans ?_) zero_le
    rw [smul_apply, hS, smul_zero]
  have hm := Measure.measurable_rnDeriv ν μ
  have hle : ν.rnDeriv μ ≤ᵐ[μ] fun _ => ENNReal.ofReal A := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite hm
    intro S _ _
    rw [setLIntegral_const]
    exact (Measure.setLIntegral_rnDeriv_le S).trans (hdom S)
  let g := fun x => min (ν.rnDeriv μ x).toReal A
  refine ⟨g,hm.ennreal_toReal.min measurable_const,
    fun x => ⟨le_min ENNReal.toReal_nonneg hA.le,min_le_right _ _⟩,?_⟩
  refine (Measure.withDensity_rnDeriv_eq ν μ hac).symm.trans (withDensity_congr_ae ?_)
  filter_upwards [hle] with x hx
  have hreal := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hx).trans_eq
    (ENNReal.toReal_ofReal hA.le)
  unfold g
  rw [min_eq_left hreal, ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hx)]

/-- A positive-measure form of Lusin's theorem. Take a compact part of the
graph under the image measure and project it back to the domain. -/
theorem compact_continuity_of_pos {g : Point d → ℝ} (hg : Measurable g)
    (hU : MeasurableSet U) (hpos : 0 < μ U) (hfin : μ U < ⊤) :
    ∃ K ⊆ U, IsCompact K ∧ 0 < μ K ∧ ContinuousOn g K := by
  let F := fun x => (x,g x)
  let G : Set (Point d × ℝ) := {w | w.1 ∈ U ∧ w.2 = g w.1}
  have hm : Measurable F := measurable_id.prodMk hg
  have hG : MeasurableSet G := (measurable_fst hU).inter
    (measurableSet_eq_fun measurable_snd (hg.comp measurable_fst))
  have : IsFiniteMeasure (μ.restrict U) := isFiniteMeasure_restrict.mpr hfin.ne
  let ρ := (μ.restrict U).map F
  have hρ : 0 < ρ G := by
    have he : F ⁻¹' G = U := by ext x; simp [F,G]
    unfold ρ
    rwa [Measure.map_apply hm hG, he, Measure.restrict_apply_self]
  obtain ⟨H,hHG,hH,hHpos⟩ := hG.exists_lt_isCompact hρ
  refine ⟨Prod.fst '' H,?_,hH.image continuous_fst,?_,?_⟩
  · rintro _ ⟨w,hw,rfl⟩
    exact (hHG hw).1
  · unfold ρ at hHpos
    rw [Measure.map_apply hm hH.measurableSet] at hHpos
    exact hHpos.trans_le ((Measure.restrict_le_self _).trans
      (measure_mono (fun x hx => ⟨F x,hx,rfl⟩)))
  · rw [continuousOn_iff_isClosed]
    intro T hT
    refine ⟨Prod.fst '' (H ∩ Prod.snd ⁻¹' T),
      ((hH.inter_right (hT.preimage continuous_snd)).image continuous_fst).isClosed,?_⟩
    ext x
    constructor
    · rintro ⟨hx,w,hw,rfl⟩
      refine ⟨⟨w,⟨hw,?_⟩,rfl⟩,w,hw,rfl⟩
      change w.2 ∈ T
      rwa [(hHG hw).2]
    · rintro ⟨⟨w,⟨hw,ht⟩,rfl⟩,hx⟩
      refine ⟨?_,hx⟩
      change g w.1 ∈ T
      rwa [← (hHG hw).2]

/-- A nonzero finite restriction dominated by A times a regular measure has
an everywhere bounded density. On a positive-measure compact part of the
support inside U this density is continuous and uniformly positive. -/
theorem compact_density (hμ : μ.Regular) (hU : MeasurableSet U)
    (hνpos : 0 < ν U) (hνfin : ν U < ⊤) (hμfin : μ U < ⊤)
    (hA : 0 < A) (hdom : ν.restrict U ≤ ENNReal.ofReal A • μ) :
    ∃ g : Point d → ℝ, Measurable g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ A) ∧
      ν.restrict U = μ.withDensity (fun x => ENNReal.ofReal (g x)) ∧
      ∃ c : ℝ, 0 < c ∧ ∃ K ⊆ μ.support ∩ U,
        IsCompact K ∧ 0 < μ K ∧ ContinuousOn g K ∧ ∀ x ∈ K, c ≤ g x := by
  have : IsFiniteMeasure (ν.restrict U) := isFiniteMeasure_restrict.mpr hνfin.ne
  obtain ⟨g,hg,hbound,he⟩ := bounded_real_density hA hdom
  refine ⟨g,hg,hbound,he,?_⟩
  let S := (μ.support ∩ U) ∩ {x | 0 < g x}
  have hS : MeasurableSet S := (Measure.isClosed_support.measurableSet.inter hU).inter
    (measurableSet_lt measurable_const hg)
  have hnonzero : 0 < μ ({x | ENNReal.ofReal (g x) ≠ 0} ∩ U) := by
    rw [pos_iff_ne_zero, Ne, ← withDensity_apply_eq_zero hg.ennreal_ofReal, ← he,
      Measure.restrict_apply_self]
    exact hνpos.ne'
  have hpos : 0 < μ S := by
    refine hnonzero.trans_le (measure_mono_ae ?_)
    filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
    rintro ⟨hneq,hxU⟩
    exact ⟨⟨hx,hxU⟩,ENNReal.ofReal_pos.mp (pos_iff_ne_zero.mpr hneq)⟩
  have hfin : μ S < ⊤ := (measure_mono (show S ⊆ U from fun _ hx => hx.1.2)).trans_lt hμfin
  obtain ⟨K,hKS,hK,hKpos,hcont⟩ := compact_continuity_of_pos hg hS hpos hfin
  obtain ⟨x,hx,hmin⟩ := hK.exists_isMinOn (nonempty_of_measure_ne_zero hKpos.ne') hcont
  exact ⟨g x,(hKS hx).2,K,fun _ hy => (hKS hy).1,hK,hKpos,hcont,fun _ hy => hmin hy⟩

end Parabolic
