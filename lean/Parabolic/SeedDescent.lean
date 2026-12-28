-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.PullFlat
public import Parabolic.HeatSelection

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic
variable {d k : ℕ} {s C M b ε : ℝ} {μ ν σ : Measure (Point d)}

theorem TangentChain.regular (h : TangentChain μ s ν) (hs : 0 < s) (hμ : ADR par s C μ) :
    ADR par s C ν := by
  induction h with
  | refl => exact hμ
  | step _ ht ih => exact (ht.growth ih hs).1

theorem TangentChain.flat (h : TangentChain μ s ν) (hs : 0 < s) (hμ : ADR par s C μ)
    (hf : HasFlat ν k ε) : HasFlat μ k ε := by
  induction h with
  | refl => exact hf
  | step h ht ih => exact ih (ht.hasFlat (h.regular hs hμ) hf)

theorem TangentChain.projection (h : TangentChain μ s ν) (hs : 0 < s)
    (hμ : ADR par s C μ) (hp : Projection μ b) : Projection ν b := by
  induction h with
  | refl => exact hp
  | @step ν σ y h ht ih =>
    obtain ⟨_,hσ,r,hr,hr0,hw⟩ := ht
    have hν := h.regular hs hμ
    exact weakOn_projection_global (fun j => hν.normalize par_homogeneous y (hr j))
      (hν.diameters_grow (fun _ => y) hr hr0) hσ hw
      (fun i => ih.normalize s y (hr i))

theorem TangentChain.scalar (h : TangentChain μ s ν) (hs : 0 < s)
    (hμ : ADR par s C μ) (hM : 0 ≤ M) (hq : Annular par μ (scalar s) M) :
    Annular par ν (scalar s) M := by
  induction h with
  | refl => exact hq
  | @step ν σ y h ht ih =>
    obtain ⟨hy,hσ,r,hr,_,hw⟩ := ht
    have hν := h.regular hs hμ
    have ha := fun j => hν.normalize par_homogeneous y (hr j)
    exact global_annular_of_weak (scalar_exterior_extension hs) hM (fun j => (ha j).regular)
      (fun j => par_homogeneous.zero_mem_support_normalizeMeasure (hr j) s hy) hσ
      (mass_compact_uniform hs ha) hw
      (fun j => ih.rescale_scalar_par (hr j) y
        (par_homogeneous.normalizeHomeomorph par_invertibleTranslations y (hr j)).measurableEmbedding)

theorem TangentChain.unbounded (h : TangentChain μ s ν) (hs : 0 < s)
    (hμ : ADR par s C μ) (hd : ∀ R, Below par μ R) : ∀ R, Below par ν R := by
  induction h with
  | refl => exact hd
  | step h ht _ => exact (ht.growth (h.regular hs hμ) hs).2.2

/-- From the heat bound and time spread to a global product support.
The first rescaling uses moving centers in the inner quarter ball.
Every subsequent center is fixed while the scale tends to zero. -/
theorem heat_product_support (hh : Inputs.HLYY11i (groupDiff d)) (hd : 0 < d)
    (hs : 0 < s) (hM : 0 < M) (hμ : ADR par s C μ) (hz : 0 ∈ μ.support)
    (h : Annular par μ (evenHeat s) M) (hb : 0 < b) (hsp : Spread μ b) :
    ∃ (p : ℕ → Point d) (r : ℕ → ℝ) (ν σ : Measure (Point d))
      (V : Submodule ℝ (Space d)) (T : Set ℝ),
      (∀ i, p i ∈ μ.support ∩ ball par 0 (1/4)) ∧ (∀ i, 0 < r i) ∧ Tendsto r atTop (𝓝 0) ∧
      Inputs.WeakOn (fun j => normalizeMeasure par s μ (p j) (r j)) ν univ ∧
      ADR par s C ν ∧ (∀ R, Below par ν R) ∧ TangentChain ν s σ ∧ RescalingClosure μ s C σ ∧
      ADR par s C σ ∧ 0 ∈ σ.support ∧ (∀ R, Below par σ R) ∧
      IsClosed T ∧ σ.support = {q | q.1 ∈ V ∧ q.2 ∈ T} := by
  obtain ⟨p,r,ν,D,hp,hr,ht,hw,hν,hz',hdiam,_,hc⟩ :=
    select_heat_limit hh hd hs hM hμ hz h
  have hsp' := weakOn_spread_global (fun i => hμ.normalize par_homogeneous (p i) (hr i))
    (hμ.diameters_grow p hr ht) hν.regular hw
    (fun i => hsp.normalize s (p i) (hr i)) (half_lt_self hb)
  obtain ⟨σ,V,T,hfixed,hchain,hσ,hzero,hT,he⟩ :=
    descend_to_product_support hs hν hz' hc (half_pos hb) hsp'
  have hbase : RescalingClosure μ s C ν := .limit p r hr (.base hμ) hw hν
  have hfull : RescalingClosure μ s C σ := by
    clear hfixed hσ hzero he
    induction hchain with
    | base => exact hbase
    | limit p r hr _ hlim hreg ih => exact .limit p r hr ih hlim hreg
  exact ⟨p,r,ν,σ,V,T,hp,hr,ht,hw,hν,hdiam,hfixed,hfull,hσ,hzero,hfixed.unbounded hs hν hdiam,hT,he⟩

end Parabolic
