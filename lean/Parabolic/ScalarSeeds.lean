-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.ProductTangent
public import Parabolic.ProjectionSeeds
public import Parabolic.SlabCompact
public import Parabolic.SpatialSpread

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d k : ℕ} {s C M b ε η : ℝ} {μ ν σ : Measure (Point d)}

theorem flat_from_product_support {p : ℕ → Point d} {t : ℕ → ℝ}
    {V : Submodule ℝ (Space d)} {T : Set ℝ}
    (hμ : ADR par s C μ) (hs : 0 < s) (hν : ADR par s C ν)
    (hp : ∀ i, p i ∈ μ.support ∩ ball par 0 (1/4))
    (ht : ∀ i, 0 < t i) (ht0 : Tendsto t atTop (𝓝 0))
    (hw : Inputs.WeakOn (fun i => normalizeMeasure par s μ (p i) (t i)) ν univ)
    (hchain : TangentChain ν s σ) (hz : 0 ∈ σ.support)
    (he : σ.support = {q | q.1 ∈ V ∧ q.2 ∈ T}) (hk : Module.finrank ℝ V = k) :
    ∀ ε : ℝ, 0 < ε → InsideFlat μ k ε := by
  intro ε hε
  have hf : HasFlat σ k ε := by
    apply HasFlat.of_plane (V := V) (a := 0) hz hk _ hε
    intro q hq
    rw [he] at hq
    rw [sub_zero]
    exact hq.1
  exact flat_from_moving_scales hμ hν.regular hp ht ht0 hw (hchain.flat hs hν hf)

/-- The scalar branch of the heat descent. A product support determines
the correct spatial dimension even for a nonintegral input exponent. -/
theorem scalar_descent (hh : Inputs.HLYY11i (groupDiff d))
    (hj : Inputs.ProductLimit (par : Diff d)) (hd : 0 < d)
    (hs : 0 < s) (hs' : s < (d:ℝ)+2) (hM : 0 < M)
    (hμ : ADR par s C μ) (hz : 0 ∈ μ.support) (h : Annular par μ (evenHeat s) M)
    (hq : Annular par μ (scalar s) M) :
    ∃ k : ℕ, k < d ∧ s = (k:ℝ)+2 ∧ ∀ ε : ℝ, 0 < ε → InsideFlat μ k ε := by
  obtain ⟨b,hb,hsp⟩ := spread_of_scalar (d := d) hs hμ.positive hM
  obtain ⟨p,t,ν,σ,V,T,hp,ht,ht0,hw,hν,_,hchain,_,hσ,hzero,hbelow,_,he⟩ :=
    heat_product_support hh hd hs hM hμ hz h hb (hsp μ hμ hq)
  have ha := fun i => hμ.normalize par_homogeneous (p i) (ht i)
  have hqν := global_annular_of_weak (scalar_exterior_extension hs) hM.le
    (fun i => (ha i).regular)
    (fun i => par_homogeneous.zero_mem_support_normalizeMeasure (ht i) s (hp i).1)
    hν.regular (mass_compact_uniform hs ha) hw
    (fun i => hq.rescale_scalar_par (ht i) (p i)
      (par_homogeneous.normalizeHomeomorph par_invertibleTranslations (p i) (ht i)).measurableEmbedding)
  have heq := scalar_product_dimension hj hs hσ hzero hbelow he hM
    (hchain.scalar hs hν hM.le hqν)
  exact ⟨Module.finrank ℝ V,by exact_mod_cast (by linarith : (Module.finrank ℝ V : ℝ) < d),
    heq,flat_from_product_support hμ hs hν hp ht ht0 hw hchain hzero he rfl⟩

theorem scalar_dimension (hh : Inputs.HLYY11i (groupDiff d))
    (hj : Inputs.ProductLimit (par : Diff d)) (hd : 0 < d)
    (hs : 0 < s) (hs' : s < (d:ℝ)+2) (hM : 0 < M)
    (hμ : ADR par s C μ) (h : Annular par μ (evenHeat s) M)
    (hq : Annular par μ (scalar s) M) : ∃ k : ℕ, k < d ∧ s = (k:ℝ)+2 := by
  obtain ⟨p,hp,_⟩ := hμ.diameter
  have hem := (par_homogeneous.normalizeHomeomorph par_invertibleTranslations p zero_lt_one).measurableEmbedding
  obtain ⟨k,hk,he,_⟩ := scalar_descent hh hj hd hs hs' hM
    (hμ.normalize par_homogeneous p zero_lt_one)
    (par_homogeneous.zero_mem_support_normalizeMeasure zero_lt_one s hp)
    (h.rescale_evenHeat_par zero_lt_one p hem) (hq.rescale_scalar_par zero_lt_one p hem)
  exact ⟨k,hk,he⟩

theorem separated_descent (hh : Inputs.HLYY11i (groupDiff d))
    (hj : Inputs.ProductLimit (par : Diff d)) (hk : k < d)
    (heq : s = (k:ℝ)+2) (hM : 0 < M) (hη : 0 < η)
    (hμ : ADR par s C μ) (hz : 0 ∈ μ.support) (h : Annular par μ (evenHeat s) M)
    (hsep : SeparatedProducts μ s C k η) (hb : 0 < b) (hsp : Spread μ b) :
    ∀ ε : ℝ, 0 < ε → InsideFlat μ k ε := by
  have hs : 0 < s := by rw [heq]; positivity
  obtain ⟨p,t,ν,σ,V,T,hp,ht,ht0,hw,hν,_,hchain,hcl,hσ,hzero,hbelow,_,he⟩ :=
    heat_product_support hh (by omega) hs hM hμ hz h hb hsp
  have hk' := separated_product_dimension hj hs hσ hzero hbelow he hη heq (hcl.separation hs hsep).2
  exact flat_from_product_support hμ hs hν hp ht ht0 hw hchain hzero he hk'

end Parabolic
