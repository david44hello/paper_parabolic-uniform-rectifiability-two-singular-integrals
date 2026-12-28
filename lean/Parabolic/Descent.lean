-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Wall

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section
namespace Parabolic
variable {d : ℕ} {s C M b : ℝ} {μ ν σ : Measure (Point d)}
  {V : Submodule ℝ (Space d)} {y : Point d}

theorem TangentAt.control (h : TangentAt s μ y ν) (hμ : ADR par s C μ)
    (hs : 0 < s) (hc : HeatControl μ s M) : HeatControl ν s M := by
  obtain ⟨_,hν,r,hr,_,hw⟩ := h
  exact HeatControl.weak_limit hs (fun j => hμ.normalize par_homogeneous y (hr j))
    hν hw (fun j => hc.normalize hs (hr j) y)

theorem TangentAt.subspace (h : TangentAt s μ y ν) (hμ : ADR par s C μ)
    (hV : ∀ q ∈ μ.support, q.1 ∈ V) : ∀ q ∈ ν.support, q.1 ∈ V := by
  obtain ⟨hy,hν,r,hr,_,hw⟩ := h
  exact tangent_subspace hμ hν hy hr hw hV

theorem TangentAt.closure (h : TangentAt s ν y σ) (hν : ADR par s C ν) (hs : 0 < s)
    (hc : RescalingClosure μ s C ν) : RescalingClosure μ s C σ := by
  have hσ := (h.growth hν hs).1
  obtain ⟨_,_,r,hr,_,hw⟩ := h
  exact .limit (fun _ => y) r hr hc hw hσ

/-- Two tangents at a spatial contact reduce the dimension of an ambient
spatial subspace. The first sees a half-space and the second a wall. -/
theorem lower_dimension (hν : ADR par s C ν) (hs : 0 < s)
    (hc : HeatControl ν s M) (hsp : Spread ν b) (hb : 0 < b)
    (hV : ∀ q ∈ ν.support, q.1 ∈ V)
    {z : Point d} (hy : y ∈ ν.support) (hmem : y.1 - z.1 ∈ V) (hne : y.1 - z.1 ≠ 0)
    (hmin : ∀ q ∈ ν.support, euclideanSq z y ≤ euclideanSq z q) :
    ∃ (ρ σ : Measure (Point d)) (W : Submodule ℝ (Space d)),
      TangentAt s ν y ρ ∧ TangentAt s ρ 0 σ ∧ Module.finrank ℝ W < Module.finrank ℝ V ∧
      ∀ q ∈ σ.support, q.1 ∈ W := by
  obtain ⟨ρ,hρ⟩ := hν.exists_tangent hs hy
  obtain ⟨ha,h0,_⟩ := hρ.growth hν hs
  obtain ⟨σ,hσ⟩ := ha.exists_tangent hs h0
  have hhalf : ∀ q ∈ ρ.support, 0 ≤ inner ℝ (y.1-z.1) q.1 := by
    obtain ⟨_,hr,r,hpos,ht,hw⟩ := hρ
    exact tangent_halfspace hν hr hpos ht hw hmin
  have hwall := tangent_in_wall hs ha hσ (hρ.spread hν hsp (half_lt_self hb)) (half_pos hb)
    hhalf (hρ.control hν hs hc)
  let L := innerSL ℝ (y.1 - z.1)
  let W := V ⊓ LinearMap.ker L.toLinearMap
  have hlt : W < V := by
    refine lt_of_le_not_ge inf_le_left ?_
    intro hle
    have hzero : inner ℝ (y.1-z.1) (y.1-z.1) = 0 := (hle hmem).2
    exact hne (inner_self_eq_zero.mp hzero)
  refine ⟨ρ,σ,W,hρ,hσ,Submodule.finrank_lt_finrank_of_lt hlt,?_⟩
  intro q hq
  exact ⟨hσ.subspace ha (hρ.subspace hν hV) q hq,hwall hq⟩

/-- A finite succession of tangents with fixed base point at each step. -/
inductive TangentChain (μ : Measure (Point d)) (s : ℝ) : Measure (Point d) → Prop
  | refl : TangentChain μ s μ
  | step {ν σ : Measure (Point d)} {y : Point d} :
      TangentChain μ s ν → TangentAt s ν y σ → TangentChain μ s σ

/-- A minimum of the set of attainable spatial dimensions is reached
after finitely many rescalings. At that minimum there can be no spatial
contact, so the entire support splits as a product. -/
theorem descend_to_product_support (hs : 0 < s) (hμ : ADR par s C μ) (hz : 0 ∈ μ.support)
    (hc : HeatControl μ s M) (hb : 0 < b) (hsp : Spread μ b) :
    ∃ (ν : Measure (Point d)) (V : Submodule ℝ (Space d)) (T : Set ℝ),
      TangentChain μ s ν ∧ RescalingClosure μ s C ν ∧ ADR par s C ν ∧ 0 ∈ ν.support ∧
      IsClosed T ∧ ν.support = {p | p.1 ∈ V ∧ p.2 ∈ T} := by
  let P := fun j : ℕ => ∃ (ν : Measure (Point d)) (V : Submodule ℝ (Space d)) (β : ℝ),
    Module.finrank ℝ V = j ∧ TangentChain μ s ν ∧ RescalingClosure μ s C ν ∧ ADR par s C ν ∧
    0 ∈ ν.support ∧ HeatControl ν s M ∧ 0 < β ∧ Spread ν β ∧ ∀ q ∈ ν.support, q.1 ∈ V
  have hex : ∃ j, P j := ⟨_,μ,⊤,b,rfl,.refl,.base hμ,hμ,hz,hc,hb,hsp,fun _ _ => Submodule.mem_top⟩
  classical
  obtain ⟨ν,V,β,hV,hfixed,hchain,hν,hn,hc',hb',hsp',hsub⟩ := Nat.find_spec hex
  rcases product_or_spatial_contact Measure.isClosed_support ⟨0,hn⟩ hsub with
    ⟨T,hT,he⟩ | ⟨z,_,_,y,hy,hmem,hne,_,hmin⟩
  · exact ⟨ν,V,T,hfixed,hchain,hν,hn,hT,he⟩
  obtain ⟨ρ,σ,W,hρ,hσ,hlt,hW⟩ := lower_dimension hν hs hc' hsp' hb' hsub hy hmem hne hmin
  obtain ⟨ha,_,_⟩ := hρ.growth hν hs
  obtain ⟨ha',h0,_⟩ := hσ.growth ha hs
  have hf := hρ.spread hν hsp' (half_lt_self hb')
  have hw : P (Module.finrank ℝ W) :=
    ⟨σ,W,β/2/2,rfl,(hfixed.step hρ).step hσ,hσ.closure ha hs (hρ.closure hν hs hchain),ha',h0,
     hσ.control ha hs (hρ.control hν hs hc'),half_pos (half_pos hb'),
     hσ.spread ha hf (half_lt_self (half_pos hb')),hW⟩
  exact ((Nat.find_min' hex hw).not_gt (hlt.trans_eq hV)).elim

end Parabolic
