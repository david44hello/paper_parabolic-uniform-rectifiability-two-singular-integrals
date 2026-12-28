-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.NoContact
public import Parabolic.GlobalCompactness

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section
namespace Parabolic
variable {d : ℕ}

theorem contact_rescaled (z y q : Point d) {r : ℝ} (hr : 0 < r)
    (h : euclideanSq z y ≤ euclideanSq z (denormalizeMap par y r q)) :
    0 ≤ 2 * inner ℝ (y.1-z.1) q.1 +
      r * (‖q.1‖^2 + 2*(y.2-z.2)*q.2 + r^2*q.2^2) := by
  have hx : z.1 - (denormalizeMap par y r q).1 = -((y.1-z.1) + r • q.1) := by
    simp only [denormalizeMap,par,scale,Prod.fst_sub,Prod.fst_neg]
    abel
  apply nonneg_of_mul_nonneg_right _ hr
  unfold euclideanSq at h
  rw [hx,norm_neg,norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_of_nonneg hr.le,
    norm_sub_rev y.1 z.1] at h
  simp only [denormalizeMap,par,scale,Prod.snd_sub,Prod.snd_neg] at h
  linarith only [h]


variable {z y : Point d} {r : ℕ → ℝ} {q : ℕ → Point d} {p : Point d}
  {s C : ℝ} {μ ν : Measure (Point d)} {V : Submodule ℝ (Space d)}

/-- Only the spatial linear term survives the parabolic dilation. -/
theorem contact_limit (hr : ∀ j, 0 < r j) (hr0 : Tendsto r atTop (𝓝 0))
    (hq : Tendsto q atTop (𝓝 p))
    (h : ∀ j, euclideanSq z y ≤ euclideanSq z (denormalizeMap par y (r j) (q j))) :
    0 ≤ inner ℝ (y.1-z.1) p.1 := by
  let F : ℝ × Point d → ℝ := fun w => 2 * inner ℝ (y.1-z.1) w.2.1 +
    w.1 * (‖w.2.1‖^2 + 2*(y.2-z.2)*w.2.2 + w.1^2*w.2.2^2)
  have hc : Continuous F := by unfold F; fun_prop
  have ht := (hc.tendsto (0,p)).comp (hr0.prodMk_nhds hq)
  have hh : 0 ≤ F (0,p) := ge_of_tendsto ht
    (Eventually.of_forall fun j => contact_rescaled z y (q j) (hr j) (h j))
  simp only [F,zero_mul,add_zero] at hh
  linarith

theorem tangent_halfspace (hμ : ADR par s C μ) (hν : ν.Regular)
    (hr : ∀ j, 0 < r j) (hr0 : Tendsto r atTop (𝓝 0))
    (hw : Inputs.WeakOn (fun j => normalizeMeasure par s μ y (r j)) ν univ)
    (hnear : ∀ q ∈ μ.support, euclideanSq z y ≤ euclideanSq z q) :
    ∀ p ∈ ν.support, 0 ≤ inner ℝ (y.1-z.1) p.1 := by
  intro p hp
  obtain ⟨q,hq,hlim⟩ := weakOn_support_approx_global
    (fun j => hμ.normalize par_homogeneous y (hr j)) hν hw p hp
  refine contact_limit hr hr0 hlim (fun j => hnear _ ?_)
  exact (par_homogeneous.mem_support_normalizeMeasure_iff par_invertibleTranslations
    (hr j) s μ y (q j)).mp (hq j)

theorem tangent_subspace (hμ : ADR par s C μ) (hν : ν.Regular)
    (hy : y ∈ μ.support) (hr : ∀ j, 0 < r j)
    (hw : Inputs.WeakOn (fun j => normalizeMeasure par s μ y (r j)) ν univ)
    (hV : ∀ q ∈ μ.support, q.1 ∈ V) :
    ∀ p ∈ ν.support, p.1 ∈ V := by
  intro p hp
  obtain ⟨q,hq,hlim⟩ := weakOn_support_approx_global
    (fun j => hμ.normalize par_homogeneous y (hr j)) hν hw p hp
  refine V.isClosed_of_finiteDimensional.mem_of_tendsto ((continuous_fst.tendsto p).comp hlim)
    (Eventually.of_forall ?_)
  intro j
  have hq' := hq j
  rw [par_homogeneous.support_normalizeMeasure par_invertibleTranslations (hr j)] at hq'
  obtain ⟨x,hx,hh⟩ := hq'
  change (q j).1 ∈ V
  rw [← hh]
  exact V.smul_mem _ (V.sub_mem (hV x hx) (hV y hy))


/-- A tangent is a weak limit at a fixed support center along positive
scales tending to zero. No regularity of the limit is built into this definition. -/
def TangentAt (s : ℝ) (μ : Measure (Point d)) (y : Point d) (ν : Measure (Point d)) : Prop :=
  y ∈ μ.support ∧ ν.Regular ∧ ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧ Tendsto r atTop (𝓝 0) ∧
    Inputs.WeakOn (fun i => normalizeMeasure par s μ y (r i)) ν univ

theorem ADR.diameters_grow (hμ : ADR par s C μ) (y : ℕ → Point d)
    (hr : ∀ i, 0 < r i) (hr0 : Tendsto r atTop (𝓝 0)) :
    ∀ R : ℝ, ∀ᶠ j in atTop, Below par (normalizeMeasure par s μ (y j) (r j)) R := by
  obtain ⟨a,ha,b,hb,hpos⟩ := hμ.diameter
  intro R
  have ht : Tendsto (fun j => r j * R) atTop (𝓝 0) := by
    simpa using hr0.mul_const R
  filter_upwards [ht.eventually_lt_const hpos] with j hj
  exact (par_homogeneous.below_normalizeMeasure_iff (hr j) s μ (y j) R).mpr ⟨a,ha,b,hb,hj⟩

theorem ADR.exists_tangent (hμ : ADR par s C μ) (hs : 0 < s) (hy : y ∈ μ.support) :
    ∃ ν, TangentAt s μ y ν := by
  let t := fun i : ℕ => 1/((i:ℝ)+1)
  have ht (i) : 0 < t i := by unfold t; positivity
  have ht0 : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨ν,φ,hφ,hw,hν,_⟩ := global_normalized_subsequence hs
    (fun j => hμ.normalize par_homogeneous y (ht j))
    (fun j => par_homogeneous.zero_mem_support_normalizeMeasure (ht j) s hy)
    (hμ.diameters_grow (fun _ => y) ht ht0)
  exact ⟨ν,hy,hν.regular,t ∘ φ,fun j => ht (φ j),ht0.comp hφ.tendsto_atTop,hw⟩

theorem TangentAt.growth (h : TangentAt s μ y ν) (hμ : ADR par s C μ) (hs : 0 < s) :
    ADR par s C ν ∧ 0 ∈ ν.support ∧ ∀ R, Below par ν R := by
  obtain ⟨hy,hν,r,hr,ht,hw⟩ := h
  have ha := fun i => hμ.normalize par_homogeneous y (hr i)
  have hd := hμ.diameters_grow (fun _ => y) hr ht
  have hz := weakOn_zero_mem_support_global ha hd hν hw
    (fun j => par_homogeneous.zero_mem_support_normalizeMeasure (hr j) s hy)
  exact ⟨weakOn_par_global_adr hs ha hd hν hw hz,hz,weakOn_par_global_below hs ha hd hν hw hz⟩

end Parabolic
