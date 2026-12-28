-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Inputs.Published
public import Parabolic.Sharp
public import Parabolic.WBP
public import Parabolic.Maximal

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic
variable {d m k : ℕ} {δ : Diff d} {s C : ℝ}

/-- Discrepancy tests on B only see the restrictions of the two measures to B. -/
theorem discrepancy_congr_right {μ σ ν : Measure (Point d)} {B : Set (Point d)}
    (h : σ.restrict B = ν.restrict B) :
    discrepancy δ μ σ B = discrepancy δ μ ν B := by
  unfold discrepancy
  refine iSup_congr fun f => iSup_congr fun hf => ?_
  have hz : ∀ x ∉ B, f x = 0 := by
    intro x hx
    by_contra hne
    exact hx (hf (subset_tsupport f hne))
  have he : (∫ x, f x ∂σ) = ∫ x, f x ∂ν := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (μ := ν) hz, h]
  rw [he]

theorem local_product_dimension {B : Set (Point d)} {σ : Measure (Point d)}
    (h : LocalProduct δ m B σ) : m ≤ d := by
  obtain ⟨_,L,_⟩ := h
  simpa [Space] using LinearMap.finrank_le_finrank_of_injective
    (f := L.toLinearMap) L.injective

/-- The empty class in a spatial dimension too small has infinite error. -/
theorem product_error_top (hd : d < m) (μ : Measure (Point d)) (p : Point d) (r : ℝ) :
    productError δ μ s C m p r = ∞ := by
  apply top_unique
  refine le_iInf fun σ => le_iInf fun _ => le_iInf fun hσ => ?_
  exact (hd.not_ge (local_product_dimension hσ)).elim

/-- A strict threshold at unit scale supplies an actual product, even if the
infimum is not attained. The original competitor need only agree locally with it. -/
theorem unit_product_approx {μ : Measure (Point d)} {ε : ℝ≥0∞}
    (h : productError δ μ s C m 0 1 < ε) :
    ∃ (g : Point d) (L : Space m →ₗᵢ[ℝ] Space d) (γ : Measure ℝ),
      Isotropic δ L ∧ γ.Regular ∧ γ ≠ 0 ∧
      discrepancy δ μ (productModel δ g L γ) (ball δ 0 3) < ε := by
  unfold productError at h
  obtain ⟨σ,h⟩ := iInf_lt_iff.mp h
  obtain ⟨_,h⟩ := iInf_lt_iff.mp h
  obtain ⟨hloc,h⟩ := iInf_lt_iff.mp h
  obtain ⟨g,L,γ,hi,hr,hn,he⟩ := hloc
  simp only [mul_one, Real.one_rpow, ENNReal.ofReal_one, one_mul] at he h
  refine ⟨g,L,γ,hi,hr,hn,?_⟩
  rwa [← discrepancy_congr_right he]

/-- Apply the cited local limit lemma to errors tending to zero after normalization.
The local competitor can vary with j. The limiting time measure is nonzero. -/
theorem unit_product_limit (hj : Inputs.ProductLimit δ) (hkm : k < m)
    (hball : ball δ 0 1 ∈ 𝓝 (0 : Point d))
    {μ : ℕ → Measure (Point d)} {ν : Measure (Point d)}
    (hμ : ∀ j, (μ j).Regular) (hν : ν.Regular) (hzero : 0 ∈ ν.support)
    (hw : Inputs.WeakOn μ ν (ball δ 0 3))
    (he : Tendsto (fun j => productError δ (μ j) s C m 0 1) atTop (𝓝 0)) :
    ∃ (L : Space m →ₗᵢ[ℝ] Space d) (γ : Measure ℝ), Isotropic δ L ∧ γ.Regular ∧ γ ≠ 0 ∧
      ν.restrict (ball δ 0 1) = (productModel δ 0 L γ).restrict (ball δ 0 1) := by
  let e := fun j => productError δ (μ j) s C m 0 1
  obtain ⟨N,hN⟩ := eventually_atTop.1 (he.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 by norm_num)))
  let τ (j : ℕ) := ENNReal.ofReal (1 / ((j : ℝ) + 1))
  have ht : Tendsto τ atTop (𝓝 0) := by
    simpa [τ] using ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hadd : ∀ j : ℕ, e (j+N) < e (j+N) + τ j := by
    intro j
    exact ENNReal.lt_add_right (ne_top_of_lt (hN _ (Nat.le_add_left N j)))
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  choose g L γ hi hr hn hd using fun j => unit_product_approx (hadd j)
  let σ := fun j => productModel δ (g j) (L j) (γ j)
  have hm : m ≤ d := by
    simpa [Space] using LinearMap.finrank_le_finrank_of_injective
      (f := (L 0).toLinearMap) (L 0).injective
  have shift : Tendsto (fun j : ℕ => j + N) atTop atTop := tendsto_add_atTop_nat N
  have hw' : Inputs.WeakOn (fun j => μ (j+N)) ν (ball δ 0 3) :=
    fun f hf hc hsub => (hw f hf hc hsub).comp shift
  have hlim : Tendsto (fun j => discrepancy δ (μ (j+N)) (σ j) (ball δ 0 3)) atTop (𝓝 0) := by
    have hsum : Tendsto (fun j => e (j+N) + τ j) atTop (𝓝 0) := by
      simpa only [e, Function.comp_apply, zero_add] using (he.comp shift).add ht
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ => zero_le) (fun j => (hd j).le)
  obtain ⟨V,timeMeasure,his,hreg,heq⟩ :=
    hj k m hkm hm 1 3 (by norm_num) (by norm_num) (fun j => μ (j+N)) σ ν
      (fun j => hμ _) hν hzero hw' (fun j => ⟨g j,L j,γ j,hi j,hr j,hn j,rfl⟩) hlim
  refine ⟨V,timeMeasure,his,hreg,?_,heq⟩
  intro hz
  rw [hz, productModel, Measure.prod_zero, Measure.map_zero, Measure.restrict_zero] at heq
  exact ((Measure.mem_support_iff_forall _).mp hzero _ hball).ne' (Measure.restrict_eq_zero.mp heq)
end Parabolic
