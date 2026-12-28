-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.ProductBlowup
public import Parabolic.ProductScale
public import Parabolic.ProductLimit
public import Parabolic.GlobalCompactness
public import Parabolic.Atomic
public import Parabolic.AxisModel
public import Parabolic.Contact

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d j : ℕ} {μ : Measure (Point d)} {s C : ℝ}
  {V : Submodule ℝ (Space d)} {T : Set ℝ}

/-- A restriction to the original patch is invisible in a fixed rescaled
ball when the centers stay in a compact subset and the scales shrink. -/
theorem normalized_restrict_eventually {U K : Set (Point d)}
    {x : ℕ → Point d} {t : ℕ → ℝ} (hK : IsCompact K) (ho : IsOpen U) (hk : K ⊆ U)
    (hx : ∀ i, x i ∈ K) (ht : ∀ i, 0 < t i) (ht0 : Tendsto t atTop (𝓝 0))
    (s R : ℝ) (ν : Measure (Point d)) :
    ∀ᶠ i in atTop, (normalizeMeasure par s (ν.restrict U) (x i) (t i)).restrict (ball par 0 R) =
      (normalizeMeasure par s ν (x i) (t i)).restrict (ball par 0 R) := by
  obtain ⟨δ,hδ,hsub⟩ := compact_par_ball_neighborhood hK ho hk
  have hlim : Tendsto (fun i => t i * R) atTop (𝓝 0) := by simpa using ht0.mul_const R
  filter_upwards [hlim.eventually_lt_const hδ] with i hi
  have hb : MeasurableSet (ball par (0 : Point d) R) :=
    measurableSet_gauge_mem measurable_uncurry_par measurableSet_Iio _
  have hm := (par_homogeneous.continuous_normalizeMap (x i) (t i)).measurable
  have he := par_homogeneous.preimage_ball_normalizeMap (ht i) (x i) (x i) R
  rw [par_homogeneous.normalizeMap_center] at he
  have hball : ball par (x i) (t i * R) ⊆ U :=
    fun q hq => hsub _ (hx i) (show gauge (par (x i) q) < δ from lt_trans hq hi)
  unfold normalizeMeasure
  rw [Measure.restrict_smul, Measure.restrict_smul, Measure.restrict_map hm hb,
    Measure.restrict_map hm hb, he, Measure.restrict_restrict_of_subset hball]

theorem normalized_product_model {γ : Measure ℝ} (hγ : γ.Regular) (hn : γ ≠ 0)
    (L : Space j →ₗᵢ[ℝ] Space d) (s : ℝ) (x : Point d) {t c : ℝ} (ht : 0 < t) (hc : 0 < c) :
    ∃ (g : Point d) (L' : Space j →ₗᵢ[ℝ] Space d) (γ' : Measure ℝ),
      Isotropic par L' ∧ γ'.Regular ∧ γ' ≠ 0 ∧
      ENNReal.ofReal c • normalizeMeasure par s (productModel par 0 L γ) x t =
        productModel par g L' γ' := by
  have := productTimeScale_regular j s ht (γ := γ)
  let g := scale t⁻¹ (par 0 x)
  refine ⟨g,L,ENNReal.ofReal c • productTimeScale j s t γ,fun _ _ => sub_zero _,
    Measure.Regular.smul ENNReal.ofReal_ne_top,?_,?_⟩
  · rw [Ne,Measure.ennreal_smul_eq_zero]
    exact not_or.mpr ⟨(ENNReal.ofReal_pos.mpr hc).ne',productTimeScale_ne_zero j s ht hn⟩
  · unfold normalizeMeasure normalizeMap
    rw [productModel_rescale par_homogeneous (fun x => sub_zero x) (fun x => zero_sub x) s ht]
    unfold productModel
    rw [Measure.prod_smul_right]
    exact (Measure.map_smul _ (chart_continuous par_homogeneous g L).aemeasurable).symm


/-- A second blow-up converts spatial-translation invariance of the support
into an exact product measure on the fourfold ball. The scalar estimate,
when provided, survives with the same bound. -/
theorem product_tangent (hj : Inputs.ProductLimit (par : Diff d))
    (hs : 0 < s) (hμ : ADR par s C μ) (hz : 0 ∈ μ.support)
    (hd : ∀ R, Below par μ R) (he : μ.support = {q | q.1 ∈ V ∧ q.2 ∈ T})
    (L : Space j →ₗᵢ[ℝ] Space d) (hL : LinearMap.range L.toLinearMap = V) :
    ∃ (ν : Measure (Point d)) (A : Space j →ₗᵢ[ℝ] Space d) (γ : Measure ℝ),
      RescalingClosure μ s C ν ∧ ADR par s C ν ∧ 0 ∈ ν.support ∧
      (∀ R, Below par ν R) ∧ γ.Regular ∧ γ ≠ 0 ∧
      ν.restrict (ball par 0 4) = (productModel par 0 A γ).restrict (ball par 0 4) ∧
      ∀ M : ℝ, 0 ≤ M → Annular par μ (scalar s) M → Annular par ν (scalar s) M := by
  rcases Nat.eq_zero_or_pos j with rfl|hj'
  · have haxis : ∀ x ∈ μ.support, x.1 = 0 := by
      intro x hx
      rw [he] at hx
      have hx' := hx.1
      rw [← hL] at hx'
      obtain ⟨v,hv⟩ := hx'
      rw [← hv,Subsingleton.elim v 0,map_zero]
    obtain ⟨γ,hr,hn,h⟩ := axis_product_local hμ.regular hz haxis L
    exact ⟨μ,L,γ,.base hμ,hμ,hz,hd,hr,hn,h,fun _ _ h => h⟩
  obtain ⟨K,x,t,c,hK,hsub,hx,ht,hc,ht0,herr⟩ := product_support_blowup hs hμ hz hd he L hL
  let ρ := fun i => normalizeMeasure par s μ (x i) (t i)
  have ha : ∀ i, ADR par s C (ρ i) := fun i => hμ.normalize par_homogeneous _ (ht i)
  have hz' : ∀ i, 0 ∈ (ρ i).support := fun i =>
    par_homogeneous.zero_mem_support_normalizeMeasure (ht i) s (hsub (hx i)).1
  obtain ⟨ν,φ,hφ,hw,hν,h0,hdiam,hpass,_⟩ :=
    global_normalized_subsequence hs ha hz' (hμ.diameters_grow x ht ht0)
  let σ := fun i => ENNReal.ofReal (c i) • normalizeMeasure par s
    (productModel par 0 L (averageTime μ)) (x i) (t i)
  have hσ := fun i => normalized_product_model (averageTime_regular hμ.regular)
    (averageTime_ne_zero hz) L s (x i) (ht i) (hc i)
  have hl : Tendsto (fun i => discrepancy par (ρ i) (σ i) (ball par 0 6)) atTop (𝓝 0) := by
    apply herr.congr'
    have ho : IsOpen (ball par (0 : Point d) 1) :=
      isOpen_Iio.preimage (continuous_gauge.comp (continuous_const.sub continuous_id))
    filter_upwards [normalized_restrict_eventually hK ho (hsub.trans inter_subset_right)
      hx ht ht0 s 6 (productModel par 0 L (averageTime μ))] with i hi
    apply discrepancy_congr_right
    unfold σ
    rw [Measure.restrict_smul,Measure.restrict_smul,hi]
  have hjd : j ≤ d := by
    simpa [Space] using LinearMap.finrank_le_finrank_of_injective (f := L.toLinearMap) L.injective
  obtain ⟨A,γ,_,hr,hprod⟩ := hj 0 j hj' hjd 4 6 (by norm_num) (by norm_num)
    (ρ ∘ φ) (σ ∘ φ) ν (fun i => (ha _).regular) hν.regular h0
    (fun f hf hfc _ => hw f hf hfc (subset_univ _)) (fun i => hσ (φ i))
    (hl.comp hφ.tendsto_atTop)
  refine ⟨ν,A,γ,.limit (x ∘ φ) (t ∘ φ) (fun i => ht _) (.base hμ) hw hν,
    hν,h0,hdiam,hr,?_,hprod,?_⟩
  · intro hnull
    rw [hnull,productModel,Measure.prod_zero,Measure.map_zero,Measure.restrict_zero] at hprod
    have hb : ball par 0 4 ∈ 𝓝 (0 : Point d) :=
      mem_of_superset par_homogeneous.unit_nhds fun _ hx =>
        (show gauge _ < 1 from hx).trans (by norm_num : (1:ℝ) < 4)
    exact ((Measure.mem_support_iff_forall _).mp h0 _ hb).ne' (Measure.restrict_eq_zero.mp hprod)
  · intro M hM hQ
    exact hpass _ hM fun i => hQ.rescale_scalar_par (ht i) (x i)
      (par_homogeneous.normalizeHomeomorph par_invertibleTranslations (x i) (ht i)).measurableEmbedding


/-- For a product support, the lower-dimensional alternatives contradict
the annular scalar estimate on a further, exact product. -/
theorem scalar_product_dimension (hj : Inputs.ProductLimit (par : Diff d))
    (hs : 0 < s) (hμ : ADR par s C μ) (hz : 0 ∈ μ.support)
    (hd : ∀ R, Below par μ R) (he : μ.support = {q | q.1 ∈ V ∧ q.2 ∈ T})
    {M : ℝ} (hM : 0 < M) (hQ : Annular par μ (scalar s) M) :
    s = (Module.finrank ℝ V : ℝ) + 2 := by
  obtain ⟨h₁,h₂⟩ := hμ.product_support_dimension hd hz he
  refine h₂.eq_or_lt.resolve_right ?_
  intro hlt
  obtain ⟨L,hL⟩ := FlatProduct.spatial_isometry V
  obtain ⟨ν,A,γ,_,hν,h0,hbelow,hγ,_,heq,hpass⟩ := product_tangent hj hs hμ hz hd he L hL
  have hsub : ball par (0 : Point d) 1 ⊆ ball par 0 4 :=
    fun p hp => (show gauge (par 0 p) < 1 from hp).trans (by norm_num)
  have hr := congrArg (fun ρ : Measure (Point d) => ρ.restrict (ball par 0 1)) heq
  simp only [Measure.restrict_restrict_of_subset hsub] at hr
  exact no_normalized_product (par_linearChart A) par_homogeneous (fun p => sub_zero p)
    par_triangle hs h₁ hlt hν.positive hM (hpass M hM.le hQ) h0 hr
    (fun p hp r hpos _ => hν.bounds p hp.1 r hpos (hbelow r))

theorem separated_product_dimension (hj : Inputs.ProductLimit (par : Diff d))
    (hs : 0 < s) (hμ : ADR par s C μ) (hz : 0 ∈ μ.support)
    (hd : ∀ R, Below par μ R) (he : μ.support = {q | q.1 ∈ V ∧ q.2 ∈ T})
    {k : ℕ} {η : ℝ} (hη : 0 < η) (hk : s = (k:ℝ)+2) (hsep : SeparatedProducts μ s C k η) :
    Module.finrank ℝ V = k := by
  obtain ⟨h₁,h₂⟩ := hμ.product_support_dimension hd hz he
  have hlow : k ≤ Module.finrank ℝ V := by exact_mod_cast (by linarith : (k:ℝ) ≤ Module.finrank ℝ V)
  have hhigh : Module.finrank ℝ V ≤ k+2 := by rw [hk] at h₁; exact_mod_cast h₁
  by_contra hne
  obtain ⟨L,hL⟩ := FlatProduct.spatial_isometry V
  obtain ⟨ν,A,γ,hres,hν,h0,hbelow,hγ,hn,heq,_⟩ := product_tangent hj hs hμ hz hd he L hL
  apply (hres.separation hs hsep).2.no_product (m := Module.finrank ℝ V)
    hη hν h0 (hbelow 1) (by omega)
  exact ⟨0,A,γ,fun _ _ => sub_zero _,hγ,hn,heq⟩

end Parabolic
