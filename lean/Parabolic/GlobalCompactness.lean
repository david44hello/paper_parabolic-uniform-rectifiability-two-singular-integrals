-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.RestrictionMatch
public import Parabolic.AnnularExhaust
public import Parabolic.TangentGap
public import Parabolic.Shells

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Parabolic
variable {d k : ℕ} {s C M : ℝ} {μ : ℕ → Measure (Point d)} {ν : Measure (Point d)}

theorem scalar_exterior_extension (hs : 0 < s) :
    HasExteriorExtension (scalar s : Point d → ℝ) := by
  intro a ha
  refine ⟨BoundedContinuousFunction.ofNormedAddCommGroup _
    (LimitKernel.continuous_capped s ha) _ (LimitKernel.capped_bound hs ha),?_⟩
  intro z hz
  change LimitKernel.capped s a z = _
  simp [LimitKernel.capped,scalar,max_eq_right hz.le]

/-- Global weak closure from local bounds, by uniqueness of each restriction.
The input measure sequence may have infinite total masses. -/
theorem global_annular_of_weak {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] {K : Point d → E}
    (hk : HasExteriorExtension K) (hm : 0 ≤ M) (hμ : ∀ i, (μ i).Regular)
    (hz : ∀ i, 0 ∈ (μ i).support) (hν : ν.Regular)
    (hmass : ∀ U : Set (Point d), IsCompact U → ∃ A : ℝ, ∀ j, μ j U ≤ ENNReal.ofReal A)
    (hw : Inputs.WeakOn μ ν univ) (h : ∀ i, Annular par (μ i) K M) :
    Annular par ν K M := by
  obtain ⟨_,φ,ω,hφ,_,_,hw'⟩ := weak_global_subsequence hμ hz hmass
  have hwφ : Inputs.WeakOn (μ ∘ φ) ν univ :=
    fun f hf hc ht => (hw f hf hc ht).comp hφ.tendsto_atTop
  apply annular_exhaust
  intro R _
  obtain ⟨n,hn⟩ := exhaustion_contains d R
  rw [hwφ.restrict_eq (hw' n).1 hν (by infer_instance) hn]
  exact ((hw' n).2 M hm E K hk h).restrict
    (measurableSet_gauge_mem measurable_uncurry_par measurableSet_Iio _)

/-- One limit preserves both operators, the projection estimate and
separation from excessive products. All constants survive unchanged. -/
theorem global_normalized_subsequence (hs : 0 < s)
    (hμ : ∀ j, ADR par s C (μ j)) (hz : ∀ j, 0 ∈ (μ j).support)
    (hd : ∀ R : ℝ, ∀ᶠ j in atTop, Below par (μ j) R) :
    ∃ (ν : Measure (Point d)) (φ : ℕ → ℕ), StrictMono φ ∧
      Inputs.WeakOn (μ ∘ φ) ν univ ∧ ADR par s C ν ∧ 0 ∈ ν.support ∧
      (∀ R, Below par ν R) ∧
      (∀ M : ℝ, 0 ≤ M → (∀ j, Annular par (μ j) (scalar s) M) → Annular par ν (scalar s) M) ∧
      (∀ M : ℝ, 0 ≤ M → (∀ j, Annular par (μ j) (evenHeat s) M) → Annular par ν (evenHeat s) M) ∧
      (∀ c, (∀ j, Projection (μ j) c) → Projection ν c) ∧
      (∀ k η, (∀ j, SeparatedProducts (μ j) s C k η) → SeparatedProducts ν s C k η) := by
  obtain ⟨ν,φ,ω,hφ,hreg,hw,hω⟩ :=
    weak_global_subsequence (fun i => (hμ i).regular) hz (mass_compact_uniform hs hμ)
  have ha : ∀ i, ADR par s C ((μ ∘ φ) i) := fun i => hμ (φ i)
  have hdiam : ∀ R : ℝ, ∀ᶠ i in atTop, Below par ((μ ∘ φ) i) R :=
    fun R => hφ.tendsto_atTop.eventually (hd R)
  have hzero := weakOn_zero_mem_support_global ha hdiam hreg hw (fun j => hz (φ j))
  have hν := weakOn_par_global_adr hs ha hdiam hreg hw hzero
  have hpass {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
      [CompleteSpace F] [SecondCountableTopology F] {K : Point d → F}
      (hk : HasExteriorExtension K) (M : ℝ) (hm : 0 ≤ M) (h : ∀ i, Annular par (μ i) K M) :
      Annular par ν K M := by
    apply annular_exhaust
    intro R _
    obtain ⟨n,hn⟩ := exhaustion_contains d R
    rw [hw.restrict_eq (hω n).1 hreg (by infer_instance) hn]
    exact ((hω n).2 M hm F K hk h).restrict
      (measurableSet_gauge_mem measurable_uncurry_par measurableSet_Iio _)
  exact ⟨ν,φ,hφ,hw,hν,hzero,weakOn_par_global_below hs ha hdiam hreg hw hzero,
    hpass (scalar_exterior_extension hs), hpass (EvenLimit.heat_extension hs),
    fun _ hc => weakOn_projection_global ha hdiam hreg hw (fun j => hc (φ j)),
    fun _ _ hh => SeparatedProducts.weak_limit hs ha hν hw (fun j => hh (φ j))⟩


/-- Noncollapse at radius one prevents the weak limit from becoming a
singleton, even if the approximating diameters stay bounded. -/
theorem normalized_limit_adr (hs : 0 < s)
    (hμ : ∀ j, ADR par s C (μ j)) (hz : ∀ j, 0 ∈ (μ j).support)
    (hd : ∀ j, Below par (μ j) 1) (hν : ν.Regular) (hw : Inputs.WeakOn μ ν univ) :
    ADR par s C ν ∧ 0 ∈ ν.support := by
  have hC := (hμ 0).positive
  have hlocal : Inputs.WeakOn μ ν (ball par 0 3) := fun f hf hc _ => hw f hf hc (subset_univ _)
  have ho : (0 : Point d) ∈ ball par 0 2 := by simp [ball, par, gauge]
  have hn := weakOn_support_limit hμ hd hν hlocal id strictMono_id (fun _ => 0) 0 hz
    tendsto_const_nhds ho
  refine ⟨weakOn_adr_of_positive_diameter hμ hν hw ?_,hn⟩
  obtain ⟨τ,hτ,ht,hb⟩ := exists_shell_ratio hs hC
  have hg := weakOn_par_local_growth hμ hd hν hlocal 0 ⟨hn,ho⟩
  by_contra hbad
  have hsmall : ν (ball par 0 (1/2)) ≤ ν (ball par 0 (τ*(1/2))) := by
    apply measure_mono_ae
    filter_upwards [Measure.support_mem_ae (μ := ν)] with p hp
    intro _
    exact lt_of_le_of_lt (show gauge (par 0 p) ≤ 0 from
      le_of_not_gt fun h => hbad ⟨0,hn,p,hp,h⟩) (by positivity)
  have hle := (hg _ (by norm_num : (0:ℝ) < 1/2) (by norm_num)).1.trans
    (hsmall.trans (hg _ (by positivity) (by linarith)).2)
  have hh := (ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ C * (τ*(1/2:ℝ))^s)).mp hle
  rw [Real.mul_rpow hτ.le (by norm_num : (0:ℝ) ≤ 1/2), ← mul_assoc] at hh
  have hpos : 0 < (1/2:ℝ)^s := by positivity
  have hlt := mul_le_mul_of_nonneg_right hb hpos.le
  have hfalse := hh.trans hlt
  field_simp at hfalse
  linarith

theorem exclude_iterated_product {k m : ℕ} {ε : ℝ} {σ : Measure (Point d)}
    (hs : 0 < s) (hε : 0 < ε) (hμ : ∀ j, ADR par s C (μ j))
    (hz : ∀ j, 0 ∈ (μ j).support) (hd : ∀ j, Below par (μ j) 1)
    (hh : ∀ j, HSDC par (μ j) s C k ε M)
    (hν : ν.Regular) (hw : Inputs.WeakOn μ ν univ)
    (hchain : RescalingClosure ν s C σ)
    (hzero : 0 ∈ σ.support) (hdiam : Below par σ 1) (hm : m = k+1 ∨ m = k+2) :
    ¬ LocalProduct par m (ball par 0 4) σ := by
  obtain ⟨η,hη,hgap⟩ := separated_of_hsdc hs (hμ 0).positive hε M
  have hbase := (normalized_limit_adr hs hμ hz hd hν hw).1
  have hav := SeparatedProducts.weak_limit hs hμ hbase hw (fun j => hgap (hμ j) (hh j))
  obtain ⟨hσ,hsep⟩ := hchain.separation hs hav
  exact hsep.no_product hη hσ hzero hdiam hm

end Parabolic
