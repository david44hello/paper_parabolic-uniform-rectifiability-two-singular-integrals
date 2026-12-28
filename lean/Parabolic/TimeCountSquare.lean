-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.TimeCard
public import Parabolic.TimeCountLimit
public import Parabolic.ProjectionSeeds
public import Parabolic.EmbedBeta
public import Parabolic.Propagation

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d k : ℕ} {s C M α c b : ℝ} {μ ν : Measure (Point d)}

theorem weakOn_timeCount_global {ρ : ℕ → Measure (Point d)}
    (hρ : ∀ j, ADR par s C (ρ j))
    (hd : ∀ R : ℝ, ∀ᶠ j in atTop, Below par (ρ j) R)
    (hν : ν.Regular) (hw : Inputs.WeakOn ρ ν univ)
    (hcount : ∀ j, TimeCount (ρ j) α c) :
    TimeCount ν α c :=
  timeCount_limit hcount (weakOn_support_approx_global hρ hν hw)
    (weakOn_support_limit_global hρ hd hν hw)

/-- The time counting estimate persists with the original exponent and
constant along every finite chain of tangents. -/
theorem TangentChain.timeCount (h : TangentChain μ s ν) (hs : 0 < s)
    (hμ : ADR par s C μ) (hcount : TimeCount μ α c) :
    TimeCount ν α c := by
  induction h with
  | refl => exact hcount
  | @step ν σ y h ht ih =>
    obtain ⟨_,hσ,r,hr,hr0,hw⟩ := ht
    have hν := h.regular hs hμ
    exact weakOn_timeCount_global (fun j => hν.normalize par_homogeneous y (hr j))
      (hν.diameters_grow (fun _ => y) hr hr0) hσ hw
      (fun j => ih.normalize s y (hr j))

/-- The product support obtained by heat descent lies in a vertical
plane of spatial dimension at most k. Enlarging its spatial direction
to dimension k gives an interior witness at every positive tolerance. -/
theorem timeCount_descent (hh : Inputs.HLYY11i (groupDiff d))
    (hk : k < d) (hs : 0 < s) (hM : 0 < M)
    (hμ : ADR par s C μ) (hz : 0 ∈ μ.support)
    (hheat : Annular par μ (evenHeat s) M)
    (hb : 0 < b) (hsp : Spread μ b) (hcount : TimeCount μ α c)
    (hdim : ∀ σ : Measure (Point d), ADR par s C σ → 0 ∈ σ.support →
      (∀ r : ℝ, Below par σ r) →
      ∀ (V : Submodule ℝ (Space d)) (T : Set ℝ),
        σ.support = (V : Set (Space d)) ×ˢ T →
        TimeCount σ α c → Module.finrank ℝ V ≤ k) :
    ∀ ε : ℝ, 0 < ε → InsideFlat μ k ε := by
  obtain ⟨p,t,ν,σ,V,T,hp,ht,ht0,hw,hν,_,hchain,_,hσ,hzero,hbelow,_,he⟩ :=
    heat_product_support hh (by omega) hs hM hμ hz hheat hb hsp
  have hcountν : TimeCount ν α c :=
    weakOn_timeCount_global
      (fun i => hμ.normalize par_homogeneous (p i) (ht i))
      (hμ.diameters_grow p ht ht0) hν.regular hw
      (fun i => hcount.normalize s (p i) (ht i))
  have hcountσ := hchain.timeCount hs hν hcountν
  have hprod : σ.support = (V : Set (Space d)) ×ˢ T := he
  have hV := hdim σ hσ hzero hbelow V T hprod hcountσ
  obtain ⟨W,hVW,hW⟩ := exists_le_submodule_finrank_eq hk.le V hV
  have hmem (q : Point d) (hq : q ∈ σ.support) : q.1 - 0 ∈ W := by
    rw [he] at hq
    rw [sub_zero]
    exact hVW hq.1
  intro ε hε
  have hf : HasFlat σ k ε :=
    HasFlat.of_plane (V := W) (a := 0) hzero hW hmem hε
  exact flat_from_moving_scales hμ hν.regular hp ht ht0 hw
    (hchain.flat hs hν hf)

/-- Uniform spread and flatness for the even heat and time counting
conditions at the prescribed integer dimension. -/
theorem timeCount_flat (hh : Inputs.HLYY11i (groupDiff d))
    (hk : k < d) (he : s = (k:ℝ)+2) (hM : 0 < M)
    (hα : 1/2 < α) (hc : 0 < c)
    (hdim : ∀ σ : Measure (Point d), ADR par s C σ → 0 ∈ σ.support →
      (∀ r : ℝ, Below par σ r) →
      ∀ (V : Submodule ℝ (Space d)) (T : Set ℝ),
        σ.support = (V : Set (Space d)) ×ˢ T →
        TimeCount σ α c → Module.finrank ℝ V ≤ k) :
    ∃ (b : ℝ) (f : ℝ → ℝ), 0 < b ∧ (∀ ε : ℝ, 0 < ε → 0 < f ε) ∧
      ∀ μ : Measure (Point d), ADR par s C μ →
        Annular par μ (evenHeat s) M → TimeCount μ α c →
        Spread μ b ∧ Flat μ k f := by
  have hs : 0 < s := by rw [he]; positivity
  have hα0 : 0 < α := by linarith only [hα]
  obtain ⟨b,hb,hspread⟩ := spread_of_time_count hα0 hc
  let P := fun μ : Measure (Point d) =>
    Annular par μ (evenHeat s) M ∧ TimeCount μ α c
  have hlim (ρ : ℕ → Measure (Point d)) (hρ : ∀ i, ADR par s C (ρ i))
      (hp : ∀ i, P (ρ i)) (hz : ∀ i, 0 ∈ (ρ i).support)
      (hd : ∀ i, Below par (ρ i) 1) :
      ∃ (φ : ℕ → ℕ) (ν : Measure (Point d)), StrictMono φ ∧ ν.Regular ∧
        Inputs.WeakOn (ρ ∘ φ) ν univ ∧ ∀ ε : ℝ, 0 < ε → InsideFlat ν k ε := by
    obtain ⟨ν,φ,_,hφ,hν,hw,_⟩ := weak_global_subsequence
      (fun j => (hρ j).regular) hz (mass_compact_uniform hs hρ)
    have ha : ∀ i, ADR par s C ((ρ ∘ φ) i) := fun i => hρ (φ i)
    have hzero : ∀ i, 0 ∈ ((ρ ∘ φ) i).support := fun i => hz (φ i)
    have hdiam : ∀ i, Below par ((ρ ∘ φ) i) 1 := fun i => hd (φ i)
    obtain ⟨hreg,hn⟩ := normalized_limit_adr hs ha hzero hdiam hν hw
    have hheat := global_annular_of_weak (EvenLimit.heat_extension hs) hM.le
      (fun i => (ha i).regular) hzero hν (mass_compact_uniform hs ha) hw
      (fun i => (hp (φ i)).1)
    have hcount : TimeCount ν α c :=
      timeCount_limit (μ := ρ ∘ φ) (fun i => (hp (φ i)).2)
        (weakOn_support_approx_global ha hν hw)
        (weakOn_support_limit_below_one ha hdiam hν hw)
    exact ⟨φ,ν,hφ,hν,hw,
      timeCount_descent hh hk hs hM hreg hn hheat hb
        (hspread ν hcount) hcount hdim⟩
  have hnorm (μ : Measure (Point d)) (_ : ADR par s C μ) (hp : P μ)
      (p : Point d) (_ : p ∈ μ.support) (R : ℝ) (hr : 0 < R)
      (_ : Below par μ R) : P (normalizeMeasure par s μ p R) :=
    ⟨hp.1.rescale_evenHeat_par hr p
      (par_homogeneous.normalizeHomeomorph par_invertibleTranslations p hr).measurableEmbedding,
      hp.2.normalize s p hr⟩
  obtain ⟨f,hpos,hflat⟩ := uniform_flat_of_compactness P hlim hnorm
  exact ⟨b,f,hb,hpos,fun μ hμ hheat hcount =>
    ⟨hspread μ hcount,hflat μ hμ ⟨hheat,hcount⟩⟩⟩

/-- Section 7. At integer dimension, the bounded even heat operator and
the lower time counting estimate with exponent greater than one half
imply the uniform vertical square estimate, given the product dimension
bound. -/
theorem timeCount_square_of_dimension (hh : Inputs.HLYY11i (groupDiff d))
    (hCao : Inputs.Cao31 d k) (hk : k < d) (he : s = (k:ℝ)+2)
    (hC : 0 < C) (hM : 0 < M) (hα : 1/2 < α) (hc : 0 < c)
    (hdim : ∀ σ : Measure (Point d), ADR par s C σ → 0 ∈ σ.support →
      (∀ r : ℝ, Below par σ r) →
      ∀ (V : Submodule ℝ (Space d)) (T : Set ℝ),
        σ.support = (V : Set (Space d)) ×ˢ T →
        TimeCount σ α c → Module.finrank ℝ V ≤ k) :
    ∃ K : ℝ, 0 < K ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      Annular par μ (evenHeat s) M → TimeCount μ α c →
      Square par μ s k K := by
  obtain ⟨b,f,hb,hpos,hseed⟩ := timeCount_flat hh hk he hM hα hc hdim
  subst s
  obtain ⟨K,hK,hprop⟩ := propagation hCao hk hC hb hM hpos
  refine ⟨K,hK,?_⟩
  intro μ hμ hheat hcount
  obtain ⟨hsp,hflat⟩ := hseed μ hμ hheat hcount
  exact hprop μ hμ hsp hflat hheat

end Parabolic
