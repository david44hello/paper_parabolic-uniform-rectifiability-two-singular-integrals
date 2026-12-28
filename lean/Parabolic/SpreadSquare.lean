-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.LowCodimension
public import Parabolic.Necessity
public import Parabolic.ScalarSeeds
public import Parabolic.ProjectionScale
public import Parabolic.WallSpread
public import Parabolic.ScalarSpread
public import Parabolic.ParScalar
public import Parabolic.SquareHeat
public import Parabolic.Propagation

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d k : ℕ} {s C M b ε : ℝ}

/-- Uniform flatness from the even heat bound, HSDC and a prescribed
positive time spread constant, in every codimension. -/
theorem hsdc_spread_flat (hh : Inputs.HLYY11i (groupDiff d))
    (hj : Inputs.ProductLimit (par : Diff d)) (hk : k < d)
    (he : s = (k:ℝ)+2) (hM : 0 < M) (hC : 0 < C)
    (hε : 0 < ε) (hb : 0 < b) (P : ℝ) :
    ∃ c : ℝ → ℝ, (∀ δ : ℝ, 0 < δ → 0 < c δ) ∧
      ∀ μ : Measure (Point d), ADR par s C μ →
        Annular par μ (evenHeat s) M → HSDC par μ s C k ε P →
        Spread μ b → Flat μ k c := by
  have hs : 0 < s := by rw [he]; positivity
  obtain ⟨η,hη,hgap⟩ := separated_of_hsdc hs hC hε P
  let W := fun μ : Measure (Point d) =>
    Annular par μ (evenHeat s) M ∧ SeparatedProducts μ s C k η ∧ Spread μ b
  have hlim (ρ : ℕ → Measure (Point d)) (hρ : ∀ i, ADR par s C (ρ i))
      (hp : ∀ i, W (ρ i)) (hz : ∀ i, 0 ∈ (ρ i).support)
      (hd : ∀ i, Below par (ρ i) 1) :
      ∃ (φ : ℕ → ℕ) (ν : Measure (Point d)), StrictMono φ ∧ ν.Regular ∧
        Inputs.WeakOn (ρ ∘ φ) ν univ ∧ ∀ δ : ℝ, 0 < δ → InsideFlat ν k δ := by
    obtain ⟨ν,φ,_,hφ,hν,hw,_⟩ := weak_global_subsequence
      (fun j => (hρ j).regular) hz (mass_compact_uniform hs hρ)
    have ha : ∀ i, ADR par s C ((ρ ∘ φ) i) := fun i => hρ (φ i)
    have hzero : ∀ i, 0 ∈ ((ρ ∘ φ) i).support := fun i => hz (φ i)
    have hdiam : ∀ i, Below par ((ρ ∘ φ) i) 1 := fun i => hd (φ i)
    obtain ⟨hreg,hn⟩ := normalized_limit_adr hs ha hzero hdiam hν hw
    have hheat := global_annular_of_weak (EvenLimit.heat_extension hs) hM.le
      (fun i => (ha i).regular) hzero hν (mass_compact_uniform hs ha) hw
      (fun i => (hp (φ i)).1)
    have hsep : SeparatedProducts ν s C k η :=
      SeparatedProducts.weak_limit hs ha hreg hw (fun i => (hp (φ i)).2.1)
    have hsp : Spread ν (b/2) :=
      spread_limit (μ := ρ ∘ φ) (b := b) (fun i => (hp (φ i)).2.2)
        (weakOn_support_approx_global ha hν hw)
        (weakOn_support_limit_below_one ha hdiam hν hw) (half_lt_self hb)
    exact ⟨φ,ν,hφ,hν,hw,
      separated_descent hh hj hk he hM hη hreg hn hheat hsep (half_pos hb) hsp⟩
  have hnorm (μ : Measure (Point d)) (_ : ADR par s C μ) (hp : W μ)
      (p : Point d) (_ : p ∈ μ.support) (R : ℝ) (hr : 0 < R)
      (_ : Below par μ R) : W (normalizeMeasure par s μ p R) :=
    ⟨hp.1.rescale_evenHeat_par hr p
      (par_homogeneous.normalizeHomeomorph par_invertibleTranslations p hr).measurableEmbedding,
      hp.2.1.normalize p hr, hp.2.2.normalize s p hr⟩
  obtain ⟨c,hpos,hc⟩ := uniform_flat_of_compactness W hlim hnorm
  exact ⟨c,hpos,fun μ hμ hheat hpack hsp =>
    hc μ hμ ⟨hheat,hgap hμ hpack,hsp⟩⟩

/-- Section 7, first weaker time test at integer dimension.
The forward bounds and the positive HSDC and spread constants are
uniform over the measures. Each prescribed positive HSDC threshold
and spread constant gives a uniform converse bound. -/
theorem spread_square (hh : Inputs.HLYY11i (groupDiff d))
    (hj : Inputs.ProductLimit (par : Diff d)) (hg : Inputs.Cao31 d k)
    (hr : Inputs.CaoForwardOn d k (range (lifted (d := d))))
    (hc : Inputs.Cao43_44On d k (range (lifted (d := d))))
    (ha : Inputs.AH123On d (range (lifted (d := d))))
    (hb : Inputs.AH123AntiOn d (range (lifted (d := d))))
    (hk : k < d) (hC : 0 < C) (hM : 0 < M) :
    let s := (k:ℝ)+2
    (∃ N η b : ℝ, 0 < N ∧ 0 < η ∧ 0 < b ∧
      ∀ μ : Measure (Point d), ADR par s C μ →
        Square par μ s k M →
          HSDC par μ s C k η N ∧ Annular par μ (forwardHeat s) N ∧
          Annular par μ (evenHeat s) N ∧ Spread μ b) ∧
    (∀ ε b : ℝ, 0 < ε → 0 < b →
      ∃ N : ℝ, 0 < N ∧ ∀ μ : Measure (Point d), ADR par s C μ →
        HSDC par μ s C k ε M → Annular par μ (evenHeat s) M →
        Spread μ b → Square par μ s k N) := by
  intro s
  have hs : 0 < s := by unfold s; positivity
  constructor
  · obtain ⟨Q,hQ,hscalar⟩ := square_to_scalar hc ha hk hC hM
    obtain ⟨η,G,hη,hG,hpack⟩ := par_hsdc_of_scalar hj k hC hQ
    obtain ⟨b,hb',hspread⟩ := spread_of_scalar (d := d) hs hC hQ
    obtain ⟨P,hP,hheat⟩ := square_to_heat hr hc ha hb hk hC hM
    refine ⟨max G P,η,b,lt_max_of_lt_left hG,hη,hb',?_⟩
    intro μ hμ hS
    have hq := hscalar μ hμ hS
    obtain ⟨hf,he⟩ := hheat μ hμ hS
    exact ⟨(hpack μ hμ hq).increase (le_max_left _ _),
      hf.increase (le_max_right _ _),he.increase (le_max_right _ _),
      hspread μ hμ hq⟩
  · intro ε b hε hb'
    obtain ⟨f,hpos,hflat⟩ := hsdc_spread_flat hh hj hk
      (rfl : s = (k:ℝ)+2) hM hC hε hb' M
    obtain ⟨N,hN,hprop⟩ := propagation hg hk hC hb' hM hpos
    refine ⟨N,hN,?_⟩
    intro μ hμ hpack hheat hsp
    exact hprop μ hμ hsp (hflat μ hμ hheat hpack hsp) hheat

end Parabolic
