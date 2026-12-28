-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.ScalarSeeds
public import Parabolic.NoSliceLimit

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d k : ℕ} {s C M b ε η : ℝ}

/-- At the endpoint s = d, a collapsing sequence would yield a measure on
one time slice. At a spatial density point a further limit fills this slice,
so the product obstruction applies in spatial dimension k+2. -/
theorem spread_of_separated (hj : Inputs.ProductLimit (par : Diff d))
    (hk : k < d) (heq : s = (k:ℝ)+2) (hsd : (d:ℝ) ≤ s) (C : ℝ) (hη : 0 < η) :
    ∃ b : ℝ, 0 < b ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      SeparatedProducts μ s C k η → Spread μ b := by
  rcases hsd.eq_or_lt with he|hlt
  · rw [← he] at heq ⊢
    have hs : 0 < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
    apply spread_of_no_slice hs C k η
    rintro ⟨ν,hν,h0,hd,hsep,hsl⟩
    obtain ⟨σ,hres,hσ,hdiam,hfull⟩ := hν.exists_full_slice_limit (by omega) hd h0 hsl
    have hz : 0 ∈ σ.support := by rw [hfull]; exact rfl
    have hp : σ.support = {q | q.1 ∈ (⊤ : Submodule ℝ (Space d)) ∧ q.2 ∈ ({0} : Set ℝ)} := by
      simp [hfull]
    have hr := separated_product_dimension hj hs hσ hz hdiam hp hη heq (hres.separation hs hsep).2
    simp [Space] at hr
    omega
  · obtain ⟨b,hb,h⟩ := spread_of_spatial_dimension hlt C
    exact ⟨b,hb,fun μ hμ _ => h μ hμ⟩

/-- Compactness for any subsidiary condition preserved under normalization
and global weak limits of the normalized regular measures. -/
theorem uniform_heat_flat (hs : 0 < s) (hM : 0 < M) (P : Measure (Point d) → Prop)
    (hnorm : ∀ μ, ADR par s C μ → P μ → ∀ x r, 0 < r → P (normalizeMeasure par s μ x r))
    (hpass : ∀ (ρ : ℕ → Measure (Point d)) (ν : Measure (Point d)), (∀ i, ADR par s C (ρ i)) →
      ADR par s C ν → Inputs.WeakOn ρ ν univ → (∀ i, 0 ∈ (ρ i).support) →
      (∀ i, P (ρ i)) → P ν)
    (hdesc : ∀ μ, ADR par s C μ → 0 ∈ μ.support → Annular par μ (evenHeat s) M →
      P μ → ∀ ε : ℝ, 0 < ε → InsideFlat μ k ε) :
    ∃ c : ℝ → ℝ, (∀ ε : ℝ, 0 < ε → 0 < c ε) ∧ ∀ μ, ADR par s C μ → Annular par μ (evenHeat s) M → P μ → Flat μ k c := by
  let W := fun μ : Measure (Point d) => Annular par μ (evenHeat s) M ∧ P μ
  have hlim (ρ : ℕ → Measure (Point d)) (hρ : ∀ i, ADR par s C (ρ i))
      (hp : ∀ i, W (ρ i)) (hz : ∀ i, 0 ∈ (ρ i).support) (hd : ∀ i, Below par (ρ i) 1) :
      ∃ (φ : ℕ → ℕ) (ν : Measure (Point d)), StrictMono φ ∧ ν.Regular ∧
        Inputs.WeakOn (ρ ∘ φ) ν univ ∧ ∀ ε : ℝ, 0 < ε → InsideFlat ν k ε := by
    obtain ⟨ν,φ,_,hφ,hν,hw,_⟩ := weak_global_subsequence
      (fun j => (hρ j).regular) hz (mass_compact_uniform hs hρ)
    have ha : ∀ i, ADR par s C ((ρ ∘ φ) i) := fun i => hρ (φ i)
    have hzero : ∀ i, 0 ∈ ((ρ ∘ φ) i).support := fun i => hz (φ i)
    obtain ⟨hreg,hn⟩ := normalized_limit_adr hs ha hzero (fun i => hd (φ i)) hν hw
    have hheat := global_annular_of_weak (EvenLimit.heat_extension hs) hM.le
      (fun i => (ha i).regular) hzero hν (mass_compact_uniform hs ha) hw
      (fun i => (hp (φ i)).1)
    exact ⟨φ,ν,hφ,hν,hw,hdesc ν hreg hn hheat
      (hpass _ _ ha hreg hw hzero fun i => (hp (φ i)).2)⟩
  have hn (μ : Measure (Point d)) (hμ : ADR par s C μ) (hp : W μ) (p : Point d)
      (_ : p ∈ μ.support) (R : ℝ) (hr : 0 < R) (_ : Below par μ R) :
      W (normalizeMeasure par s μ p R) :=
    ⟨hp.1.rescale_evenHeat_par hr p
      (par_homogeneous.normalizeHomeomorph par_invertibleTranslations p hr).measurableEmbedding,
      hnorm μ hμ hp.2 _ _ hr⟩
  obtain ⟨c,hpos,hc⟩ := uniform_flat_of_compactness W hlim hn
  exact ⟨c,hpos,fun μ hμ hheat hp => hc μ hμ ⟨hheat,hp⟩⟩

/-- Proposition 4.1(a), uniform estimates at the dimension provided by
scalar_dimension. The annular hypotheses may use any common positive upper bound. -/
theorem scalar_flat (hh : Inputs.HLYY11i (groupDiff d)) (hj : Inputs.ProductLimit (par : Diff d))
    (hk : k < d) (he : s = (k:ℝ)+2) (hM : 0 < M) (hC : 0 < C) :
    ∃ (b : ℝ) (c : ℝ → ℝ), 0 < b ∧ (∀ ε : ℝ, 0 < ε → 0 < c ε) ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      Annular par μ (evenHeat s) M → Annular par μ (scalar s) M → Spread μ b ∧ Flat μ k c := by
  have hs : 0 < s := by rw [he]; positivity
  have hs' : s < (d:ℝ)+2 := by rw [he]; gcongr
  obtain ⟨b,hb,hsp⟩ := spread_of_scalar (d := d) hs hC hM
  suffices ∃ c : ℝ → ℝ, (∀ ε : ℝ, 0 < ε → 0 < c ε) ∧ ∀ μ : Measure (Point d), ADR par s C μ → Annular par μ (evenHeat s) M →
      Annular par μ (scalar s) M → Flat μ k c by
    obtain ⟨c,hpos,hc⟩ := this
    exact ⟨b,c,hb,hpos,fun μ hμ h hq => ⟨hsp μ hμ hq,hc μ hμ h hq⟩⟩
  apply uniform_heat_flat hs hM (fun μ => Annular par μ (scalar s) M)
  · exact fun μ _ h x r hr => h.rescale_scalar_par hr x
      (par_homogeneous.normalizeHomeomorph par_invertibleTranslations x hr).measurableEmbedding
  · exact fun ρ ν ha hν hw hz => global_annular_of_weak (scalar_exterior_extension hs)
      hM.le (fun i => (ha i).regular) hz hν.regular (mass_compact_uniform hs ha) hw
  · intro μ hμ hz h hq
    obtain ⟨j,_,hj',hflat⟩ := scalar_descent hh hj (by omega) hs hs' hM hμ hz h hq
    have hjk : j = k := by exact_mod_cast (by linarith : (j:ℝ) = k)
    subst j
    exact hflat

/-- Proposition 4.1(c) including the endpoint s = d, for positive
packing threshold and positive uniform heat and packing bounds. -/
theorem hsdc_flat (hh : Inputs.HLYY11i (groupDiff d)) (hj : Inputs.ProductLimit (par : Diff d))
    (hk : k < d) (he : s = (k:ℝ)+2) (hsd : (d:ℝ) ≤ s)
    (hM : 0 < M) (hC : 0 < C) (hε : 0 < ε) (P : ℝ) (_hP : 0 < P) :
    ∃ (b : ℝ) (c : ℝ → ℝ), 0 < b ∧ (∀ ε : ℝ, 0 < ε → 0 < c ε) ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      Annular par μ (evenHeat s) M → HSDC par μ s C k ε P → Spread μ b ∧ Flat μ k c := by
  have hs : 0 < s := by rw [he]; positivity
  obtain ⟨η,hη,hgap⟩ := separated_of_hsdc hs hC hε P
  obtain ⟨b,hb,hsp⟩ := spread_of_separated hj hk he hsd C hη
  suffices ∃ c : ℝ → ℝ, (∀ ε : ℝ, 0 < ε → 0 < c ε) ∧ ∀ μ : Measure (Point d), ADR par s C μ → Annular par μ (evenHeat s) M →
      SeparatedProducts μ s C k η → Flat μ k c by
    obtain ⟨c,hpos,hc⟩ := this
    exact ⟨b,c,hb,hpos,fun μ hμ h hp => ⟨hsp μ hμ (hgap hμ hp),hc μ hμ h (hgap hμ hp)⟩⟩
  apply uniform_heat_flat hs hM (fun μ => SeparatedProducts μ s C k η)
  · exact fun _ _ h x r hr => h.normalize x hr
  · exact fun _ _ ha hν hw _ => SeparatedProducts.weak_limit hs ha hν hw
  · exact fun μ hμ hz h hp => separated_descent hh hj hk he hM hη hμ hz h hp hb (hsp μ hμ hp)

end Parabolic
