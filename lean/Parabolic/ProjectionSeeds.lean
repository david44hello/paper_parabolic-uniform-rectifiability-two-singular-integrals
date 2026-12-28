-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.SeedDescent
public import Parabolic.TimeFullDim
public import Parabolic.TimeSpread
public import Parabolic.UniformFlat

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic
variable {d k : ℕ} {s C M b ε : ℝ} {μ ν : Measure (Point d)}

/-- Pull back from a moving sequence of centers. The centers stay in
the inner quarter ball while the physical scales tend to zero. -/
theorem flat_from_moving_scales {p : ℕ → Point d} {t : ℕ → ℝ}
    (hμ : ADR par s C μ) (hν : ν.Regular) (hp : ∀ j, p j ∈ μ.support ∩ ball par 0 (1/4))
    (ht : ∀ j, 0 < t j) (ht0 : Tendsto t atTop (𝓝 0))
    (hw : Inputs.WeakOn (fun i => normalizeMeasure par s μ (p i) (t i)) ν univ)
    (hf : HasFlat ν k ε) :
    ∃ z ∈ μ.support, ∃ r : ℝ, 0 < r ∧ gauge (par 0 z) + 2*r < 1 ∧
      ∃ (a : Space d) (V : Submodule ℝ (Space d)), Module.finrank ℝ V = k ∧
      ∃ e : ℝ, e < ε*r ∧ ∀ q ∈ μ.support ∩ closedBall par z r, spatialDistance a V q ≤ e := by
  obtain ⟨y,hy,r,hr,a,V,hk,e,he,hflat⟩ := hf
  obtain ⟨x,hx,hl,e',_,he',hf'⟩ := weakOn_flat_witness
    (fun i => hμ.normalize par_homogeneous (p i) (ht i)) (hμ.diameters_grow p ht ht0)
    hν hw hy he hflat
  have ht' : Tendsto (fun i => t i * (gauge (x i) + 2*r)) atTop (𝓝 0) := by
    simpa using ht0.mul (((continuous_gauge.tendsto y).comp hl).add_const (2*r))
  obtain ⟨i,hf'',hi⟩ := (hf'.and (ht'.eventually_lt_const (by norm_num : (0:ℝ) < 1/2))).exists
  obtain ⟨hz,hbound⟩ := pull_flat_witness (ht i) (hx i) hf''
  let z := denormalizeMap par (p i) (t i) (x i)
  refine ⟨z,hz,t i*r,mul_pos (ht i) hr,?_,_,V,hk,t i*e',?_,hbound⟩
  · have hdist : gauge (par (p i) z) = t i * gauge (x i) := by
      rw [gauge_par_comm]
      have he : par z (p i) = scale (t i) (x i) := by simp [z,par,denormalizeMap]
      rw [he,gauge_scale (ht i)]
    have h₀ : gauge (par 0 (p i)) < 1/4 := (hp i).2
    linarith [par_triangle 0 (p i) z]
  · rw [mul_left_comm ε]
    exact mul_lt_mul_of_pos_left he' (ht i)

/-- The projection branch of the descent. Integrality and an interior
flat witness follow at the same dimension for every positive tolerance. -/
theorem projection_descent (hh : Inputs.HLYY11i (groupDiff d)) (hd : 0 < d)
    (hs : 0 < s) (hs' : s < (d:ℝ)+2) (hM : 0 < M)
    (hμ : ADR par s C μ) (hz : 0 ∈ μ.support) (h : Annular par μ (evenHeat s) M)
    (hb : 0 < b) (hproj : Projection μ b) :
    ∃ k : ℕ, k < d ∧ s = (k:ℝ)+2 ∧ ∀ ε : ℝ, 0 < ε →
      ∃ z ∈ μ.support, ∃ r : ℝ, 0 < r ∧ gauge (par 0 z) + 2*r < 1 ∧
        ∃ (a : Space d) (V : Submodule ℝ (Space d)), Module.finrank ℝ V = k ∧
        ∃ e : ℝ, e < ε*r ∧ ∀ q ∈ μ.support ∩ closedBall par z r, spatialDistance a V q ≤ e := by
  obtain ⟨p,t,ν,σ,V,T,hp,ht,ht0,hw,hν,_,hchain,_,hσ,hzero,hbelow,_,he⟩ :=
    heat_product_support hh hd hs hM hμ hz h (by positivity) (spread_of_projection hb hproj)
  have hπ := weakOn_projection_global
    (fun i => hμ.normalize par_homogeneous (p i) (ht i)) (hμ.diameters_grow p ht ht0)
    hν.regular hw (fun i => hproj.normalize s (p i) (ht i))
  have heq := dimension_eq_of_product_support hσ hzero hbelow (V := V) rfl he hb
    (hchain.projection hs hν hπ)
  refine ⟨Module.finrank ℝ V,?_,heq,?_⟩
  · exact_mod_cast (by linarith : (Module.finrank ℝ V : ℝ) < d)
  intro ε hε
  have hf : HasFlat σ (Module.finrank ℝ V) ε := by
    apply HasFlat.of_plane (V := V) (a := 0) hzero rfl _ hε
    intro q hq
    rw [he] at hq
    rw [sub_zero]
    exact hq.1
  exact flat_from_moving_scales hμ hν.regular hp ht ht0 hw (hchain.flat hs hν hf)


theorem projection_dimension (hh : Inputs.HLYY11i (groupDiff d)) (hd : 0 < d)
    (hs : 0 < s) (hs' : s < (d:ℝ)+2) (hM : 0 < M)
    (hμ : ADR par s C μ) (h : Annular par μ (evenHeat s) M)
    (hb : 0 < b) (hproj : Projection μ b) :
    ∃ k : ℕ, k < d ∧ s = (k:ℝ)+2 := by
  obtain ⟨p,hp,_⟩ := hμ.diameter
  have hn := hμ.normalize par_homogeneous p zero_lt_one
  have hz := par_homogeneous.zero_mem_support_normalizeMeasure zero_lt_one s hp
  have ha := h.rescale_evenHeat_par zero_lt_one p
    (par_homogeneous.normalizeHomeomorph par_invertibleTranslations p zero_lt_one).measurableEmbedding
  obtain ⟨k,hk,he,_⟩ := projection_descent hh hd hs hs' hM hn hz ha hb
    (hproj.normalize s p zero_lt_one)
  exact ⟨k,hk,he⟩

/-- Proposition 4.1(b), with a common choice of flatness constants over
the entire family at fixed dimension and prescribed numerical bounds. -/
theorem projection_flat (hh : Inputs.HLYY11i (groupDiff d)) (hk : k < d)
    (he : s = (k:ℝ)+2) (hM : 0 < M) (hb : 0 < b) (C : ℝ) (_hC : 0 < C) :
    ∃ c : ℝ → ℝ, (∀ ε : ℝ, 0 < ε → 0 < c ε) ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      Annular par μ (evenHeat s) M → Projection μ b → Spread μ (b/16) ∧ Flat μ k c := by
  have hs : 0 < s := by rw [he]; positivity
  have hs' : s < (d:ℝ)+2 := by rw [he]; gcongr
  let P := fun μ : Measure (Point d) => Annular par μ (evenHeat s) M ∧ Projection μ b
  have hlim (ρ : ℕ → Measure (Point d)) (hρ : ∀ i, ADR par s C (ρ i))
      (hp : ∀ i, P (ρ i)) (hz : ∀ i, 0 ∈ (ρ i).support) (hd : ∀ i, Below par (ρ i) 1) :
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
    have hπ := projection_limit (fun i => (hp (φ i)).2)
      (weakOn_support_approx_global ha hν hw) (weakOn_support_limit_below_one ha hdiam hν hw)
    obtain ⟨j,_,hj,hwit⟩ := projection_descent hh (by omega) hs hs' hM hreg hn hheat hb hπ
    have hjk : j = k := by exact_mod_cast (by linarith : (j:ℝ) = k)
    subst j
    exact ⟨φ,ν,hφ,hν,hw,hwit⟩
  have hn (μ : Measure (Point d)) (_ : ADR par s C μ) (hp : P μ) (p : Point d)
      (_ : p ∈ μ.support) (R : ℝ) (hr : 0 < R) (_ : Below par μ R) :
      P (normalizeMeasure par s μ p R) :=
    ⟨hp.1.rescale_evenHeat_par hr p
      (par_homogeneous.normalizeHomeomorph par_invertibleTranslations p hr).measurableEmbedding,
      hp.2.normalize s p hr⟩
  obtain ⟨c,hpos,hc⟩ := uniform_flat_of_compactness P hlim hn
  exact ⟨c,hpos,fun μ hμ hheat hπ => ⟨spread_of_projection hb hπ,hc μ hμ ⟨hheat,hπ⟩⟩⟩

end Parabolic
