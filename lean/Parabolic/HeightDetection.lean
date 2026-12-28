-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.FlatCompactness
public import Parabolic.FlatLimit
public import Parabolic.HeightSequence

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d k : ℕ} {s C A B b : ℝ} {δ H η : ℕ → ℝ}
  {μ : ℕ → Measure (Point d)} {v : ℕ → Point d → ℝ}

/-- Failure of both alternatives on expanding balls leads to the
impossible plane limit. The top diameter may be finite at every step. -/
theorem HeightSequence.no_approx (u : HeightSequence μ s C A B v δ H η)
    (hd : 0 < d) (hs : s = (k:ℝ)+2) (hb : 0 < b)
    (hsp : ∀ j, Spread (μ j) b) :
    ¬ ∀ j, ∃ (a : Space d) (L : Space k →ₗᵢ[ℝ] Space d) (c : ℝ),
      FlatApprox (μ j) a L c (H j) (η j) := by
  intro hf
  have hdiam (r : ℝ) (_ : 0 < r) : ∀ᶠ j in atTop, Below par (μ j) r :=
    (u.below (max 1 r) (le_max_left _ _)).mono fun _ h => h.mono (le_max_right _ _)
  obtain ⟨φ,ν,hφ,hν,hz,hw⟩ := flat_compactness u.s_pos u.C_pos u.adr u.center hdiam
  have t := hφ.tendsto_atTop
  obtain ⟨L,c,hc,rfl⟩ := flat_limit (k := k) u.C_pos (fun j => u.adr (φ j))
    (fun j => u.center (φ j)) (fun r hr => t.eventually (hdiam r hr)) hν hz hw
    (u.radii.comp t) (u.cost.comp t) (fun j => hf (φ j))
  exact (u.subsequence hφ).no_plane hd hs hb (fun j => hsp (φ j)) L hc hw

/-- With fixed regularity, spread and growth constants, a single
aperture and threshold suffice for every normalized height. -/
theorem normalized_height_detection (hd : 0 < d) (hs : s = (k:ℝ)+2)
    (hC : 0 < C) (hb : 0 < b) (hA : 0 < A) (hB : 0 < B) :
    ∃ H ε : ℝ, 1 < H ∧ 0 < ε ∧ ε ≤ 1/4 ∧
      ∀ μ : Measure (Point d), ADR par s C μ → Spread μ b → 0 ∈ μ.support →
      ∀ δ : ℝ, 0 < δ → δ ≤ ε → Below par μ (2*(δ⁻¹)^2) →
      ∀ v : Point d → ℝ, HeightBounds μ s δ A B v → PairControl μ s v H ε →
      ¬ ∃ (a : Space d) (L : Space k →ₗᵢ[ℝ] Space d) (c : ℝ), FlatApprox μ a L c H ε := by
  by_contra! hn
  let H := fun j : ℕ => (j:ℝ)+4
  let η := fun j => 1 / H j
  have hH (j) : 1 < H j := by unfold H; linarith [Nat.cast_nonneg (α:=ℝ) j]
  have hη (j) : 0 < η j := by unfold η H; positivity
  have hη1 (j) : η j ≤ 1/4 := one_div_le_one_div_of_le (by norm_num)
    (by unfold H; linarith [Nat.cast_nonneg (α:=ℝ) j])
  have hR : Tendsto H atTop atTop := tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ))
    (fun n => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have ht : Tendsto η atTop (𝓝 0) := (tendsto_const_nhds (x := (1:ℝ))).div_atTop hR
  choose m hm hsp hz δ hδ hδ' hdia v hv hp a L c hf using
    fun j => hn (H j) (η j) (hH j) (hη j) (hη1 j)
  have hlim : Tendsto δ atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun j => (hδ j).le) hδ'
  have hdiam (r : ℝ) (hr : 1 ≤ r) : ∀ᶠ j in atTop, Below par (m j) r := by
    filter_upwards [eventually_height_radius hδ hlim r] with j hj
    exact (hdia j).mono (by linarith)
  have u : HeightSequence m s C A B v δ H η :=
    ⟨by rw [hs]; positivity,hC,hA,hB,hm,hz,hdiam,hv,hδ,
      fun j => (hδ' j).trans ((hη1 j).trans (by norm_num)),hlim,hR,ht,hp⟩
  exact u.no_approx hd hs hb hsp (fun j => ⟨a j,L j,c j,hf j⟩)

end Parabolic
