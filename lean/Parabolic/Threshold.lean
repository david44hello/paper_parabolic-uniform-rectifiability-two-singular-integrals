-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.LiftedLimit
public import Parabolic.IntrinsicScaleBack
public import Parabolic.IntrinsicLimit
public import Parabolic.FlatCompactness
public import Parabolic.PlaneAlpha

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d k : ℕ} {s C L a : ℝ}

/-- Qualitative threshold transfer, uniform over the class of regular
measures. Both the larger aperture and the minimum diameter are allowed
to depend on the intrinsic threshold. -/
theorem ambient_threshold (d : ℕ) (hs : s = (k:ℝ)+2) (hC : 0 < C)
    (hL : 0 < L) (ha : 0 < a) :
    ∃ D ε : ℝ, 1 < D ∧ 0 < ε ∧ ε ≤ 1 ∧
      ∀ μ : Measure (Point d), ADR par s C μ → ∀ x ∈ μ.support, ∀ r : ℝ,
      0 < r → Below par μ (D*r) → ENNReal.ofReal a ≤ alphaError μ k s x r L →
        ENNReal.ofReal ε ≤ ambientAlpha μ k s x r D := by
  subst s
  let s := (k:ℝ)+2
  have hs' : 0 < s := by unfold s; positivity
  by_contra! hnot
  let D := fun j : ℕ => (j:ℝ)+2
  let ε := fun j => 1/D j
  have hD (j) : 1 < D j := by unfold D; linarith [(Nat.cast_nonneg (α := ℝ) j)]
  have he (j) : 0 < ε j := by unfold ε D; positivity
  have he' (j) : ε j ≤ 1 := (div_le_one (one_pos.trans (hD j))).mpr (hD j).le
  have ht : Tendsto D atTop atTop := tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ))
    (fun n => le_add_of_nonneg_right (by norm_num)) tendsto_natCast_atTop_atTop
  have hε : Tendsto ε atTop (𝓝 0) := (tendsto_const_nhds (x := (1:ℝ))).div_atTop ht
  choose μ hμ x hx r hr hb hbad hsmall using
    fun j => hnot (D j) (ε j) (hD j) (he j) (he' j)
  let m := fun j => normalizeMeasure par s (μ j) (x j) (r j)
  have hm (j) : ADR par s C (m j) := (hμ j).normalize par_homogeneous _ (hr j)
  have hz (j) : 0 ∈ (m j).support :=
    par_homogeneous.zero_mem_support_normalizeMeasure (hr j) s (hx j)
  have hd (R : ℝ) : ∀ᶠ j in atTop, Below par (m j) R := by
    filter_upwards [ht.eventually (eventually_ge_atTop R)] with j hj
    apply (par_homogeneous.below_normalizeMeasure_iff (hr j) s _ _ R).mpr
    exact (hb j).mono ((mul_le_mul_of_nonneg_left hj (hr j).le).trans_eq (mul_comm _ _))
  obtain ⟨φ,ν,hφ,hν,hzν,hw⟩ := flat_compactness hs' hC hm hz (fun R _ => hd R)
  have hf (j) : ∃ (u : Space (d+d)) (U : Space k →ₗᵢ[ℝ] Space (d+d)) (c : ℝ),
      AmbientFlat (lifted (m j)) u U c (D j) (ε j) := by
    obtain ⟨u,U,c,_,hu⟩ := ambientAlpha_small (he j) (hsmall j)
    exact ⟨u,U,c,hu⟩
  have hu := hφ.tendsto_atTop
  obtain ⟨U,c,hc,rfl⟩ := lifted_limit (μ := m ∘ φ) (k := k) hs' hC
    (fun j => hm (φ j)) (fun j => hz (φ j)) (fun R => hu.eventually (hd R))
    hν hzν hw (ht.comp hu) (hε.comp hu) (fun j => hf (φ j))
  obtain ⟨j,hj⟩ := (intrinsic_limit (rfl : s = (k:ℝ)+2) hC hL (half_pos ha)
    (fun j => hm (φ j)) U hc hw).exists
  have hcmp := PlaneComparison.scale_back (hr (φ j)) hj
  have hle := (hbad (φ j)).trans (hcmp.alphaError_le (half_pos ha).le)
  exact (half_lt_self ha).not_ge ((ENNReal.ofReal_le_ofReal_iff (half_pos ha).le).mp hle)

end Parabolic
