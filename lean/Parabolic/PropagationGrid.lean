-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.GridSummation

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d k : ℕ} {C h c J Q b N : ℝ} {f : ℝ → ℝ}

/-- The propagation estimate on one lattice top. Only a threshold
comparison with the packed discrepancy is needed. The aperture and
threshold are fixed before the packing constant is chosen. -/
theorem propagation_grid (hkd : k < d) (hC : 0 < C) (hb : 0 < b) (hN : 0 < N)
    (hQ : 2 ≤ Q) (hc : 0 < c) (hc' : c ≤ 1) (hJ : 1 ≤ J) (hh : 2*J ≤ h)
    (hf : ∀ ε : ℝ, 0 < ε → 0 < f ε) :
    let s := (k:ℝ)+2
    ∃ L a : ℝ, 1 < L ∧ 0 < a ∧
      ∀ P ε : ℝ, 0 < P → 0 < ε → ∃ K : ℝ, 0 < K ∧
      ∀ μ : Measure (Point d), ADR par s C μ → Spread μ b → Flat μ k f →
      Annular par μ (evenHeat s) N →
      ∀ R : ℝ, 0 < R → Below par μ (h*R) →
      ∀ (S : Set (Point d)) (G : Lattice μ S Q R c J) (α : ℕ → Point d → ℝ),
      G.toStopGrid.Adapted α → (∀ i, Measurable (α i)) →
      (∀ i, ∀ p ∈ S, a ≤ G.alpha k s L i p → ε ≤ α i p) →
      G.toStopGrid.PlanePacking μ (G.beta k s h) α P →
      (∫⁻ p in S, (∫⁻ r in Ioo (0:ℝ) R, betaSq par μ s k p r / ENNReal.ofReal r) ∂μ) ≤
        ENNReal.ofReal K * μ S := by
  intro s
  have hs : 0 < s := by unfold s; positivity
  have hq := zero_lt_two.trans_le hQ
  have hh1 : 1 ≤ h := by linarith
  have hh0 := one_pos.trans_le hh1
  have hJ0 := one_pos.trans_le hJ
  let ρ := Q^(-1/4 : ℝ)
  have hρ : 0 < ρ := Real.rpow_pos_of_pos hq _
  have hρ' : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by norm_num)
  obtain ⟨M,hM,hsmall⟩ := stopping_large_M hρ hρ'
  obtain ⟨A,hA,hupper⟩ := par_upper_growth_all_centers d hs hC
  obtain ⟨L,a,t,τ,hL,ha,ht,hτ,hdet⟩ := height_detection hkd hC hb hM hQ hh1 hA
  obtain ⟨W,hW,hops⟩ := net_operators hs hC hb hA hc hc' hN hQ d
  refine ⟨L,a,hL,ha,?_⟩
  intro P ε hP he
  have hWL := hW L hL.le
  have hW' : 0 < W L * J^s * C / c^s := by positivity
  obtain ⟨K,hK,hgrid⟩ := grid_summation hkd.le hs hC hQ hc hc' hJ hh hf hρ hρ' hM hsmall
    he ht hτ hP hW'
  refine ⟨((h*Q)^(s+2)*Q)*K,by positivity,?_⟩
  intro μ hμ hsp hflat hop R hR hdiam S G α had hm htrans hpack
  have hu := hupper μ hμ
  obtain ⟨T,hT,hnet⟩ := hops μ hμ hsp hop hu
  have hnt := hnet L hL.le
  have htest := G.testPacking_theta hμ hQ hR hc hc' hJ
    (hdiam.mono (le_mul_of_one_le_left hR.le hh1)) hu T L hWL hnt
  have hd := G.detects hkd.le hs hμ hQ hR hc hc' hJ hh hdiam hA hu T hL hnt
    (hdet μ hμ hsp hu N hop T (fun i => (hT i).2))
  have hsum := hgrid μ hμ hflat R hR hdiam S G α (G.theta hu T L) had
    (G.theta_adapted hu T L) hm (G.measurable_theta hu T L)
    (hd.transfer htrans le_rfl) hpack htest
  exact lattice_integral hQ hR hJ (by linarith) hs hkd.le hμ G hK hsum

end Parabolic
