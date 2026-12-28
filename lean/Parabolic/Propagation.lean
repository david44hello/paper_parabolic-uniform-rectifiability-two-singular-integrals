-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Inputs.CaoGrid
public import Parabolic.PropagationGrid
public import Parabolic.Threshold
public import Parabolic.GroupScale
public import Parabolic.TopCover
public import Parabolic.LargeRadiusSquare

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d k : ℕ} {C Q J r R b N : ℝ} {f : ℝ → ℝ}

theorem Lattice.top_subset {μ : Measure (Point d)} {S : Set (Point d)} {c : ℝ}
    (G : Lattice μ S Q R c J) {x : Point d} (hJ : 1 ≤ J) (hR : R ≤ Q*r)
    (hint : (S ∩ ball par x r).Nonempty) :
    S ⊆ ball par x ((1+2*J*Q)*r) := by
  obtain ⟨p,hp,hpx⟩ := hint
  intro q hq
  have hdist (z : Point d) (hz : z ∈ S) : gauge (par (G.center 0 p) z) < J*R := by
    simpa only [pow_zero,div_one] using
      (show gauge (par (G.center 0 p) z) < J*(R/Q^0) from
        G.outer 0 p hp (by rwa [G.root p hp]))
  refine (par_triangle x p q).trans_lt (add_lt_add_of_lt_of_le hpx (par_triangle p (G.center 0 p) q)
    |>.trans_le ?_)
  rw [gauge_par_comm p]
  linarith only [hdist p hp,hdist q hq,mul_le_mul_of_nonneg_left hR (zero_le_one.trans hJ)]

/-- Theorem 5.1. The group-plane estimate is a typed input and is used
only on the lifted measures. All constants in the conclusion are uniform
over the original parabolic measures satisfying the fixed data. -/
theorem propagation (hCao : Inputs.Cao31 d k) (hkd : k < d) (hC : 0 < C)
    (hb : 0 < b) (hN : 0 < N) (hf : ∀ ε : ℝ, 0 < ε → 0 < f ε) :
    let s := (k:ℝ)+2
    ∃ K : ℝ, 0 < K ∧ ∀ μ : Measure (Point d), ADR par s C μ → Spread μ b →
      Flat μ k f → Annular par μ (evenHeat s) N → Square par μ s k K := by
  intro s
  have hs : 0 < s := by unfold s; positivity
  obtain ⟨Q,c,J,h,hQ,hc,hc',hJ,hh,hgrid⟩ := hCao (by omega) hkd C hC
  have hh' : 2*J ≤ h := by linarith
  obtain ⟨L,a,hL,ha,hprop⟩ := propagation_grid hkd hC hb hN hQ hc hc' hJ hh' hf
  obtain ⟨D,ε,hD,he,he',hcomp⟩ := ambient_threshold d (rfl : s = (k:ℝ)+2) hC
    (one_pos.trans hL) ha
  obtain ⟨P,hP,hcover⟩ := hgrid D hD.le
  obtain ⟨B,hB,happly⟩ := hprop P ε hP he
  obtain ⟨A,hA,hupper⟩ := par_upper_growth_all_centers d hs hC
  have hq := zero_lt_two.trans_le hQ
  have hj := one_pos.trans_le hJ
  have hh0 : 0 < h := by linarith
  have hd := one_pos.trans hD
  let T := max D h * Q
  have hT : 0 < T := by unfold T; positivity
  have hW : 0 < B*A*(1+2*J*Q)^s := by positivity
  obtain ⟨K,hK,hsq⟩ := large_radius_square hkd.le hs hC hT hW
  refine ⟨K,hK,?_⟩
  intro μ hμ hsp hflat hop
  apply hsq μ hμ
  intro x hx r hr hdia
  have ht : max D h * (Q*r) = T*r := (mul_assoc _ _ _).symm
  have hd₁ : Below par μ (Q*r) := hdia.mono
    ((le_mul_of_one_le_left (mul_pos hq hr).le (hD.le.trans (le_max_left _ _))).trans_eq ht)
  obtain ⟨R,hlo,hhi,I,hdis,hcov,hcells⟩ :=
    hcover μ hμ.lifted x hx r hr ((below_lifted μ _).mpr hd₁)
  have hR := hr.trans_le hlo
  have htop : Below par μ (max D h * R) :=
    hdia.mono ((mul_le_mul_of_nonneg_left hhi (le_max_of_le_left hd.le)).trans_eq ht)
  have hbelow := htop.mono (mul_le_mul_of_nonneg_right (le_max_right _ _) hR.le)
  have hlarge := htop.mono (mul_le_mul_of_nonneg_right (le_max_left _ _) hR.le)
  refine top_cover hs hA hB (by positivity : 0 < 1+2*J*Q) (hupper μ hμ) x hr hlo I ?_
    hdis ?_ hcov ?_
  · intro S hS
    obtain ⟨G,_⟩ := (hcells S hS).2
    exact G.meas_top
  · intro S hS
    obtain ⟨hint,G,_⟩ := hcells S hS
    exact G.top_subset hJ hhi hint
  · intro S hS
    obtain ⟨_,G,hpack⟩ := hcells S hS
    rw [G.liftedBeta_eq_beta hkd.le] at hpack
    refine happly μ hμ hsp hflat hop R hR hbelow S G (G.ambient k s D)
      (G.ambient_adapted _ _ _) (G.measurable_ambient _ _ _) ?_ hpack
    refine G.ambient_of_alpha hQ hR hd hlarge he' ?_
    intro y hy t ht hb hα
    exact (hcomp μ hμ y hy t ht hb hα).trans (ambientAlpha_le_groupAlpha μ k y ht D rfl)

end Parabolic
