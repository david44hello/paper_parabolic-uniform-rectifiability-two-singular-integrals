-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.AlphaAll
public import Parabolic.AlphaIntegrate
public import Parabolic.AlphaGrid
public import Parabolic.AlphaComparison

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d k : ℕ} {s C M : ℝ}

/-- Lemma 2.1, transfer for every given lattice and ambient finite-tree
estimate, without a dependence of the scale ratio on the test aperture. -/
theorem transfer_plane_packing {Q R c J h L P : ℝ} {μ : Measure (Point d)}
    {S : Set (Point d)} (G : Lattice μ S Q R c J) (hk : k < d)
    (hs : s = (k : ℝ)+2) (hμ : ADR par s C μ) (hQ : 2 ≤ Q)
    (hR : 0 < R) (hd : Below par μ R) (hL : 1 ≤ L)
    (hpack : G.toStopGrid.PlanePacking μ (G.liftedBeta k s h) (G.ambient k s (10*L)) P) :
    ∃ D : ℝ, 0 < D ∧ G.toStopGrid.PlanePacking μ (G.beta k s h) (G.alpha k s L) (D^2*P) := by
  obtain ⟨D,hD,hcmp⟩ := alpha_comparison hk hs hμ.positive L hL
  exact ⟨D,hD,G.intrinsic_packing hk hμ hQ hR hd hD hcmp hpack⟩

/-- The lattice family supplied by the ambient theorem has the intrinsic
estimate on every finite subtree. -/
theorem intrinsic_plane_packing (hCao : Inputs.Cao31 d k) (hk : k < d)
    (hs : s = (k : ℝ)+2) (hC : 0 < C) :
    ∃ Q c J h : ℝ, 2 ≤ Q ∧ 0 < c ∧ c ≤ 1 ∧ 1 ≤ J ∧ 10 * (1 + J) < h ∧
    ∀ L : ℝ, 1 ≤ L → ∃ P : ℝ, 0 < P ∧
    ∀ μ : Measure (Point d), ADR par s C μ →
    ∀ x ∈ μ.support, ∀ r : ℝ, 0 < r → Below par μ (Q * r) →
    ∃ R : ℝ, r ≤ R ∧ R ≤ Q * r ∧ ∃ I : Finset (Set (Point d)),
      (↑I : Set (Set (Point d))).PairwiseDisjoint id ∧
      μ.support ∩ ball par x r ⊆ ⋃ S ∈ I, S ∧
      ∀ S ∈ I, (S ∩ ball par x r).Nonempty ∧
        ∃ G : Lattice μ S Q R c J,
          G.toStopGrid.PlanePacking μ (G.beta k s h) (G.alpha k s L) P := by
  exact intrinsic_packing_of_comparison hCao hk hs hC (alpha_comparison hk hs hC)

/-- Lemma 2.1, continuous estimate at every aperture and outer radius,
using the retained-scale plane fits from the proof of Cao (4.3)–(4.4). -/
theorem continuous_alpha (hc : Inputs.CaoBestOn d k (range (lifted (d := d))))
    (hk : k < d) (hs : s = (k : ℝ)+2) (hC : 0 < C) (hM : 0 < M)
    (L : ℝ) (hL : 1 ≤ L) :
    ∃ T : ℝ, 0 < T ∧ ∀ μ : Measure (Point d), ADR par s C μ → Square par μ s k M →
      ∀ p ∈ μ.support, ∀ R : ℝ, 0 < R →
      (∫⁻ q in ball par p R, ∫⁻ r in Ioo (0 : ℝ) R,
        (alphaError μ k s q r L) ^ 2 * ENNReal.ofReal (r⁻¹) ∂volume ∂μ) ≤
          ENNReal.ofReal (T * R ^ s) := by
  have hs₀ : 0 < s := by rw [hs]; positivity
  obtain ⟨A,hA,hdisc⟩ := alpha_all hc hk hs hC hM
  obtain ⟨G,hG,hg⟩ := par_upper_growth_all_centers d hs₀ hC
  obtain ⟨B,hB,hb⟩ := alphaError_uniform hk.le s hG (zero_lt_one.trans_le hL)
  obtain ⟨T,hT,hi⟩ := alpha_integrate d k hs₀ hL hA.le hB hG
  exact ⟨T,hT,fun μ hμ hsq p hp R hR => hi μ p R hR (hdisc μ hμ hsq p hp R hR)
    (fun q _ => hb μ (hg μ hμ) q) (hg μ hμ p R hR)⟩


/-- Lemma 2.1 at a prescribed enlargement. For the supplied lattice
and H, Cao's ambient tree estimate at aperture 10L is the only input
beyond regularity and the numerical hypotheses. The extra factor D
is uniform over all eligible lattices and enlargements. -/
theorem prescribed_plane_packing (hk : k < d) (hs : s = (k:ℝ)+2)
    (hC : 0 < C) (L : ℝ) (hL : 1 ≤ L) :
    ∃ D : ℝ, 0 < D ∧ ∀ Q R c J H P : ℝ,
      2 ≤ Q → 0 < R → 0 < c → c ≤ 1 → 1 ≤ J → 10*(1+J) < H → 0 < P →
      ∀ μ : Measure (Point d), ADR par s C μ → Below par μ R →
      ∀ S : Set (Point d), ∀ G : Lattice μ S Q R c J,
        G.toStopGrid.PlanePacking μ (G.liftedBeta k s H) (G.ambient k s (10*L)) P →
        G.toStopGrid.PlanePacking μ (G.beta k s H) (G.alpha k s L) (D*P) := by
  obtain ⟨D,hD,hcmp⟩ := alpha_comparison hk hs hC L hL
  exact ⟨D^2, by positivity, fun _ _ _ _ _ _ hQ hR _ _ _ _ _ _ hμ hd _ G =>
    G.intrinsic_packing hk hμ hQ hR hd hD hcmp⟩

end Parabolic
