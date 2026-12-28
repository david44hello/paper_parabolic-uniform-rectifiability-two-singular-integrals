-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.GroupAlpha
public import Parabolic.GridCoefficients
public import Parabolic.EmbedBeta

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d k : ℕ} {μ : Measure (Point d)}

/-- The group and intrinsic beta squares agree at every lifted center. -/
theorem betaSq_lifted_eq (hk : k ≤ d) (μ : Measure (Point d)) (s : ℝ)
    (p : Point d) (r : ℝ) :
    betaSq (groupDiff d) (lifted μ) s k (subgroup d p) r = betaSq par μ s k p r := by
  have he : PlaneMap (groupDiff d) (linearChart (firstBlock d)) :=
    linearChart_plane (fun x y => subgroup_diff x y)
  exact betaSq_map_linearChart he hk μ s p r

namespace Lattice

variable {S : Set (Point d)} {Q R c J s L H D a ε : ℝ} (G : Lattice μ S Q R c J)

theorem ambient_adapted (k : ℕ) (s L : ℝ) :
    G.toStopGrid.Adapted (G.ambient k s L) := by
  intro i p hp q hq
  rw [ambient, ambient, indicator_of_mem (G.sub i p hp hq), indicator_of_mem hp,
    G.center_eq i p hp q hq]

theorem measurable_ambient (k : ℕ) (s L : ℝ) :
    ∀ i, Measurable (G.ambient k s L i) := by
  apply G.toStopGrid.measurable_of_adapted G.meas_top _ (G.ambient_adapted k s L)
  exact fun _ _ hp => indicator_of_notMem hp _

theorem liftedBeta_eq_beta (hk : k ≤ d) (s h : ℝ) :
    G.liftedBeta k s h = G.beta k s h := by
  funext i p
  simp only [liftedBeta, beta, betaSq_lifted_eq hk]

/-- A lower threshold for the intrinsic error transfers to the capped
ambient coefficient, even when the ambient error is infinite. -/
theorem ambient_of_alpha (hQ : 2 ≤ Q) (hR : 0 < R) (hD : 0 < D)
    (hd : Below par μ (D * R)) (hε : ε ≤ 1)
    (hcomp : ∀ x ∈ μ.support, ∀ r : ℝ, 0 < r → Below par μ (D*r) →
      ENNReal.ofReal a ≤ alphaError μ k s x r L →
      ENNReal.ofReal ε ≤ groupAlpha (lifted μ) k s (subgroup d x) r H) :
    ∀ i, ∀ p ∈ S, a ≤ G.alpha k s L i p → ε ≤ G.ambient k s H i p := by
  intro i p hp hα
  have hQ' := one_le_two.trans hQ
  have hr : 0 < R / Q^i := div_pos hR (pow_pos (zero_lt_one.trans_le hQ') _)
  have hbelow : Below par μ (D * (R / Q^i)) :=
    hd.mono (mul_le_mul_of_nonneg_left (div_le_self hR.le (one_le_pow₀ hQ')) hD.le)
  rw [alpha, indicator_of_mem hp] at hα
  have hu := hcomp _ (G.center_support i hp) _ hr hbelow
    ((ENNReal.ofReal_le_ofReal hα).trans ENNReal.ofReal_toReal_le)
  rw [ambient, indicator_of_mem hp]
  apply (ENNReal.ofReal_le_iff_le_toReal
    ((min_le_left _ _).trans_lt ENNReal.one_lt_top).ne).mp
  exact le_min ((ENNReal.ofReal_le_ofReal hε).trans_eq ENNReal.ofReal_one) hu

end Lattice
end Parabolic
