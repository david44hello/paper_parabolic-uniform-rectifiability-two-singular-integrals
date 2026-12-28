-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.GridCenters
public import Parabolic.GridCoefficients
public import Parabolic.NetBudget
public import Parabolic.TreeBounds

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Parabolic
namespace Lattice

variable {d : ℕ} {μ : Measure (Point d)} {S : Set (Point d)}
  {Q R c J s C A W : ℝ} (G : Lattice μ S Q R c J)

/-- On one descendant level, integrating over the whole ancestor cancels
the cell mass in the squared coefficient. The same centers bound the
integral over any part of the ancestor. -/
private theorem theta_level_bound (hμ : ADR par s C μ)
    (hQ : 2 ≤ Q) (hR : 0 < R) (hc : 0 < c) (hc' : c ≤ 1) (hd : Below par μ R)
    (hu : ∀ x r, 0 < r → μ (ball par x r) ≤ ENNReal.ofReal (A*r^s))
    (T : Fin d → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (L : ℝ)
    {x : Point d} (hx : x ∈ S) (i t : ℕ) :
    ∃ P : Finset (Point d),
      (↑P : Set (Point d)) ⊆ μ.support ∩ closedBall par (G.center i x) (J * (R/Q^i)) ∧
      (↑P : Set (Point d)).Pairwise (fun y z => c * (R/Q^i/Q^t) ≤ gauge (par y z)) ∧
      ∀ U ⊆ G.cell i x,
        ENNReal.ofReal (∫ p in U, (G.theta hu T L (i+t) p)^2 ∂μ) ≤
          ∑ y ∈ P, thetaMass hu T L (R/Q^i/Q^t) y := by
  obtain ⟨P,hcell,hsub,hcenter,hsep,hsum⟩ := G.exists_center_reps hμ i t hx
  have hscale : R/Q^(i+t) = R/Q^i/Q^t := by rw [pow_add, div_mul_eq_div_div]
  rw [← hscale]
  refine ⟨P,hsub,hsep,?_⟩
  intro U hU
  have ha := G.theta_adapted hu T L
  obtain ⟨hi,he⟩ := hsum (fun p => (G.theta hu T L (i+t) p)^2)
    (fun p hp q hq => congrArg (fun z : ℝ => z^2) (ha (i+t) p (G.sub i x hx hp) q hq))
  refine (ENNReal.ofReal_le_ofReal (setIntegral_mono_set hi
    (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hU))).trans ?_
  rw [he, ENNReal.ofReal_sum_of_nonneg (fun _ _ => mul_nonneg measureReal_nonneg (sq_nonneg _))]
  refine Finset.sum_le_sum fun y hy => ?_
  have hyS := G.sub i x hx (hcell hy)
  have hpos := G.cell_mass_pos hμ hQ hR hc hc' hd (i+t) hyS
  rw [theta, indicator_of_mem hyS, hcenter y hy,
    Real.sq_sqrt (div_nonneg ENNReal.toReal_nonneg hpos.le), mul_div_cancel₀ _ hpos.ne']
  exact ENNReal.ofReal_toReal_le

/-- The separated-center budget controls the squared theta coefficients
on every finite subtree, with the loss determined by the outer and inner
radii of the ancestor cell. -/
theorem testPacking_theta (hμ : ADR par s C μ)
    (hQ : 2 ≤ Q) (hR : 0 < R) (hc : 0 < c) (hc' : c ≤ 1) (hJ : 1 ≤ J)
    (hd : Below par μ R)
    (hu : ∀ x r, 0 < r → μ (ball par x r) ≤ ENNReal.ofReal (A*r^s))
    (T : Fin d → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (L : ℝ)
    (hW : 0 < W) (hn : NetBudget μ s Q c W (thetaMass hu T L)) :
    G.toStopGrid.TestPacking μ (G.theta hu T L) (W*J^s*C/c^s) := by
  intro x hx i n D htree
  let r := R / Q^i
  have hC := hμ.positive
  have hQ' : 1 ≤ Q := by linarith
  have hJ' := zero_lt_one.trans_le hJ
  have hr : 0 < r := div_pos hR (pow_pos (zero_lt_one.trans_le hQ') i)
  have hle : r ≤ R := div_le_self hR.le (one_le_pow₀ hQ')
  choose P hsub hsep hlevel using G.theta_level_bound hμ hQ hR hc hc' hd hu T L hx i
  have hnet := hn (G.center i x) (G.center_support i hx) (J*r) (mul_pos hJ' hr)
    r hr (le_mul_of_one_le_left hr.le hJ) (hd.mono hle) n P
    (fun t _ => hsub t) (fun t _ => hsep t)
  have htotal : StopGrid.cost μ (G.theta hu T L) D i n ≤ W * (J*r)^s := by
    apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    rw [StopGrid.cost, ENNReal.ofReal_sum_of_nonneg
      (fun _ _ => integral_nonneg fun _ => sq_nonneg _)]
    exact (Finset.sum_le_sum fun t ht =>
      hlevel t (D t) (htree.1 t (Finset.mem_range.mp ht)).2.1).trans hnet
  refine htotal.trans ?_
  calc
    _ = W*J^s*C/c^s * ((c^s/C)*r^s) := by
      rw [Real.mul_rpow hJ'.le hr.le]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (G.cell_mass_lower hμ hQ hR hc hc' hd i hx)
      (by positivity)

end Lattice
end Parabolic
