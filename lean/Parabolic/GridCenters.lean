-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Lattice

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Parabolic
namespace Lattice

variable {d : ℕ} {μ : Measure (Point d)} {S : Set (Point d)}
  {Q R c J s C : ℝ} (G : Lattice μ S Q R c J)
  {x p q u : Point d}

/-- Every descendant center lies in its ancestor cell. -/
theorem descendant_center_mem (i t : ℕ) (hx : x ∈ S) (hu : u ∈ G.cell i x) :
    G.center (i+t) u ∈ G.cell i x := by
  have huS := G.sub i x hx hu
  rw [← G.same i x hx u hu]
  exact G.nest i (i+t) (by omega) u huS (G.center_mem (i+t) u huS)

/-- All the centers below a cell can be tested in one fixed closed ball. -/
theorem descendant_center (i t : ℕ) (hx : x ∈ S) (hu : u ∈ G.cell i x) :
    G.center (i+t) u ∈ μ.support ∩ closedBall par (G.center i x) (J * (R / Q^i)) := by
  have hdist : gauge (par (G.center i x) (G.center (i+t) u)) < J * (R / Q^i) :=
    G.outer i x hx (G.descendant_center_mem i t hx hu)
  exact ⟨G.center_support (i+t) (G.sub i x hx hu), hdist.le⟩

/-- If the second center were in the inner ball of the first cell, it
would index both cells, forcing them to coincide. -/
theorem center_separation (i : ℕ) (hp : p ∈ S) (hq : q ∈ S)
    (hne : G.cell i p ≠ G.cell i q) :
    c * (R / Q^i) ≤ gauge (par (G.center i p) (G.center i q)) := by
  apply le_of_not_gt
  intro h
  have hmem : G.center i q ∈ G.cell i p := G.inner i p hp ⟨G.center_support i hq,h⟩
  exact hne ((G.same i p hp _ hmem).symm.trans (G.same i q hq _ (G.center_mem i q hq)))

include G in
theorem top_lt_top (hμ : ADR par s C μ) : μ S < ∞ := by
  obtain ⟨y,hy⟩ := G.inhabited
  have hsub := G.outer 0 y hy
  rw [G.root y hy] at hsub
  exact (measure_mono hsub).trans_lt (hμ.measure_ball_lt_top _ _)

theorem cell_lt_top (hμ : ADR par s C μ) (i : ℕ) (hx : x ∈ S) :
    μ (G.cell i x) < ∞ :=
  (measure_mono (G.sub i x hx)).trans_lt (G.top_lt_top hμ)

/-- The inner ball has full measure on the support, so the lower ADR
bound passes to the cell with its original constant. -/
theorem cell_mass_lower (hμ : ADR par s C μ) (hQ : 2 ≤ Q) (hR : 0 < R)
    (hc : 0 < c) (hc' : c ≤ 1) (hd : Below par μ R) (i : ℕ) (hx : x ∈ S) :
    (c^s / C) * (R / Q^i)^s ≤ μ.real (G.cell i x) := by
  have hQ' : 1 ≤ Q := by linarith
  have hlen : 0 < R / Q^i := div_pos hR (pow_pos (zero_lt_one.trans_le hQ') _)
  have hle : c * (R / Q^i) ≤ R :=
    (mul_le_of_le_one_left hlen.le hc').trans
      (div_le_self hR.le (one_le_pow₀ hQ'))
  have hm : μ (ball par (G.center i x) (c * (R / Q^i))) ≤ μ (G.cell i x) := by
    apply measure_mono_ae
    filter_upwards [Measure.support_mem_ae (μ := μ)] with y hy
    exact fun h => G.inner i x hx ⟨hy,h⟩
  have hl := (hμ.real_bounds (G.center_support i hx) (mul_pos hc hlen) (hd.mono hle)).2.1
  rw [Real.mul_rpow hc.le hlen.le, mul_div_right_comm] at hl
  exact hl.trans (ENNReal.toReal_mono (G.cell_lt_top hμ i hx).ne hm)

theorem cell_mass_pos (hμ : ADR par s C μ) (hQ : 2 ≤ Q) (hR : 0 < R)
    (hc : 0 < c) (hc' : c ≤ 1) (hd : Below par μ R) (i : ℕ) (hx : x ∈ S) :
    0 < μ.real (G.cell i x) := by
  have hC := hμ.positive
  have hQ' : 0 < Q := by linarith
  exact lt_of_lt_of_le (by positivity) (G.cell_mass_lower hμ hQ hR hc hc' hd i hx)

/-- Choose the centers themselves as representatives of the descendant
cells. The same separated family computes every cellwise constant integral. -/
theorem exists_center_reps (hμ : ADR par s C μ) (i t : ℕ) (hx : x ∈ S) :
    ∃ P : Finset (Point d), (↑P : Set (Point d)) ⊆ G.cell i x ∧
      (↑P : Set (Point d)) ⊆ μ.support ∩ closedBall par (G.center i x) (J * (R / Q^i)) ∧
      (∀ y ∈ P, G.center (i+t) y = y) ∧
      (↑P : Set (Point d)).Pairwise (fun y z => c * (R / Q^(i+t)) ≤ gauge (par y z)) ∧
      ∀ F : Point d → ℝ, (∀ p ∈ G.cell i x, ∀ q ∈ G.cell (i+t) p, F q = F p) →
        IntegrableOn F (G.cell i x) μ ∧
          (∫ p in G.cell i x, F p ∂μ) = ∑ y ∈ P, μ.real (G.cell (i+t) y) * F y := by
  classical
  have hsat (y) (hy : y ∈ G.cell i x) : G.cell (i+t) y ⊆ G.cell i x := by
    rw [← G.same i x hx y hy]
    exact G.nest i (i+t) (by omega) y (G.sub i x hx hy)
  obtain ⟨A,hA,_,_,hu,hsum⟩ := G.toStopGrid.exists_integral_reps
    (G.top_lt_top hμ) (i+t) (G.sub i x hx) hsat
  let P := A.image (G.center (i+t))
  have hmem (y) (hy : y ∈ P) :
      y ∈ G.cell i x ∧ y ∈ μ.support ∩ closedBall par (G.center i x) (J * (R / Q^i)) ∧
        G.center (i+t) y = y := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hy
    have hpS := G.sub i x hx (hA hp)
    exact ⟨G.descendant_center_mem i t hx (hA hp), G.descendant_center i t hx (hA hp),
      G.center_eq (i+t) p hpS _ (G.center_mem (i+t) p hpS)⟩
  refine ⟨P,fun y hy => (hmem y hy).1,fun y hy => (hmem y hy).2.1,
    fun y hy => (hmem y hy).2.2,?_,?_⟩
  · intro y hy z hz hne
    obtain ⟨hyx,_,hcy⟩ := hmem y hy
    obtain ⟨hzx,_,hcz⟩ := hmem z hz
    have hyS := G.sub i x hx hyx
    have hzS := G.sub i x hx hzx
    have hd : G.cell (i+t) y ≠ G.cell (i+t) z := by
      intro he
      have hzy : z ∈ G.cell (i+t) y := he.symm ▸ G.mem (i+t) z hzS
      exact hne (hcy.symm.trans ((G.center_eq (i+t) y hyS z hzy).symm.trans hcz))
    simpa only [hcy,hcz] using G.center_separation (i+t) hyS hzS hd
  · intro F hF
    obtain ⟨hi,he⟩ := hsum F hF
    refine ⟨hi,he.trans ?_⟩
    have hinj : Set.InjOn (G.center (i+t)) (↑A : Set (Point d)) := by
      intro y hy z hz heq
      have h₁ := G.center_mem (i+t) y (G.sub i x hx (hA hy))
      have h₂ := G.center_mem (i+t) z (G.sub i x hx (hA hz))
      rw [← heq] at h₂
      exact (hu _ (G.descendant_center_mem i t hx (hA hy))).unique ⟨hy,h₁⟩ ⟨hz,h₂⟩
    unfold P
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hyS := G.sub i x hx (hA hy)
    have hcy := G.center_mem (i+t) y hyS
    rw [G.same (i+t) y hyS _ hcy,hF y (hA hy) _ hcy]

end Lattice
end Parabolic
