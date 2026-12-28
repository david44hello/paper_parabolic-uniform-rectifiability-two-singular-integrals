-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Lattice
public import Parabolic.DescendantScale

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Parabolic

/-- The inner ball lies in the cell up to the null complement of the support. -/
private theorem grid_inner_mass_le {d : ℕ} {μ : Measure (Point d)} {S : Set (Point d)}
    {Q R c J : ℝ} (G : Lattice μ S Q R c J) (j : ℕ) {y : Point d} (hy : y ∈ S) :
    μ (ball par (G.center j y) (c * (R / Q^j))) ≤ μ (G.cell j y) := by
  apply measure_mono_ae
  filter_upwards [Measure.support_mem_ae (μ := μ)] with z hz
  exact fun h => G.inner j y hy ⟨hz,h⟩

/-- Uniformly in the top scale and lattice, each cell has a descendant
within m levels with small beta and a fixed positive fraction of its mass. -/
theorem grid_descendant (d k : ℕ) {s C H c J Q : ℝ} {f : ℝ → ℝ}
    (hs : 0 < s) (hC : 0 < C) (hH : 0 < H) (hc : 0 < c) (hc₁ : c ≤ 1)
    (hJ : 1 ≤ J) (hQ : 2 ≤ Q) (hf : ∀ ε : ℝ, 0 < ε → 0 < f ε)
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ m : ℕ, ∃ b : ℝ, 0 < b ∧
      ∀ μ : Measure (Point d), ADR par s C μ → Flat μ k f →
      ∀ R : ℝ, 0 < R → Below par μ R →
      ∀ {S : Set (Point d)} (G : Lattice μ S Q R c J), ∀ p ∈ S, ∀ i : ℕ,
        ∃ y ∈ G.cell i p, ∃ j : ℕ, i ≤ j ∧ j ≤ i+m ∧
          G.cell j y ⊆ G.cell i p ∧
          b * μ.real (G.cell i p) ≤ μ.real (G.cell j y) ∧ G.beta k s H j y ≤ δ := by
  have hJ₀ := zero_lt_one.trans_le hJ
  have hQ₁ := one_le_two.trans hQ
  have hQ₀ := zero_lt_one.trans_le hQ₁
  obtain ⟨m,hdesc⟩ := flat_descendant_scale d k hs hC hH hc hc₁ hJ₀ hQ hf δ hδ
  obtain ⟨A,hA,hupper⟩ := par_upper_growth_all_centers d hs hC
  let D := (c / Q^m)^s / C
  have hD : 0 < D := by unfold D; positivity
  have hE : 0 < A * J^s := by positivity
  refine ⟨m,D / (A * J^s),div_pos hD hE,?_⟩
  intro μ hμ hflat R hR hd S G p hp i
  let r := R / Q^i
  have hr : 0 < r := div_pos hR (pow_pos hQ₀ i)
  have hrR : r ≤ R := div_le_self hR.le (one_le_pow₀ hQ₁)
  obtain ⟨y,hy,n,hn,_,hbeta,hmass⟩ :=
    hdesc μ hμ hflat (G.center i p) (G.center_support i hp) r hr (hd.mono hrR)
  have hyi : y ∈ G.cell i p := G.inner i p hp hy
  have hyS := G.sub i p hp hyi
  let j := i+n
  have hij : i ≤ j := Nat.le_add_right _ _
  have hscale : R / Q^j = r / Q^n := by rw [show j = i+n from rfl, pow_add, div_mul_eq_div_div]
  refine ⟨y,hyi,j,hij,Nat.add_le_add_left hn i,?_,?_,?_⟩
  · rw [← G.same i p hp y hyi]
    exact G.nest i j hij y hyS
  · have hparent : μ.real (G.cell i p) ≤ A * J^s * r^s := by
      rw [mul_assoc, ← Real.mul_rpow hJ₀.le hr.le]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity)
        ((measure_mono (G.outer i p hp)).trans (hupper μ hμ _ _ (mul_pos hJ₀ hr)))
    have hchild : D * r^s ≤ μ.real (G.cell j y) := by
      have hfin := (measure_mono (G.outer j y hyS)).trans_lt (hμ.measure_ball_lt_top _ _)
      apply (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp
      have hinner := grid_inner_mass_le G j hyS
      rw [hscale] at hinner
      exact (hmass (G.center j y) (G.center_support j hyS)).trans hinner
    refine (mul_le_mul_of_nonneg_left hparent (div_pos hD hE).le).trans ?_
    rwa [← mul_assoc, div_mul_cancel₀ _ hE.ne']
  · have hdist : gauge (par (G.center j y) y) < J * (R / Q^j) :=
      G.outer j y hyS (G.mem j y hyS)
    rw [hscale] at hdist
    rw [Lattice.beta, indicator_of_mem hyS, hscale]
    exact Real.sqrt_le_iff.mpr ⟨hδ.le,
      ENNReal.toReal_le_of_le_ofReal (sq_nonneg _) (hbeta (G.center j y) hdist.le)⟩

end Parabolic
