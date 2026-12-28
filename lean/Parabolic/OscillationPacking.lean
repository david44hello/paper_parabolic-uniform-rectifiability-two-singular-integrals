-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Oscillation
public import Parabolic.HeatKernelBounds

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

open scoped RealInnerProductSpace Classical

variable {d : ℕ} {μ : Measure (Point d)} {s A B R L C M b : ℝ}

/-- Functions together with the proof that they give an L² input. -/
abbrev TestInput (μ : Measure (Point d)) := { g : Point d → ℝ // MemLp g 2 μ }

def energyTests (μ : Measure (Point d)) (s L : ℝ) (i : ℤ) (x : Point d) :
    Set (TestInput μ) := {g | EnergyTest μ s L i x g.val g.property}

theorem energyTests_nonempty (μ : Measure (Point d)) (s L : ℝ) (i : ℤ) (x : Point d) :
    (energyTests μ s L i x).Nonempty := by
  refine ⟨⟨0,MemLp.zero⟩,?_⟩
  simp [energyTests,EnergyTest,heatEnergy]

/-- The squared oscillation before dividing by a cell's mass. A supremum is
used throughout. The tests only need the norm, cancellation, support and
energy bounds, so a Lipschitz assumption is unnecessary here. -/
def oscillationMass (hμ : ∀ x t, 0 < t → μ (ball par x t) ≤ ENNReal.ofReal (A * t^s))
    (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (L : ℝ) (i : ℤ) (x : Point d) : ℝ≥0∞ :=
  ⨆ g ∈ energyTests μ s L i x, ENNReal.ofReal ((largeBallPair hμ T 0 (g.property.toLp g.val))^2)

/-- The oscillation square sum on every finite set of retained dyadic levels
and arbitrary separated families of centers, for one coordinate operator. -/
theorem oscillation_packing (hs : 0 < s) (hC : 0 < C) (hb : 0 < b) (hL : 1 ≤ L)
    (hA : 0 < A) (hB : 0 < B) (hM : 0 < M) (d : ℕ) :
    ∃ W : ℝ, 0 < W ∧ ∀ μ : Measure (Point d), ADR par s C μ → Spread μ b →
    ∀ (hμ : ∀ x t, 0 < t → μ (ball par x t) ≤ ENNReal.ofReal (A * t^s))
      (K : Point d → ℝ) (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ),
      Inputs.StandardKernel par s B K → Inputs.Associated par μ K T → ‖T‖ ≤ M →
    ∀ z ∈ μ.support, ∀ R : ℝ, 0 < R → ∀ (I : Finset ℤ) (J : ℤ → Finset (Point d)),
      (∀ i ∈ I, dyadicRadius i ≤ R) →
      (∀ i ∈ I, Below par μ (dyadicRadius i)) →
      (∀ i ∈ I, (↑(J i) : Set (Point d)) ⊆ μ.support ∩ closedBall par z R) →
      (∀ i ∈ I, (↑(J i) : Set (Point d)).Pairwise (fun y z => dyadicRadius i ≤ gauge (par y z))) →
      (∑ i ∈ I, ∑ x ∈ J i, oscillationMass hμ T L i x) ≤ ENNReal.ofReal (W * R^s) := by
  obtain ⟨W,hW,hw⟩ := pair_energy_bessel hs hC hb hL hA hB hM d
  refine ⟨W,hW,?_⟩
  intro μ ha hsp hμ K T hK hT hnorm z hz R hR I J hi hd hj hsep
  have : Nonempty (TestInput μ) := ⟨⟨0,MemLp.zero⟩⟩
  unfold oscillationMass
  refine sum_iSup_le_of_choices (U := energyTests μ s L)
    (f := fun _ _ (g : TestInput μ) => ENNReal.ofReal ((largeBallPair hμ T 0
      (g.property.toLp g.val))^2)) (fun _ _ _ _ => energyTests_nonempty _ _ _ _ _) ?_
  intro u hu
  have hh := ENNReal.ofReal_le_ofReal (hw μ ha hsp hμ K T hK hT hnorm z hz R hR I J
    (fun i x => (u i x).val) (fun i x => (u i x).property) hi hd hj hsep hu)
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)] at hh
  simpa only [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)] using hh


/-- Section 5, oscillation bound for time-even heat. The selected
bounded operators are associated to the actual coordinate kernels.
Centers at a level are separated by that level's length. -/
theorem heat_oscillation_packing (hs : 0 < s) (hC : 0 < C) (hb : 0 < b)
    (hL : 1 ≤ L) (hM : 0 < M) (d : ℕ) :
    ∃ A W : ℝ, 0 < A ∧ 0 < W ∧ ∀ μ : Measure (Point d), ADR par s C μ → Spread μ b →
      Annular par μ (evenHeat s) M →
      ∃ (hμ : ∀ x t, 0 < t → μ (ball par x t) ≤ ENNReal.ofReal (A * t^s))
        (T : Fin d → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ),
      (∀ l, ‖T l‖ ≤ M ∧ Inputs.Associated par μ (fun w => evenHeat s w l) (T l)) ∧
      ∀ z ∈ μ.support, ∀ R : ℝ, 0 < R → ∀ (I : Finset ℤ) (J : ℤ → Finset (Point d)),
        (∀ i ∈ I, dyadicRadius i ≤ R) →
        (∀ i ∈ I, Below par μ (dyadicRadius i)) →
        (∀ i ∈ I, (↑(J i) : Set (Point d)) ⊆ μ.support ∩ closedBall par z R) →
        (∀ i ∈ I, (↑(J i) : Set (Point d)).Pairwise (fun y z => dyadicRadius i ≤ gauge (par y z))) →
        (∑ i ∈ I, ∑ x ∈ J i, ∑ l : Fin d, oscillationMass hμ (T l) L i x) ≤
          ENNReal.ofReal (W * R^s) := by
  obtain ⟨A,hA,ha⟩ := par_homogeneous.growth_all (d := d) gauge_par_comm par_triangle hs.le hC
  obtain ⟨B,hB,hk⟩ := evenHeat_par_standard d s
  obtain ⟨W,hW,hw⟩ := oscillation_packing hs hC hb hL hA hB hM d
  refine ⟨A,((d:ℝ)+1)*W,hA,by positivity,?_⟩
  intro μ hμ hsp h
  have hex (l : Fin d) : ∃ T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, ‖T‖ ≤ M ∧
      Inputs.Associated par μ (fun w => evenHeat s w l) T :=
    (h.coord l).associated_operator hM
  choose T ht using hex
  refine ⟨ha μ hμ,T,ht,?_⟩
  intro z hz R hR I J hi hd hj hsep
  have hbound := fun l => hw μ hμ hsp (ha μ hμ) _ _ (hk l) (ht l).2 (ht l).1
    z hz R hR I J hi hd hj hsep
  calc
    _ = ∑ l : Fin d, ∑ i ∈ I, ∑ x ∈ J i, oscillationMass (ha μ hμ) (T l) L i x := by
      rw [Finset.sum_comm (s := Finset.univ) (t := I)]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ ≤ ∑ _l : Fin d, ENNReal.ofReal (W * R^s) := Finset.sum_le_sum fun l _ => hbound l
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        mul_assoc,ENNReal.ofReal_mul (by positivity : 0 ≤ (d:ℝ)+1)]
      apply mul_le_mul_of_nonneg_right _ zero_le
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right zero_le_one)

end Parabolic
