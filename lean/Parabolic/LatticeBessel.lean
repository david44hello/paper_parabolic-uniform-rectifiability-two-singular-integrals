-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OscillationPacking

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

open scoped RealInnerProductSpace Classical
variable {d : ℕ} {μ : Measure (Point d)} {s C A b L M c r : ℝ}

/-- Energy test on an arbitrary length. The bound on each nonnegative
summand of the test norm follows from the unit bound on their sum. -/
def ballTests (μ : Measure (Point d)) (s L r : ℝ) (x : Point d) : Set (TestInput μ) :=
  {g | Function.support g.val ⊆ ball par x (L * r) ∧ (∫ p, g.val p ∂μ) = 0 ∧
    ‖g.property.toLp g.val‖ ≤ 1 ∧ heatEnergy μ s univ g.val ≤ ENNReal.ofReal r⁻¹}

def ballOscillation (hμ : ∀ x t, 0 < t → μ (ball par x t) ≤ ENNReal.ofReal (A * t^s))
    (T : Fin d → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (L r : ℝ) (x : Point d) : ℝ≥0∞ :=
  ⨆ g ∈ ballTests μ s L r x, ∑ l : Fin d,
    ENNReal.ofReal ((largeBallPair hμ (T l) 0 (g.property.toLp g.val))^2)

/-- Round down to a dyadic length comparable to the separation.
Only one original level can round to any one dyadic length. -/
theorem lattice_rounding (hc : 0 < c) (r : ℤ → ℝ) (hr : ∀ i, 0 < r i)
    (hgap : ∀ i j, i < j → 2 * r j ≤ r i) :
    ∃ m : ℤ → ℤ, Function.Injective m ∧
      ∀ i, dyadicRadius (m i) ≤ c * r i ∧ c * r i < 2 * dyadicRadius (m i) := by
  have hex (i : ℤ) :
      ∃ m, dyadicRadius m ≤ c * r i ∧ c * r i < 2 * dyadicRadius m := by
    obtain ⟨m,hm,hu⟩ := exists_mem_Ico_zpow (mul_pos hc (hr i)) (by norm_num : (1:ℝ) < 2)
    refine ⟨-m,?_⟩
    rw [dyadicRadius, neg_neg]
    rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0),zpow_one,mul_comm _ (2:ℝ)] at hu
    exact ⟨hm,hu⟩
  choose m hm using hex
  refine ⟨m,?_,hm⟩
  have hne (i j) (hij : i < j) : m i ≠ m j := by
    intro heq
    have hi := (hm i).2
    rw [heq] at hi
    linarith only [hi,(hm j).1,mul_le_mul_of_nonneg_left (hgap i j hij) hc.le]
  intro i j he
  exact le_antisymm (le_of_not_gt fun h => hne _ _ h he.symm) (le_of_not_gt fun h => hne _ _ h he)

theorem ballOscillation_le (hμ : ∀ x t, 0 < t → μ (ball par x t) ≤ ENNReal.ofReal (A * t^s))
    (T : Fin d → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (x : Point d) {i : ℤ}
    (hc : 0 < c) (hc' : c ≤ 1) (hr : 0 < r) (hL : 1 ≤ L)
    (hi : dyadicRadius i ≤ c * r) (hi' : c * r < 2 * dyadicRadius i) :
    ballOscillation hμ T L r x ≤ ∑ l : Fin d, oscillationMass hμ (T l) (2*L/c) i x := by
  have hsmall := hi.trans (mul_le_of_le_one_left hr.le hc')
  have hlarge : L * r ≤ 2 * L / c * dyadicRadius i := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    linarith only [mul_le_mul_of_nonneg_left hi'.le (zero_le_one.trans hL)]
  refine iSup_le fun g => iSup_le fun hg => ?_
  have hmem : g ∈ energyTests μ s (2 * L / c) i x :=
    ⟨fun y hy => lt_of_lt_of_le (hg.1 hy) hlarge,hg.2.1,hg.2.2.1,
      hg.2.2.2.trans (ENNReal.ofReal_le_ofReal (by
        simpa only [one_div] using one_div_le_one_div_of_le (Retained.radius_pos i) hsmall))⟩
  exact Finset.sum_le_sum fun l _ => le_iSup_of_le g (le_iSup_of_le hmem le_rfl)


/-- The Section 5 Bessel bound on arbitrary separated generations of
lengths decreasing by a factor of at least two. The square of each
vector pairing is summed before taking the independent suprema. -/
theorem lattice_heat_bessel (hs : 0 < s) (hC : 0 < C) (hb : 0 < b)
    (hL : 1 ≤ L) (hc : 0 < c) (hc' : c ≤ 1) (hM : 0 < M) (d : ℕ) :
    ∃ A W : ℝ, 0 < A ∧ 0 < W ∧ ∀ μ : Measure (Point d), ADR par s C μ → Spread μ b →
      Annular par μ (evenHeat s) M →
      ∃ (hμ : ∀ x t, 0 < t → μ (ball par x t) ≤ ENNReal.ofReal (A * t^s))
        (T : Fin d → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ),
      (∀ l, ‖T l‖ ≤ M ∧ Inputs.Associated par μ (fun w => evenHeat s w l) (T l)) ∧
      ∀ z ∈ μ.support, ∀ R : ℝ, 0 < R → ∀ (I : Finset ℤ) (J : ℤ → Finset (Point d))
        (r : ℤ → ℝ), (∀ i, 0 < r i) → (∀ i j, i < j → 2*r j ≤ r i) →
        (∀ i ∈ I, r i ≤ R) → (∀ i ∈ I, Below par μ (r i)) →
        (∀ i ∈ I, (↑(J i) : Set (Point d)) ⊆ μ.support ∩ closedBall par z R) →
        (∀ i ∈ I, (↑(J i) : Set (Point d)).Pairwise (fun y z => c*r i ≤ gauge (par y z))) →
        (∑ i ∈ I, ∑ x ∈ J i, ballOscillation hμ T L (r i) x) ≤ ENNReal.ofReal (W * R^s) := by
  have hL' : 1 ≤ 2*L/c := (le_div_iff₀ hc).mpr (by linarith)
  obtain ⟨A,W,hA,hW,hw⟩ := heat_oscillation_packing hs hC hb hL' hM d
  refine ⟨A,W,hA,hW,?_⟩
  intro μ ha hsp hop
  obtain ⟨hμ,T,hT,h⟩ := hw μ ha hsp hop
  refine ⟨hμ,T,hT,?_⟩
  intro z hz R hR I J r hr hdec hle hd hsub hsep
  obtain ⟨m,hm,hround⟩ := lattice_rounding hc r hr hdec
  let F := Function.invFun m
  have hF : ∀ i, F (m i) = i := Function.leftInverse_invFun hm
  have hsmall (i) : dyadicRadius (m i) ≤ r i :=
    (hround i).1.trans (mul_le_of_le_one_left (hr i).le hc')
  have h₁ : ∀ n ∈ I.image m, dyadicRadius n ≤ R := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
    exact (hsmall i).trans (hle i hi)
  have h₂ : ∀ n ∈ I.image m, Below par μ (dyadicRadius n) := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
    exact (hd i hi).mono (hsmall i)
  have h₃ : ∀ n ∈ I.image m, (↑(J (F n)) : Set (Point d)) ⊆ μ.support ∩ closedBall par z R := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
    rw [hF]
    exact hsub i hi
  have h₄ : ∀ n ∈ I.image m, (↑(J (F n)) : Set (Point d)).Pairwise
      (fun y z => dyadicRadius n ≤ gauge (par y z)) := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
    rw [hF]
    exact fun _ hx _ hy hne => (hround i).1.trans (hsep i hi hx hy hne)
  have hfinal := h z hz R hR (I.image m) (fun n => J (F n)) h₁ h₂ h₃ h₄
  rw [Finset.sum_image hm.injOn] at hfinal
  simp only [hF] at hfinal
  refine le_trans ?_ hfinal
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ =>
    ballOscillation_le hμ T x hc hc' (hr i) hL (hround i).1 (hround i).2

end Parabolic
