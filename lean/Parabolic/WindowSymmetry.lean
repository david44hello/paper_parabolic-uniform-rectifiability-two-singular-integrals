-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.WindowPair

@[expose] public section
open MeasureTheory Set Filter
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ : Measure (Point d)} {v g : Point d → ℝ} {a b h R : ℝ}

/-- Both differences in the symmetric window pairing. -/
def windowPairIntegrand (s : ℝ) (g v : Point d → ℝ) (a b : ℝ) (p q : Point d) : ℝ :=
  (v p - v q) * (g p - g q) * (window a b (par p q) * heat s (par p q))

/-- Antisymmetry of the windowed test converts the first moment in the
outer variable into half the pairing of the two differences. -/
theorem windowPair_symm (s : ℝ) (hμ : μ.Regular) (hv : Continuous v)
    (hg : Continuous g) (hc : HasCompactSupport g) (ha : 0 < a) (hb : 0 < b) :
    let F := windowPairIntegrand s g v a b
    Integrable (Function.uncurry F) (μ.prod μ) ∧
      windowPair μ s g v a b = (∫ z, F z.1 z.2 ∂μ.prod μ) / 2 := by
  let H := fun z : Point d × Point d =>
    (g z.1 - g z.2) * (window a b (par z.1 z.2) * heat s (par z.1 z.2))
  let J := fun z : Point d × Point d => H z * v z.1
  have hH : Continuous H := continuous_window_heat_test s ha b hg
  have hs : HasCompactSupport H := hasCompactSupport_window_heat_test s a hb hc
  have hi : Integrable J (μ.prod μ) :=
    (hH.mul (hv.comp continuous_fst)).integrable_of_hasCompactSupport hs.mul_right
  have hj : Integrable (fun z => J z.swap) (μ.prod μ) := hi.swap
  have he : Function.uncurry (windowPairIntegrand s g v a b) =
      fun z => J z + J z.swap := by
    funext z
    have hswap : H z.swap = -H z := window_heat_test_swap s a b g z.2 z.1
    change (v z.1 - v z.2) * (g z.1 - g z.2) *
      (window a b (par z.1 z.2) * heat s (par z.1 z.2)) = H z * v z.1 + H z.swap * v z.2
    rw [mul_assoc, hswap]
    change (v z.1 - v z.2) * H z = _
    ring
  have hpair : windowPair μ s g v a b = ∫ z, J z ∂μ.prod μ := by
    rw [integral_prod _ hi]
    simp only [windowPair, J, H, integral_mul_const]
  change Integrable (Function.uncurry (windowPairIntegrand s g v a b)) (μ.prod μ) ∧
    windowPair μ s g v a b =
      (∫ z, Function.uncurry (windowPairIntegrand s g v a b) z ∂μ.prod μ) / 2
  rw [he, hpair, integral_add hi hj, integral_prod_swap J]
  exact ⟨hi.add hj, by ring⟩

/-- When the support of g fits in radius h, both variables of a nonzero
pair lie in the closed ball of radius h+b. -/
theorem windowPairIntegrand_support (s a : ℝ) (v : Point d → ℝ) (hb : 0 < b)
    (hs : Function.support g ⊆ ball par 0 h) :
    Function.support (Function.uncurry (windowPairIntegrand s g v a b)) ⊆
      closedBall par 0 (h+b) ×ˢ closedBall par 0 (h+b) := by
  intro z hz
  apply tsupport_window_heat_test s a hb hs
  apply subset_tsupport
  intro hzero
  apply hz
  change (v z.1 - v z.2) * (g z.1 - g z.2) *
    (window a b (par z.1 z.2) * heat s (par z.1 z.2)) = 0
  rw [mul_assoc]
  exact mul_eq_zero.mpr (Or.inr hzero)

/-- Both integrations may be restricted to the larger open ball.
The pairing on the left still uses the full measure. -/
theorem windowPair_symm_restrict (s : ℝ) (hμ : μ.Regular) (hv : Continuous v)
    (hg : Continuous g) (ha : 0 < a) (hb : 0 < b)
    (hs : Function.support g ⊆ ball par 0 h) (hR : h+b < R) :
    let F := windowPairIntegrand s g v a b
    let ρ := μ.restrict (ball par 0 R)
    Integrable (Function.uncurry F) (ρ.prod ρ) ∧
      windowPair μ s g v a b = (∫ z, F z.1 z.2 ∂ρ.prod ρ) / 2 := by
  have hc : HasCompactSupport g := by
    apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall_par 0 h)
    exact fun q hq => (show gauge (par 0 q) < h from hs hq).le
  obtain ⟨hi,he⟩ := windowPair_symm s hμ hv hg hc ha hb
  let B := ball par (0 : Point d) R
  have hsub : closedBall par (0 : Point d) (h+b) ⊆ B :=
    fun q hq => (show gauge (par 0 q) ≤ h+b from hq).trans_lt hR
  have hout (z : Point d × Point d) (hz : z ∉ B ×ˢ B) :
      windowPairIntegrand s g v a b z.1 z.2 = 0 := by
    by_contra hn
    have hm := windowPairIntegrand_support s a v hb hs (show z ∈
      Function.support (Function.uncurry (windowPairIntegrand s g v a b)) from hn)
    exact hz ⟨hsub hm.1,hsub hm.2⟩
  dsimp only
  rw [Measure.prod_restrict]
  refine ⟨hi.integrableOn,?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  exact he

end Parabolic
