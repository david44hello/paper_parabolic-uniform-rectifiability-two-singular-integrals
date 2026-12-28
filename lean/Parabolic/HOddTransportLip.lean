-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddTransport
public import Parabolic.OddResponse
public import Parabolic.HOddPartition
public import Parabolic.HOddTransport

@[expose] public section
open Set
noncomputable section
namespace Parabolic.Odd.Heis

theorem continuous_transport {n : ℕ} {g H : Point (n+n) → ℝ}
    (s r t : ℝ) (hH : Continuous H) (hg : Continuous g) :
    Continuous (Function.uncurry (transport s r t g H)) := by
  have hp : Continuous (fun z : Point (n+n) × Point (n+n) => (groupDiff n) z.1 z.2) :=
    continuous_uncurry_groupDiff n
  have hc : Continuous (scale (t / r) : Point (n+n) → Point (n+n)) := by
    unfold scale
    fun_prop
  exact ((continuous_dilated s r hH).comp hp).mul
    ((hg.comp continuous_fst).sub (hg.comp ((continuous_uncurry_groupDiff n).comp
        ((hc.comp hp).neg.prodMk continuous_fst.neg))))

private theorem localized_transport_change
    {s r B C u w x y a a' b b' : ℝ}
    (hr : 0 < r) (hx : |x| ≤ B) (hxy : |x - y| ≤ B / r * w)
    (ha' : |a'| ≤ C * u * (r / 2) ^ (-s))
    (hb' : |b'| ≤ C * u * r ^ (-s))
    (ha : |a - a'| ≤ C * u * (r / 2) ^ (-s - 1) * w)
    (hb : |b - b'| ≤ C * u * r ^ (-s - 1) * w) :
    |x * (a - b) - y * (a' - b')| ≤
      B * C * (3 * (2 : ℝ) ^ s + 2) * u * r ^ (-s - 1) * w := by
  have hr₂ : 0 < r / 2 := by positivity
  have he : (r / 2) ^ (-s) = r ^ (-s) * (2 : ℝ) ^ s := by
    rw [Real.div_rpow hr.le (by norm_num),
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul]
  have hsize := (abs_sub a' b').trans (add_le_add ha' hb')
  have hdiff := (abs_sub (a - a') (b - b')).trans (add_le_add ha hb)
  rw [sub_sub_sub_comm] at hdiff
  refine (NetPartition.mul_diff hx hsize hxy hdiff).trans_eq ?_
  rw [Real.rpow_sub_one hr₂.ne', Real.rpow_sub_one hr.ne', he, div_div_eq_mul_div]
  ring

/-- Localization of the difference of two successive transport scales
preserves the fine-scale gain in both Lipschitz estimates. -/
theorem localized_transport_bounds {s B : ℝ} (_hs : 0 < s) (hB : 0 < B) :
    ∃ D : ℝ, 0 < D ∧ ∀ {n : ℕ} {r t R : ℝ} {g H θ : Point (n+n) → ℝ} {U : Point (n+n)},
      0 < t → t ≤ r / 2 → r ≤ R →
      Test R B g → SmoothBlock B H → (∀ z, 4 ≤ gauge z → H z = 0) →
      Test r B θ → Function.support θ ⊆ closedBall (groupDiff n) U (2 * r) →
      let Q := fun p q => θ p *
        (transport s (r / 2) t g H p q - transport s r t g H p q)
      Continuous (Function.uncurry Q) ∧
      (∀ p q, 15 * r ≤ gauge ((groupDiff n) U p) ∨ 15 * r ≤ gauge ((groupDiff n) U q) → Q p q = 0) ∧
      (∀ p p' q, |Q p q - Q p' q| ≤ D * (t / R) * r ^ (-s - 1) * gauge ((groupDiff n) p p')) ∧
      ∀ p q q', |Q p q - Q p q'| ≤ D * (t / R) * r ^ (-s - 1) * gauge ((groupDiff n) q q') := by
  obtain ⟨C, hC, hbound⟩ := transport_bounds hB
  refine ⟨B * C * (3 * (2 : ℝ) ^ s + 2), by positivity, ?_⟩
  intro n r t R g H θ U ht htr hrR hg hH hvan hθ hsupport Q
  have hr₂ := ht.trans_le htr
  have hr : 0 < r := by linarith
  have hhalf : r / 2 ≤ r := by linarith
  obtain ⟨hf, hfp, hfq⟩ := hbound hg hH hvan s ht htr (hhalf.trans hrR)
  obtain ⟨hc, hcp, hcq⟩ := hbound hg hH hvan s ht (htr.trans hhalf) hrR
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (hθ.continuous.comp continuous_fst).mul
      ((continuous_transport s (r / 2) t hH.smooth.continuous hg.continuous).sub
        (continuous_transport s r t hH.smooth.continuous hg.continuous))
  · intro p q hfar
    unfold Q
    by_cases hp : θ p = 0
    · rw [hp, zero_mul]
    have hup : gauge ((groupDiff n) U p) ≤ 2 * r := hsupport hp
    have hdist : 4 * r ≤ gauge ((groupDiff n) p q) := by
      rcases hfar with h | h
      · linarith only [hr, hup, h]
      · linarith only [hr, hup, h, (group_triangle n) U p q]
    have hz (u : ℝ) (hu : 0 < u) (hur : u ≤ r) :
        transport s u t g H p q = 0 := by
      by_contra hn
      have hnear := transport_near hvan hu hn
      linarith only [hnear, hur, hdist]
    rw [hz (r / 2) hr₂ hhalf, hz r hr le_rfl, sub_zero, mul_zero]
  · intro p p' q
    exact localized_transport_change (s := s) (C := C) (u := t / R)
      hr (hθ.size p) (hθ.lip p p') (hf p' q) (hc p' q)
      (hfp p p' q) (hcp p p' q)
  · intro p q q'
    have hsame : |θ p - θ p| ≤ B / r * gauge ((groupDiff n) q q') := by
      rw [sub_self, abs_zero]
      exact mul_nonneg (div_nonneg hB.le hr.le) (gauge_nonneg _)
    exact localized_transport_change (s := s) (C := C) (u := t / R)
      hr (hθ.size p) hsame (hf p q') (hc p q')
      (hfq p q q') (hcq p q q')

end Parabolic.Odd.Heis
