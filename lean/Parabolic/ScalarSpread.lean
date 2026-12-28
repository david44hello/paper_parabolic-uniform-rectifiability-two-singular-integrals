-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.ScalarTest
public import Parabolic.NormTest
public import Parabolic.Triangle

@[expose] public section
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Parabolic
variable {d : ℕ}

theorem half_ball_subset {x p : Point d} {R : ℝ}
    (hp : p ∈ ball par x (R/2)) : ball par p (R/2) ⊆ ball par x R := by
  intro q hq
  exact (par_triangle x p q).trans_lt ((add_lt_add
    (show gauge (par x p) < R/2 from hp) (show gauge (par p q) < R/2 from hq)).trans_eq
    (add_halves R))

private theorem small_times {t a s : ℝ} (hs : 0 < s)
    (h : |t| < a ^ 2 / (4*(1+s))) : 16*s*t^2 ≤ a^4 := by
  have he := (lt_div_iff₀ (by positivity : 0 < 4*(1+s))).mp h
  have hb := pow_le_pow_left₀ (by positivity) he.le 2
  rw [mul_pow, sq_abs] at hb
  calc
    _ ≤ t ^ 2 * (4*(1+s))^2 := by
      rw [mul_comm]
      gcongr
      nlinarith [sq_nonneg s]
    _ ≤ a^4 := by nlinarith

private theorem cost_contradiction {M s C R L : ℝ} (hR : 0 < R) (hC : 0 < C)
    (hlt : Real.sqrt (M^2*C^2*2^s) < L)
    (h : L^2 * ((R/2)^s / C) ≤ M^2 * (C * R^s)) : False := by
  have hb : M^2*C^2*2^s < L^2 := by
    simpa [Real.sq_sqrt (show 0 ≤ M^2*C^2*2^s by positivity)] using
      (pow_lt_pow_left₀ hlt (Real.sqrt_nonneg _) (by decide : 2 ≠ 0))
  rw [Real.div_rpow hR.le (by norm_num)] at h
  have ht : 0 < (2 : ℝ) ^ s := by positivity
  have hg := Real.rpow_pos_of_pos hR s
  have h' : L^2 * R^s ≤ (M^2*C^2*2^s)*R^s := by
    field_simp at h
    linarith
  exact (mul_lt_mul_of_pos_right hb hg).not_ge h'


/-- Two-sided growth is needed only for support points in the test ball,
and only up to the radius of that ball. -/
def GrowthOn (μ : Measure (Point d)) (s C : ℝ) (x : Point d) (R : ℝ) : Prop :=
  ∀ p ∈ μ.support ∩ ball par x R, ∀ r : ℝ, 0 < r → r ≤ R →
    μ (ball par p r) ≠ ∞ ∧ r ^ s / C ≤ μ.real (ball par p r) ∧
    μ.real (ball par p r) ≤ C * r ^ s

theorem local_spread_of_scalar {s C M : ℝ} (hs : 0 < s) (hC : 0 < C) (hM : 0 < M) :
    ∃ b : ℝ, 0 < b ∧ ∀ μ : Measure (Point d), Annular par μ (scalar s) M →
      ∀ x ∈ μ.support, ∀ R : ℝ, 0 < R → GrowthOn μ s C x R →
        ∃ u ∈ μ.support ∩ ball par x R, ∃ v ∈ μ.support ∩ ball par x R,
          b * R ^ 2 ≤ |u.2 - v.2| := by
  obtain ⟨τ, hτ, hlt, hcost⟩ := exists_shell_ratio hs hC
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.sqrt (M^2*C^2*2^s) * (4*C))
  let b := (τ ^ n / 4)^2 / (4*(1+s))
  refine ⟨b, by unfold b; positivity, ?_⟩
  intro μ hQ x hx R hR hμ
  by_contra! hthin
  let a := τ ^ n * R / 4
  have ha : 0 < a := by unfold a; positivity
  have ha' : a < τ^n * (R/2) := by
    unfold a
    linarith [show 0 < τ^n * R by positivity]
  have haR : a < R := by
    have := mul_le_of_le_one_left (by positivity : 0 ≤ R/2) (pow_le_one₀ hτ.le hlt.le (n := n))
    linarith
  let B := ball par x R
  let A := ball par x (R/2)
  have half : 0 < R/2 := by positivity
  have hxB : x ∈ μ.support ∩ ball par x R := ⟨hx, by simpa [ball, par, gauge] using hR⟩
  have hhalf := hμ x hxB _ half (by linarith)
  have hfull := hμ x hxB _ hR le_rfl
  have hmB : MeasurableSet B := measurable_ball _ _
  have hmA : MeasurableSet A := measurable_ball _ _
  have hf := memLp_indicator_const 2 hmB.nullMeasurableSet (1 : ℝ) (Or.inr hfull.1)
  obtain ⟨hconv, _, hbound⟩ := hQ a R ha haR _ hf
  let L := (n : ℝ) / (4*C)
  have hL : 0 ≤ L := by unfold L; positivity
  have hlarge : ∀ᵐ p ∂μ, p ∈ A →
      L ≤ integralOn par μ (scalar s) (B.indicator fun _ => 1) (Ioo a R) p := by
    filter_upwards [Measure.support_mem_ae (μ := μ), hconv] with p hp hint
    intro hpa
    have hpb : p ∈ B := lt_trans (show gauge (par x p) < R/2 from hpa) (by linarith)
    refine scalar_test_lower hC hs hτ hlt hcost hR n ha ha'
      (fun r hr hr' => hμ p ⟨hp,hpb⟩ r hr (by linarith))
      (Filter.Eventually.of_forall fun _ h => half_ball_subset hpa h) ?_ hint
    intro q hq
    apply small_times hs
    have ht := hthin p ⟨hp,hpb⟩ q hq
    rw [show a ^ 2 / (4 * (1+s)) = b * R ^ 2 by unfold a b; ring]
    exact ht
  have ht := indicator_test μ hmA hmB hfull.1 hL hM.le hlarge hbound
  apply cost_contradiction hR hC ((lt_div_iff₀ (by positivity : 0 < 4*C)).mpr hn)
  exact (mul_le_mul_of_nonneg_left hhalf.2.1 (sq_nonneg L)).trans
    (ht.trans (mul_le_mul_of_nonneg_left hfull.2.2 (sq_nonneg M)))

/-- Proposition 4.1(a), time spread, with constants independent of the measure. -/
theorem spread_of_scalar {s C M : ℝ} (hs : 0 < s) (hC : 0 < C) (hM : 0 < M) :
    ∃ b : ℝ, 0 < b ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      Annular par μ (scalar s) M → Spread μ b := by
  obtain ⟨b,hb,h⟩ := local_spread_of_scalar (d := d) hs hC hM
  refine ⟨b,hb,?_⟩
  intro μ hμ hQ x hx R hR hD
  exact h μ hQ x hx R hR fun _ hp _ hr hr' => hμ.real_bounds hp.1 hr (hD.mono hr')

/-- The single-time obstruction of Lemma 4.2 on a local regularity patch. -/
theorem no_single_slice {μ : Measure (Point d)} {s C M R t : ℝ} {x : Point d}
    (hs : 0 < s) (hC : 0 < C) (hM : 0 < M) (hQ : Annular par μ (scalar s) M)
    (hx : x ∈ μ.support) (hR : 0 < R) (hμ : GrowthOn μ s C x R)
    (hslice : ∀ q ∈ μ.support ∩ ball par x R, q.2 = t) : False := by
  obtain ⟨b,hb,h⟩ := local_spread_of_scalar (d := d) hs hC hM
  obtain ⟨u,hu,v,hv,hle⟩ := h μ hQ x hx R hR hμ
  rw [hslice u hu, hslice v hv, sub_self, abs_zero] at hle
  exact (not_lt.mpr hle) (by positivity)

end Parabolic
