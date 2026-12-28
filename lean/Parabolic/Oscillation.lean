-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.PairTail
public import Parabolic.PairLimit
public import Parabolic.TopTest
public import Parabolic.DisjointMass
public import Parabolic.Superlevel
public import Parabolic.TestMass

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

open scoped RealInnerProductSpace Classical
open PairTail
variable {d : ℕ} {μ : Measure (Point d)} {K g : Point d → ℝ}
  {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} {s A B r R L C M b : ℝ}
  {x z : Point d} {U : Set (Point d)}

/-- Pair with the indicator of a growing ball. For mean-zero tests the
limit exists and is independent of the center, as proved below. -/
def largeBallPair (hμ : ∀ x t, 0 < t → μ (ball par x t) ≤ ENNReal.ofReal (A * t^s))
    (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (x : Point d) (f : Lp ℝ 2 μ) :=
  limUnder atTop (fun R : ℝ => ⟪T (ballIndicator hμ x R),f⟫)

theorem tendsto_largeBallPair (hs : 0 < s) (hA : 0 < A) (hB : 0 < B)
    (hμ : ∀ x t, 0 < t → μ (ball par x t) ≤ ENNReal.ofReal (A * t^s))
    (hK : Inputs.StandardKernel par s B K) (hT : Inputs.Associated par μ K T)
    (hr : 0 < r) (hg : MemLp g 2 μ) (hsub : Function.support g ⊆ ball par x r)
    (hz : (∫ p, g p ∂μ) = 0) :
    Tendsto (fun R : ℝ => ⟪T (ballIndicator hμ x R),hg.toLp g⟫) atTop
      (𝓝 (largeBallPair hμ T x (hg.toLp g))) := by
  have hpos : 0 ≤ ∫ p, |g p| ∂μ := integral_nonneg fun _ => abs_nonneg _
  apply (limUnder_of_tail (A := B*A*2^s*(1-1/2)⁻¹*r*(∫ p, |g p| ∂μ))
    (by norm_num; positivity) (mul_pos zero_lt_two hr) ?_).1
  intro R hR S hRS
  refine (pair_tail_balls hs hA hB hμ hK hT hr hR hRS hg hsub hz).trans_eq ?_
  ring

theorem largeBallPair_error (hs : 0 < s) (hA : 0 < A) (hB : 0 < B)
    (hμ : ∀ x t, 0 < t → μ (ball par x t) ≤ ENNReal.ofReal (A * t^s))
    (hK : Inputs.StandardKernel par s B K) (hT : Inputs.Associated par μ K T)
    (hr : 0 < r) (hrR : 2*r ≤ R)
    (hU : MeasurableSet U) (hu : Bornology.IsBounded U) (hball : ball par x R ⊆ U)
    (hg : MemLp g 2 μ) (hsub : Function.support g ⊆ ball par x r)
    (hz : (∫ p, g p ∂μ) = 0) :
    |largeBallPair hμ T x (hg.toLp g) -
      ⟪T (indicatorConstLp 2 hU (PairTail.finite hμ hu) (1 : ℝ)), hg.toLp g⟫| ≤
      (B * A * 2^s * (1-1/2)⁻¹) * (r/R) * (∫ p, |g p| ∂μ) := by
  apply le_of_tendsto ((tendsto_largeBallPair hs hA hB hμ hK hT hr hg hsub hz).sub_const _).abs
  obtain ⟨S,_,hS⟩ := PairTail.exists_ball hu x
  filter_upwards [eventually_ge_atTop S] with t ht
  have hst : U ⊆ ball par x t :=
    fun q hq => (show gauge (par x q) < S from hS hq).trans_le ht
  exact pair_tail_nested hs hA hB hμ hK hT hr hrR hU (ball_meas x t)
    (ball_bounded x t) hball hst hg hsub hz


/-- Both expanding-ball definitions of the pairing agree. -/
theorem largeBallPair_center (hs : 0 < s) (hA : 0 < A) (hB : 0 < B)
    (hμ : ∀ x t, 0 < t → μ (ball par x t) ≤ ENNReal.ofReal (A * t^s))
    (hK : Inputs.StandardKernel par s B K) (hT : Inputs.Associated par μ K T)
    (hr : 0 < r) (hg : MemLp g 2 μ) (hsub : Function.support g ⊆ ball par x r)
    (hz : (∫ p, g p ∂μ) = 0) :
    largeBallPair hμ T x (hg.toLp g) = largeBallPair hμ T 0 (hg.toLp g) := by
  obtain ⟨Λ,hlim,he⟩ := pair_limit hs hA hB hμ hK hT hr hg hsub hz
  have heq : largeBallPair hμ T 0 (hg.toLp g) = Λ := hlim.limUnder_eq
  rw [heq]
  have ht := tendsto_largeBallPair hs hA hB hμ hK hT hr hg hsub hz
  have hl := ((tendsto_const_nhds (x := Λ)).sub ht).abs
  have hzero : Tendsto (fun R : ℝ => (B * A * 2^s * (1-1/2)⁻¹) * (r/R) * (∫ p, |g p| ∂μ))
      atTop (𝓝 0) := by
    have hrat : Tendsto (fun R : ℝ => r / R) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := r)).div_atTop tendsto_id
    have hmul := (hrat.const_mul (B * A * 2^s * (1-1/2)⁻¹)).mul_const (∫ p, |g p| ∂μ)
    rw [mul_zero, zero_mul] at hmul
    exact hmul
  have hle := le_of_tendsto_of_tendsto hl hzero ((eventually_ge_atTop (2*r)).mono
    (fun R hR => he R hR _ (ball_meas x R) (ball_bounded x R) Subset.rfl))
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp hle)).symm

/-- Restriction to the common top ball has a square-summable error. -/
theorem largeBallPair_top_error (hs : 0 < s) (hA : 0 < A) (hB : 0 < B)
    (hμ : ∀ x t, 0 < t → μ (ball par x t) ≤ ENNReal.ofReal (A * t^s))
    (hK : Inputs.StandardKernel par s B K) (hT : Inputs.Associated par μ K T)
    (hL : 0 < L) (hR : 0 < R) (hx : x ∈ closedBall par z R) {i : ℤ}
    (hi : dyadicRadius i ≤ R) (hg : MemLp g 2 μ) (ht : EnergyTest μ s L i x g hg) :
    (largeBallPair hμ T 0 (hg.toLp g) -
      ⟪T (ballIndicator hμ z ((2*L+1)*R)),hg.toLp g⟫)^2 ≤
      ((B*A*2^s)^2 * A * L^s) * ((dyadicRadius i/R)^2 * dyadicRadius i^s) := by
  have hr := Retained.radius_pos i
  have hpos := mul_pos hL hr
  have hle : 2*(L*dyadicRadius i) ≤ 2*L*R := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hi (by positivity)
  have hball : ball par x (2*L*R) ⊆ ball par z ((2*L+1)*R) := by
    intro q hq
    apply (par_triangle z x q).trans_lt
    linarith only [show gauge (par z x) ≤ R from hx, show gauge (par x q) < 2*L*R from hq]
  have h := largeBallPair_error hs hA hB hμ hK hT hpos hle (ball_meas _ _) (ball_bounded _ _)
    hball hg ht.1 ht.2.1
  rw [largeBallPair_center hs hA hB hμ hK hT hpos hg ht.1 ht.2.1] at h
  have hmass := test_mass_bound_of_growth hA.le hpos (ball_meas x _) (hμ x _ hpos)
    hg ht.1 ht.2.2.1
  have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,mul_pow] at hsq
  refine hsq.trans ((mul_le_mul_of_nonneg_left hmass (sq_nonneg _)).trans_eq ?_)
  rw [Real.mul_rpow hL.le hr.le]
  field_simp
  ring


/-- Paired tests at dyadic, separated centers. The same bound works for
all independent choices of one energy test at each center. -/
theorem pair_energy_bessel (hs : 0 < s) (hC : 0 < C) (hb : 0 < b) (hL : 1 ≤ L)
    (hA : 0 < A) (hB : 0 < B) (hM : 0 < M) (d : ℕ) :
    ∃ W : ℝ, 0 < W ∧ ∀ μ : Measure (Point d), ADR par s C μ → Spread μ b →
    ∀ (hμ : ∀ x t, 0 < t → μ (ball par x t) ≤ ENNReal.ofReal (A * t^s))
      (K : Point d → ℝ) (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ),
      Inputs.StandardKernel par s B K → Inputs.Associated par μ K T → ‖T‖ ≤ M →
    ∀ z ∈ μ.support, ∀ R : ℝ, 0 < R → ∀ (I : Finset ℤ) (J : ℤ → Finset (Point d))
      (g : ℤ → Point d → Point d → ℝ) (hg : ∀ i x, MemLp (g i x) 2 μ),
      (∀ i ∈ I, dyadicRadius i ≤ R) →
      (∀ i ∈ I, Below par μ (dyadicRadius i)) →
      (∀ i ∈ I, (↑(J i) : Set (Point d)) ⊆ μ.support ∩ closedBall par z R) →
      (∀ i ∈ I, (↑(J i) : Set (Point d)).Pairwise (fun y z => dyadicRadius i ≤ gauge (par y z))) →
      (∀ i ∈ I, ∀ x ∈ J i, EnergyTest μ s L i x (g i x) (hg i x)) →
      (∑ i ∈ I, ∑ x ∈ J i, (largeBallPair hμ T 0 ((hg i x).toLp (g i x)))^2) ≤ W * R^s := by
  have hL' := zero_lt_one.trans_le hL
  let D := 2*L+1
  let E := (B*A*2^s)^2 * A * L^s
  have hD : 0 < D := by unfold D; positivity
  have hE : 0 < E := by unfold E; positivity
  obtain ⟨P,hP,hp⟩ := indicator_energy_bessel hs hC hb hL' hD hM d
  obtain ⟨Q,hQ,hq⟩ := disjoint_mass_dyadic (d := d) hs hC
  refine ⟨2 * (P + E * Q),by positivity,?_⟩
  intro μ ha hsp hμ K T hK hT hnorm z hz R hR I J g hg hi hd hj hsep ht
  let F := T (ballIndicator hμ z (D*R))
  let G := fun i x => (hg i x).toLp (g i x)
  have hlocal : (∑ i ∈ I, ∑ x ∈ J i, ⟪F, G i x⟫^2) ≤ P * R^s :=
    hp μ ha hsp T hnorm z hz R hR I J g hg hd hsep
      (fun i ii x hx => ⟨(hj i ii hx).1,ht i ii x hx⟩)
      (memLp_indicator_const 2 (ball_meas _ _).nullMeasurableSet 1
        (Or.inr (PairTail.finite hμ (ball_bounded _ _))))
  have hscale := hq μ ha z hz R hR I J hi hd hj hsep
  let w := fun i => (dyadicRadius i / R)^2 * dyadicRadius i^s
  calc
    _ ≤ ∑ i ∈ I, ∑ x ∈ J i, 2*(⟪F,G i x⟫^2 + E*w i) := by
      refine Finset.sum_le_sum fun i ii => Finset.sum_le_sum fun x hx => ?_
      have herr : (largeBallPair hμ T 0 (G i x) - ⟪F,G i x⟫)^2 ≤ E*w i :=
        largeBallPair_top_error hs hA hB hμ hK hT hL' hR (hj i ii hx).2 (hi i ii)
          (hg i x) (ht i ii x hx)
      change (largeBallPair hμ T 0 (G i x))^2 ≤ _
      nlinarith only [herr, sq_nonneg (largeBallPair hμ T 0 (G i x) - 2*⟪F,G i x⟫)]
    _ = 2 * ((∑ i ∈ I, ∑ x ∈ J i, ⟪F,G i x⟫^2) +
          E * (∑ i ∈ I, ∑ _x ∈ J i, w i)) := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 2 * (P * R^s + E * (Q * R^s)) := by
      exact mul_le_mul_of_nonneg_left
        (add_le_add hlocal (mul_le_mul_of_nonneg_left hscale hE.le)) zero_le_two
    _ = _ := by ring

end Parabolic
