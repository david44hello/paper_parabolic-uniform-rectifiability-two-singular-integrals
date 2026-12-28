-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.CompactSelect
public import Parabolic.EnlargeTime
public import Parabolic.Net

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Parabolic

/-- A uniform estimate at radius R controls the same time slice at radius
2R, without needing 2R to be below the diameter. -/
private theorem time_double_cover (d : ℕ) :
    ∃ N : ℕ, ∀ (μ : Measure (Point d)) (p : Point d), p ∈ μ.support →
      ∀ R : ℝ, 0 < R → ∀ (O : Set ℝ) (B : ℝ), 0 ≤ B →
      (∀ x ∈ μ.support, μ (ball par x R ∩ Prod.snd ⁻¹' O) ≤ ENNReal.ofReal B) →
      μ (ball par p (2 * R) ∩ Prod.snd ⁻¹' O) ≤ ENNReal.ofReal (((N : ℝ) + 1) * B) := by
  obtain ⟨N, hnet⟩ := par_homogeneous.finite_net (d := d) gauge_par_comm
  refine ⟨N, ?_⟩
  intro μ p hp R hR O B hB h
  obtain ⟨J, _, hJ, _, hcov, hov⟩ := hnet μ.support p hp (2 * R) R (by positivity) hR
  have hcard : J.card ≤ N := by
    refine (Finset.card_le_card ?_).trans (hov p)
    intro x hx
    exact Finset.mem_filter.mpr ⟨hx, (show gauge (par p x) ≤ 2 * R from (hJ hx).2).trans
      (by linarith)⟩
  let F := fun x : Point d => ball par x R ∩ Prod.snd ⁻¹' O
  have hc : ball par p (2 * R) ∩ Prod.snd ⁻¹' O ≤ᵐ[μ] ⋃ x ∈ J, F x := by
    filter_upwards [Measure.support_mem_ae (μ := μ)] with q hq
    intro hq'
    obtain ⟨x, hx, hqx⟩ := mem_iUnion₂.mp (hcov ⟨hq,
      (show gauge (par p q) < 2 * R from hq'.1).le⟩)
    exact mem_iUnion₂.mpr ⟨x, hx, hqx, hq'.2⟩
  calc
    _ ≤ ∑ x ∈ J, μ (F x) := (measure_mono_ae hc).trans (measure_biUnion_finset_le J F)
    _ ≤ ∑ _x ∈ J, ENNReal.ofReal B := Finset.sum_le_sum fun x hx => h x (hJ hx).1
    _ = ENNReal.ofReal (J.card * B) := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    _ ≤ _ := by
      have hle : (J.card : ℝ) ≤ N := by exact_mod_cast hcard
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hB)

private theorem time_mem_of_ball {d : ℕ} {x q : Point d} {r : ℝ}
    (hq : q ∈ ball par x r) : q.2 ∈ Metric.ball x.2 (r ^ 2) := by
  rw [Metric.mem_ball, dist_comm, Real.dist_eq]
  change |(par x q).2| < r ^ 2
  have h := (four_mul_abs_snd_le_gauge_sq (par x q)).trans_lt
    (pow_lt_pow_left₀ (show gauge (par x q) < r from hq) (gauge_nonneg _) (by norm_num : 2 ≠ 0))
  linarith only [h, abs_nonneg (par x q).2]

/-- On replacing U by its enlargement O, the local smallness hypothesis
and the lower ADR bound give a multiplicative gain in mass. -/
private theorem time_local_enlargement {d : ℕ} {s C δ η R : ℝ} {μ : Measure (Point d)}
    (hμ : ADR par s C μ) (hη : 0 < η)
    (hsmall : ∀ p ∈ μ.support, ∀ r : ℝ, 0 < r → Below par μ r →
      ∀ U : Set ℝ, IsOpen U → volume U ≤ ENNReal.ofReal (δ * r ^ 2) →
        μ (ball par p r ∩ Prod.snd ⁻¹' U) ≤ ENNReal.ofReal (η * r ^ s))
    (p : Point d) (hD : Below par μ R) {U O : Set ℝ} (hU : IsOpen U) (hO : IsOpen O)
    (hscale : ∀ t ∈ U, ∃ r : ℝ, 0 < r ∧ 3 * r < R ∧ Metric.ball t (r ^ 2) ⊆ O ∧
      volume (U ∩ Metric.ball t (9 * r ^ 2)) ≤ ENNReal.ofReal (δ * (3 * r) ^ 2)) :
    μ (ball par p R ∩ Prod.snd ⁻¹' U) ≤
      ENNReal.ofReal (η * C * 3 ^ s) * μ (ball par p (2 * R) ∩ Prod.snd ⁻¹' O) := by
  have hC := hμ.positive
  have ho : IsOpen (ball par p (2 * R)) :=
    isOpen_Iio.preimage (continuous_gauge.comp (continuous_const.sub continuous_id))
  refine measure_le_of_local_triple hμ.regular (ho.inter (hO.preimage continuous_snd))
    ((measurable_ball p R).inter (hU.measurableSet.preimage measurable_snd)) ?_
  rintro x ⟨hx, hxR, hxU⟩
  obtain ⟨r, hr, hrR, hsub, hvol⟩ := hscale x.2 hxU
  refine ⟨r, hr, ?_, ?_⟩
  · intro q hq
    refine ⟨(par_triangle p x q).trans_lt ?_, hsub (time_mem_of_ball hq)⟩
    linarith only [show gauge (par p x) < R from hxR,
      show gauge (par x q) < r from hq, hr, hrR]
  · have h3 := hsmall x hx (3 * r) (by positivity) (hD.mono hrR.le)
      _ (hU.inter Metric.isOpen_ball) hvol
    have hlo := (hμ.bounds x hx r hr (hD.mono (by linarith))).1
    refine (measure_mono ?_).trans (h3.trans ?_)
    · rintro q ⟨⟨_, hqU⟩, hq⟩
      refine ⟨hq, hqU, ?_⟩
      rw [show 9 * r ^ 2 = (3 * r) ^ 2 by ring]
      exact time_mem_of_ball hq
    · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hlo zero_le)
      rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hr.le]
      congr 1
      field_simp

/-- A sufficiently small one-step estimate for open time sets iterates
to geometric decay. The threshold is uniform in δ and in the measure. -/
theorem small_cover (d : ℕ) {s C : ℝ} (_hs : 0 < s) (hC : 0 < C) :
    ∃ η : ℝ, 0 < η ∧ ∀ δ : ℝ, 0 < δ → ∃ A : ℝ, 1 < A ∧
      ∀ μ : Measure (Point d), ADR par s C μ →
      (∀ p ∈ μ.support, ∀ r : ℝ, 0 < r → Below par μ r →
        ∀ U : Set ℝ, IsOpen U → volume U ≤ ENNReal.ofReal (δ * r ^ 2) →
          μ (ball par p r ∩ Prod.snd ⁻¹' U) ≤ ENNReal.ofReal (η * r ^ s)) →
      ∀ n : ℕ, ∀ p ∈ μ.support, ∀ R : ℝ, 0 < R → Below par μ R →
        ∀ U : Set ℝ, IsOpen U → volume U ≤ ENNReal.ofReal (R ^ 2 * (A⁻¹) ^ n) →
          μ (ball par p R ∩ Prod.snd ⁻¹' U) ≤
            ENNReal.ofReal ((1 / 2 : ℝ) ^ n * (C * R ^ s)) := by
  obtain ⟨N, hcover⟩ := time_double_cover d
  let η : ℝ := 1 / (2 * C * 3 ^ s * ((N : ℝ) + 1))
  have hη : 0 < η := by unfold η; positivity
  have hgain : η * C * 3 ^ s * ((N : ℝ) + 1) = 1 / 2 := by
    unfold η
    field_simp
  refine ⟨η, hη, ?_⟩
  intro δ hδ
  obtain ⟨A, hA, henlarge⟩ := enlarge_time hδ
  have hA₀ := zero_lt_one.trans hA
  refine ⟨A, hA, ?_⟩
  intro μ hμ hsmall n
  induction n with
  | zero =>
    intro p hp R hR hD U _ _
    rw [pow_zero, one_mul]
    exact (measure_mono inter_subset_left).trans (hμ.bounds p hp R hR hD).2
  | succ n ih =>
    intro p hp R hR hD U hU hvol
    rw [pow_succ A⁻¹ n, ← mul_assoc, ← div_eq_mul_inv] at hvol
    have hpow : (A⁻¹) ^ n ≤ 1 :=
      pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hA.le)
    have hstart : volume U ≤ ENNReal.ofReal (R ^ 2 / A) := by
      refine hvol.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right ?_ hA₀.le))
      exact mul_le_of_le_one_right (sq_nonneg R) hpow
    obtain ⟨O, hO, hsize, hscale⟩ := henlarge R hR U hU hstart
    have hvolO : volume O ≤ ENNReal.ofReal (R ^ 2 * (A⁻¹) ^ n) := by
      refine hsize.trans ((mul_le_mul_of_nonneg_left hvol zero_le).trans ?_)
      rw [← ENNReal.ofReal_mul hA₀.le]
      apply ENNReal.ofReal_le_ofReal
      exact le_of_eq (by field_simp)
    have hmass := hcover μ p hp R hR O ((1 / 2 : ℝ) ^ n * (C * R ^ s)) (by positivity)
      (fun x hx => ih x hx R hR hD O hO hvolO)
    refine (time_local_enlargement hμ hη hsmall p hD hU hO hscale).trans ?_
    refine (mul_le_mul_of_nonneg_left hmass zero_le).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc, hgain,
      pow_succ' (1 / 2 : ℝ) n, mul_assoc]

end Parabolic
