-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Poincare
public import Parabolic.VertexGap

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ : Measure (Point d)} {s C b r : ℝ} {x : Point d}

private theorem tent_ball_integrable (hμ : ADR par s C μ) (x : Point d) (hr : 0 < r)
    {f : Point d → ℝ} (hf : Continuous f) : IntegrableOn f (ball par x r) μ := by
  have : μ.Regular := hμ.regular
  exact (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    (ball_subset_metric_closedBall x hr.le)

/-- Separate the second moment into the centered moment and the constant mode. -/
private theorem ball_second_moment (hμ : ADR par s C μ) (x : Point d) (hr : 0 < r)
    {v : Point d → ℝ} (hv : Continuous v) :
    let B := ball par x r
    let m := ⨍ q in B, v q ∂μ
    (∫ q in B, v q ^ 2 ∂μ) = (∫ q in B, (v q - m) ^ 2 ∂μ) + m ^ 2 * μ.real B := by
  intro B m
  have hfin : μ B ≠ ∞ := (hμ.measure_ball_lt_top x r).ne
  have hc : Continuous (fun q => v q - m) := hv.sub continuous_const
  have h₂ : IntegrableOn (fun q => (v q - m) ^ 2) B μ :=
    tent_ball_integrable hμ x hr (hc.pow 2)
  have h₁ : IntegrableOn (fun q => 2 * m * (v q - m)) B μ :=
    tent_ball_integrable hμ x hr (continuous_const.mul hc)
  have hadd : IntegrableOn (fun q => (v q - m) ^ 2 + 2 * m * (v q - m)) B μ :=
    h₂.add h₁
  have hz : (∫ q in B, v q - m ∂μ) = 0 := setAverage_sub_setAverage hfin v
  calc
    _ = ∫ q in B, (v q - m) ^ 2 + 2 * m * (v q - m) + m ^ 2 ∂μ := by
      exact integral_congr_ae (Eventually.of_forall fun q => by ring)
    _ = _ := by
      rw [integral_add hadd (integrableOn_const hfin), integral_add h₂ h₁,
        integral_const_mul, hz, mul_zero, add_zero, setIntegral_const, smul_eq_mul,
        mul_comm (μ.real B)]

private theorem ball_integral_sq_le (hμ : ADR par s C μ) (x : Point d) (hr : 0 < r)
    {f : Point d → ℝ} (hf : Continuous f) :
    (∫ q in ball par x r, f q ∂μ) ^ 2 ≤
      μ.real (ball par x r) * ∫ q in ball par x r, f q ^ 2 ∂μ := by
  let B := ball par x r
  let m := ⨍ q in B, f q ∂μ
  have hm : μ.real B * m = ∫ q in B, f q ∂μ := by
    rw [← smul_eq_mul]
    exact measure_smul_setAverage f (hμ.measure_ball_lt_top x r).ne
  calc
    _ = μ.real B * (m ^ 2 * μ.real B) := by rw [← hm]; ring
    _ ≤ _ := by
      rw [ball_second_moment hμ x hr hf]
      exact mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)) measureReal_nonneg

/-- Cauchy–Schwarz for the difference between the tent test and the
constant test at m. The tent vanishes outside the ball and is at most r. -/
private theorem tent_error_sq_le (hμ : ADR par s C μ) (x : Point d) (hr : 0 < r)
    {v : Point d → ℝ} (hv : Continuous v) (m : ℝ) :
    ((∫ q, vertexTent x r q * v q ∂μ) - m * (∫ q, vertexTent x r q ∂μ)) ^ 2 ≤
      μ.real (ball par x r) * (r ^ 2 * ∫ q in ball par x r, (v q - m) ^ 2 ∂μ) := by
  let B := ball par x r
  let f (q : Point d) := vertexTent x r q * v q - m * vertexTent x r q
  have hc := continuous_vertexTent x r
  have hf : Continuous f := (hc.mul hv).sub (continuous_const.mul hc)
  have hz : ∀ q ∉ B, vertexTent x r q = 0 := fun q hq =>
    max_eq_right (sub_nonpos.mpr (le_of_not_gt hq))
  have hzv : ∀ q ∉ B, vertexTent x r q * v q = 0 := fun q hq => by rw [hz q hq, zero_mul]
  have hi : IntegrableOn (fun q => vertexTent x r q * v q) B μ :=
    tent_ball_integrable hμ x hr (hc.mul hv)
  have hj : IntegrableOn (fun q => m * vertexTent x r q) B μ :=
    tent_ball_integrable hμ x hr (continuous_const.mul hc)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzv,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hz, ← integral_const_mul,
    ← integral_sub hi hj]
  refine (ball_integral_sq_le hμ x hr hf).trans (mul_le_mul_of_nonneg_left ?_ measureReal_nonneg)
  rw [← integral_const_mul]
  refine setIntegral_mono_on (tent_ball_integrable hμ x hr (hf.pow 2))
    (tent_ball_integrable hμ x hr (continuous_const.mul ((hv.sub continuous_const).pow 2)))
    (measurable_ball x r) ?_
  intro q _
  have htent : vertexTent x r q ≤ r :=
    max_le (sub_le_self _ (gauge_nonneg _)) hr.le
  have he : f q = vertexTent x r q * (v q - m) := by unfold f; ring
  rw [he, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (le_max_right _ _) htent 2) (sq_nonneg _)

/-- Scalar bookkeeping. Here H is the scale r^(s+1), M the ball mass,
T the integral of the tent, and E the signed test value. -/
private theorem tent_mean_algebra {m H M T E V c ε : ℝ}
    (hc : 0 < c) (hH : 0 < H) (hM : 0 ≤ M) (hV : 0 ≤ V) (hr : 0 < r)
    (hl : c * H ≤ T) (hu : M * r ≤ C * H) (he : |E| ≤ ε * H)
    (herr : (E - m * T) ^ 2 ≤ M * (r ^ 2 * V)) :
    m ^ 2 * M ≤ (2 * C ^ 2 / c ^ 2) * V + (2 / c ^ 2 * ε ^ 2) * M := by
  have he₂ : E ^ 2 ≤ (ε * H) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg E) he 2
  have hm : (m * (c * H)) ^ 2 ≤ 2 * (ε * H) ^ 2 + 2 * (M * (r ^ 2 * V)) := by
    calc
      _ ≤ (m * T) ^ 2 := by
        rw [mul_pow, mul_pow m T]
        exact mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_pos hc hH).le hl 2) (sq_nonneg m)
      _ ≤ 2 * E ^ 2 + 2 * (E - m * T) ^ 2 := by
        nlinarith only [sq_nonneg (2 * E - m * T)]
      _ ≤ _ := by linarith only [he₂, herr]
  have hmr := pow_le_pow_left₀ (mul_nonneg hM hr.le) hu 2
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos (mul_pos hc hH))).mp
  calc
    _ = (m * (c * H)) ^ 2 * M := by ring
    _ ≤ (2 * (ε * H) ^ 2 + 2 * (M * (r ^ 2 * V))) * M :=
      mul_le_mul_of_nonneg_right hm hM
    _ = 2 * (M * r) ^ 2 * V + 2 * (ε * H) ^ 2 * M := by ring
    _ ≤ 2 * (C * H) ^ 2 * V + 2 * (ε * H) ^ 2 * M := by
      exact add_le_add (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmr zero_le_two) hV) le_rfl
    _ = _ := by field_simp

/-- Pass from the centered second moment to the full second moment using
the tent test. This step involves only finite real integrals on the ball. -/
private theorem tent_moment_bound (hμ : ADR par s C μ) (hx : x ∈ μ.support)
    (hr : 0 < r) (hd : Below par μ r) {v : Point d → ℝ} (hv : Continuous v)
    {c ε : ℝ} (hc : 0 < c) (hl : c * r ^ (s + 1) ≤ ∫ q, vertexTent x r q ∂μ)
    (ht : |∫ q, vertexTent x r q * v q ∂μ| ≤ ε * r ^ (s + 1)) :
    let B := ball par x r
    let m := ⨍ q in B, v q ∂μ
    (∫ q in B, v q ^ 2 ∂μ) ≤
      (1 + 2 * C ^ 2 / c ^ 2) * (∫ q in B, (v q - m) ^ 2 ∂μ) +
        (2 / c ^ 2 * ε ^ 2) * μ.real B := by
  intro B m
  have hu : μ.real B * r ≤ C * r ^ (s + 1) := by
    rw [Real.rpow_add_one hr.ne', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hμ.real_bounds hx hr hd).2.2 hr.le
  have hV : 0 ≤ ∫ q in B, (v q - m) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hm := tent_mean_algebra hc (Real.rpow_pos_of_pos hr (s + 1)) measureReal_nonneg
    hV hr hl hu ht (tent_error_sq_le hμ x hr hv m)
  rw [ball_second_moment hμ x hr hv, add_mul, one_mul, add_assoc]
  exact add_le_add le_rfl hm

/-- A small signed tent test controls the constant mode while heat Poincaré
controls the centered part. The uniform estimate allows infinite energy. -/
theorem tent_variance (d : ℕ) (s C b : ℝ) (hs : 0 < s) (hC : 0 < C) (hb : 0 < b) :
    ∃ K : ℝ, 0 < K ∧ ∀ μ : Measure (Point d), ADR par s C μ → Spread μ b →
      ∀ x ∈ μ.support, ∀ r : ℝ, 0 < r → Below par μ r →
      ∀ v : Point d → ℝ, Continuous v → ∀ ε : ℝ, 0 < ε →
        |∫ q, vertexTent x r q * v q ∂μ| ≤ ε * r ^ (s + 1) →
        (∫⁻ q in ball par x r, ENNReal.ofReal ((v q) ^ 2) ∂μ) ≤
          ENNReal.ofReal (K * r) * heatEnergy μ s (ball par x r) v +
          ENNReal.ofReal (K * ε ^ 2) * μ (ball par x r) := by
  obtain ⟨D, hD, hP⟩ := heat_poincare (d := d) hs hC hb
  let c := (1 / 2 : ℝ) ^ (s + 1) / C
  have hc : 0 < c := by unfold c; positivity
  let A := 1 + 2 * C ^ 2 / c ^ 2
  have hA : 0 < A := by unfold A; positivity
  let K := max (A * D) (2 / c ^ 2)
  refine ⟨K, (mul_pos hA hD).trans_le (le_max_left _ _), ?_⟩
  intro μ hμ hsp x hx r hr hd v hv ε _ htest
  let B := ball par x r
  let m := ⨍ q in B, v q ∂μ
  have hl : c * r ^ (s + 1) ≤ ∫ q, vertexTent x r q ∂μ := by
    refine le_trans (le_of_eq ?_) (integral_vertexTent_lower hμ hx hr hd)
    unfold c
    rw [show r / 2 = 1 / 2 * r by ring, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) hr.le]
    ring
  have hi : IntegrableOn (fun q => v q ^ 2) B μ :=
    tent_ball_integrable hμ x hr (hv.pow 2)
  have hj : IntegrableOn (fun q => (v q - m) ^ 2) B μ :=
    tent_ball_integrable hμ x hr ((hv.sub continuous_const).pow 2)
  have hmem : MemLp v 2 (μ.restrict B) :=
    (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).mpr hi
  have hvar := hP μ hμ hsp x hx r hr hd v hmem
  have hreal : (∫ q in B, v q ^ 2 ∂μ) ≤
      A * (∫ q in B, (v q - m) ^ 2 ∂μ) + (2 / c ^ 2 * ε ^ 2) * μ.real B :=
    tent_moment_bound hμ hx hr hd hv hc hl htest
  have hV : 0 ≤ ∫ q in B, (v q - m) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hfin : μ B ≠ ∞ := (hμ.measure_ball_lt_top x r).ne
  have herr : 0 ≤ 2 / c ^ 2 * ε ^ 2 := by positivity
  have h := ENNReal.ofReal_le_ofReal hreal
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => sq_nonneg _),
    ENNReal.ofReal_add (mul_nonneg hA.le hV) (mul_nonneg herr measureReal_nonneg),
    ENNReal.ofReal_mul hA.le, ENNReal.ofReal_mul herr, measureReal_def,
    ENNReal.ofReal_toReal hfin,
    ofReal_integral_eq_lintegral_ofReal hj (Eventually.of_forall fun _ => sq_nonneg _)] at h
  refine h.trans (add_le_add ?_ ?_)
  · refine (mul_le_mul_of_nonneg_left hvar zero_le).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hA.le, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hr.le)) zero_le
  · exact mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))) zero_le

end Parabolic
