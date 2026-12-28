-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.TimeWeight
public import Parabolic.LocalScalar

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic.TimeTent

variable {d : ℕ} {s C T G r e : ℝ} {U : Point (d+d)}
  {μ : Measure (Point (d+d))} {H : Point (d+d) → ℝ}

/-- In the small-weight case the local weighted mass itself supplies
the extra two powers of the radius. -/
private theorem small_algebra {I V P : ℝ} (hT : 0 < T) (hG : 0 < G)
    (hP : 0 < P) (hV : 0 ≤ V) (hi : |I| ≤ T * V) (hv : V ≤ (6*r)^2 * (G * P)) :
    |I|^2 ≤ 36*G*T^2 * (P * (e^2 + r^2)) * V := by
  calc
    _ ≤ (T * V)^2 := pow_le_pow_left₀ (abs_nonneg _) hi 2
    _ = T^2 * V * V := by ring
    _ ≤ T^2 * ((6*r)^2 * (G * P)) * V := by gcongr
    _ = 36*G*T^2 * (P * r^2) * V := by ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_left (sq_nonneg e)

/-- Freeze the square at the center. The mean and oscillation terms
are combined by the two-dimensional Cauchy–Schwarz inequality. -/
private theorem large_algebra {I V P w : ℝ} (hC : 0 < C) (hT : 0 < T)
    (hP : 0 < P) (he : 0 ≤ e) (hw : 0 ≤ w) (hw' : w ≤ 2)
    (hi : |I| ≤ w^2 * (T * P * e) + 6*r*w*T * (G * P))
    (hv : (w/2)^2 * (P/C) ≤ V) :
    |I|^2 ≤ 4*C*T^2*(4 + (6*G)^2) * (P * (e^2 + r^2)) * V := by
  have hfactor : w^2 * P ≤ 4*C*V := by
    rw [← mul_div_assoc, div_le_iff₀ hC] at hv
    linarith only [hv]
  have hlin : |I| ≤ (2*e + 6*G*r) * (w*T*P) := by
    refine hi.trans ?_
    calc
      _ ≤ 2*w * (T * P * e) + 6*r*w*T * (G * P) :=
        add_le_add (mul_le_mul_of_nonneg_right (by nlinarith only [hw, hw']) (by positivity)) le_rfl
      _ = _ := by ring
  have hcs : (2*e + 6*G*r)^2 ≤ (4 + (6*G)^2) * (e^2 + r^2) := by
    nlinarith only [sq_nonneg (6*G*e - 2*r)]
  calc
    _ ≤ ((2*e + 6*G*r) * (w*T*P))^2 := pow_le_pow_left₀ (abs_nonneg _) hlin 2
    _ = (2*e + 6*G*r)^2 * (w*T*P)^2 := mul_pow _ _ _
    _ ≤ (4 + (6*G)^2) * (e^2 + r^2) * (w*T*P)^2 :=
      mul_le_mul_of_nonneg_right hcs (sq_nonneg _)
    _ = ((4 + (6*G)^2) * (e^2 + r^2) * T^2 * P) * (w^2 * P) := by ring
    _ ≤ ((4 + (6*G)^2) * (e^2 + r^2) * T^2 * P) * (4*C*V) :=
      mul_le_mul_of_nonneg_left hfactor (by positivity)
    _ = _ := by ring

private theorem weight_osc {x : Point (d+d)} (hx : x ∈ closedBall (groupDiff d) U (2*r)) :
    |weight x - weight U| ≤ 2*r := by
  rw [abs_sub_comm]
  exact (weight_lip U x).trans hx

private theorem freeze_pointwise (hr : 0 < r) (hw : 4*r ≤ weight U)
    {x : Point (d+d)} (hx : x ∈ closedBall (groupDiff d) U (2*r)) :
    weight U / 2 ≤ weight x ∧ |(weight x)^2 - (weight U)^2| ≤ 6*r*weight U := by
  have ho := weight_osc hx
  obtain ⟨hl, hu⟩ := abs_le.mp ho
  refine ⟨by linarith, ?_⟩
  rw [show (weight x)^2 - (weight U)^2 =
    (weight x - weight U) * (weight x + weight U) by ring, abs_mul,
    abs_of_nonneg (add_nonneg (weight_nonneg x) (weight_nonneg U))]
  have hsum : weight x + weight U ≤ 3 * weight U := by linarith
  exact (mul_le_mul ho hsum (add_nonneg (weight_nonneg x) (weight_nonneg U))
    (by positivity)).trans_eq (by ring)

/-- Estimate on the closed ball in terms of its two mass bounds. -/
private theorem on_ball [IsLocallyFiniteMeasure μ] (hC : 0 < C) (hT : 0 < T)
    (hG : 0 < G) (hr : 0 < r) (he : 0 ≤ e) (hc : Continuous H)
    (hb : ∀ x, |H x| ≤ T)
    (hl : r^s / C ≤ μ.real (closedBall (groupDiff d) U (2*r)))
    (hu : μ.real (closedBall (groupDiff d) U (2*r)) ≤ G * r^s)
    (hm : |∫ x in closedBall (groupDiff d) U (2*r), H x ∂μ| ≤ T * r^s * e) :
    let A := max (36*G*T^2) (4*C*T^2*(4 + (6*G)^2))
    let S := closedBall (groupDiff d) U (2*r)
    |∫ x in S, (weight x)^2 * H x ∂μ|^2 ≤
      A * (r^s * (e^2 + r^2)) * (∫ x in S, (weight x)^2 ∂μ) := by
  intro A S
  let V := ∫ x in S, (weight x)^2 ∂μ
  let I := ∫ x in S, (weight x)^2 * H x ∂μ
  have hS : IsCompact S := compact_group_ball U (by positivity)
  have hV : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  have hP := Real.rpow_pos_of_pos hr s
  have hU := weight_nonneg U
  have hwi : IntegrableOn (fun x => (weight x)^2) S μ :=
    (weight_cont.pow 2).continuousOn.integrableOn_compact hS
  have hi : IntegrableOn (fun x => (weight x)^2 * H x) S μ :=
    ((weight_cont.pow 2).mul hc).continuousOn.integrableOn_compact hS
  have enlarge {a : ℝ} (ha : a ≤ A) :
      a * (r^s * (e^2 + r^2)) * V ≤ A * (r^s * (e^2 + r^2)) * V :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha (by positivity)) hV
  rcases le_total (weight U) (4*r) with hw | hw
  · have hsmall : |I| ≤ T * V := by
      unfold I V
      refine (abs_integral_le_integral_abs).trans ?_
      rw [← integral_const_mul]
      refine setIntegral_mono_on (Integrable.abs hi) (Integrable.const_mul hwi T)
        hS.measurableSet fun x _ => ?_
      rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm T]
      exact mul_le_mul_of_nonneg_left (hb x) (sq_nonneg _)
    have hv : V ≤ (6*r)^2 * (G * r^s) := by
      calc
        V ≤ ∫ _x in S, (6*r)^2 ∂μ := by
          refine setIntegral_mono_on hwi (integrableOn_const hS.measure_lt_top.ne)
            hS.measurableSet fun x hx => pow_le_pow_left₀ (weight_nonneg x) ?_ 2
          have ho := (abs_le.mp (weight_osc hx)).2
          linarith only [hw, ho]
        _ = (6*r)^2 * μ.real S := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ _ := mul_le_mul_of_nonneg_left hu (sq_nonneg _)
    exact (small_algebra hT hG hP hV hsmall hv).trans (enlarge (le_max_left _ _))
  · have hv : (weight U / 2)^2 * (r^s / C) ≤ V := by
      calc
        _ ≤ (weight U / 2)^2 * μ.real S := mul_le_mul_of_nonneg_left hl (sq_nonneg _)
        _ = ∫ _x in S, (weight U / 2)^2 ∂μ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ V := setIntegral_mono_on (integrableOn_const hS.measure_lt_top.ne) hwi
          hS.measurableSet fun _ hx =>
            pow_le_pow_left₀ (by positivity) (freeze_pointwise hr hw hx).1 2
    let J := ∫ x in S, H x ∂μ
    have herror : |I - (weight U)^2 * J| ≤ 6*r*weight U*T * (G * r^s) := by
      have hj : IntegrableOn (fun x => (weight U)^2 * H x) S μ :=
        (continuous_const.mul hc).continuousOn.integrableOn_compact hS
      unfold I J
      rw [← integral_const_mul, ← integral_sub hi hj, ← Real.norm_eq_abs]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hu (by positivity))
      refine norm_setIntegral_le_of_norm_le_const hS.measure_lt_top fun x hx => ?_
      rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
      exact mul_le_mul (freeze_pointwise hr hw hx).2 (hb x) (abs_nonneg _) (by positivity)
    have hlarge : |I| ≤ (weight U)^2 * (T * r^s * e) + 6*r*weight U*T * (G * r^s) := by
      calc
        _ = |(weight U)^2 * J + (I - (weight U)^2 * J)| := by rw [add_sub_cancel]
        _ ≤ |(weight U)^2 * J| + |I - (weight U)^2 * J| := abs_add_le _ _
        _ ≤ _ := by
          rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
          exact add_le_add (mul_le_mul_of_nonneg_left hm (sq_nonneg _)) herror
    exact (large_algebra hC hT hP he hU (weight_le U) hlarge hv).trans (enlarge (le_max_right _ _))

/-- A uniform weighted estimate for a continuous piece with a small mean.
The coefficient is independent of the center, scale, measure and error. -/
theorem weighted_piece (d : ℕ) (hs : 0 < s) (hC : 0 < C) (hT : 0 < T) :
    ∃ A : ℝ, 0 < A ∧ ∀ μ : Measure (Point (d+d)), ADR (groupDiff d) s C μ →
      ∀ U ∈ μ.support, ∀ r : ℝ, 0 < r → Below (groupDiff d) μ (2*r) →
      ∀ e : ℝ, 0 ≤ e → ∀ H : Point (d+d) → ℝ, Continuous H →
      Function.support H ⊆ closedBall (groupDiff d) U (2*r) →
      (∀ x, |H x| ≤ T) → |∫ x, H x ∂μ| ≤ T * r^s * e →
      |∫ x, (weight x)^2 * H x ∂μ|^2 ≤
        A * (r^s * (e^2 + r^2)) *
          (∫ x in closedBall (groupDiff d) U (2*r), (weight x)^2 ∂μ) := by
  obtain ⟨B, hB, hupper⟩ := (group_homogeneous d).upper_growth hs.le hC
  let G := B * 3^s
  have hG : 0 < G := by unfold G; positivity
  refine ⟨max (36*G*T^2) (4*C*T^2*(4 + (6*G)^2)), lt_max_of_lt_left (by positivity), ?_⟩
  intro μ hμ U hU r hr hd e he H hc hsub hb hm
  have := hμ.regular
  let S := closedBall (groupDiff d) U (2*r)
  have hu : μ S ≤ ENNReal.ofReal (G * r^s) := zeta_closedBall_mass (hupper μ hμ) hU hr
  have hmass : μ.real S ≤ G * r^s :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hu
  have hin : ball (groupDiff d) U r ⊆ S := by
    intro x hx
    exact (show gauge (groupDiff d U x) < r from hx).le.trans (by linarith)
  have hl : r^s / C ≤ μ.real S :=
    (hμ.real_bounds hU hr (hd.mono (by linarith))).2.1.trans
      (measureReal_mono hin (hu.trans_lt ENNReal.ofReal_lt_top).ne)
  have hz (x) (hx : x ∉ S) : H x = 0 := Function.notMem_support.mp fun hn => hx (hsub hn)
  have hwz (x) (hx : x ∉ S) : (weight x)^2 * H x = 0 := by rw [hz x hx, mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz] at hm
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hwz]
  exact on_ball hC hT hG hr he hc hb hl hmass hm

/-- Version for pieces whose topological support is supplied by a partition. -/
theorem weighted_piece_tsupport (d : ℕ) (hs : 0 < s) (hC : 0 < C) (hT : 0 < T) :
    ∃ A : ℝ, 0 < A ∧ ∀ μ : Measure (Point (d+d)), ADR (groupDiff d) s C μ →
      ∀ U ∈ μ.support, ∀ r : ℝ, 0 < r → Below (groupDiff d) μ (2*r) →
      ∀ e : ℝ, 0 ≤ e → ∀ H : Point (d+d) → ℝ, Continuous H →
      tsupport H ⊆ closedBall (groupDiff d) U (2*r) →
      (∀ x, |H x| ≤ T) → |∫ x, H x ∂μ| ≤ T * r^s * e →
      |∫ x, (weight x)^2 * H x ∂μ|^2 ≤
        A * (r^s * (e^2 + r^2)) *
          (∫ x in closedBall (groupDiff d) U (2*r), (weight x)^2 ∂μ) := by
  obtain ⟨A, hA, h⟩ := weighted_piece d hs hC hT
  refine ⟨A, hA, ?_⟩
  intro μ hμ U hU r hr hd e he H hc hsub
  exact h μ hμ U hU r hr hd e he H hc ((subset_tsupport H).trans hsub)

end Parabolic.TimeTent
