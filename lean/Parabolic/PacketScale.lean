-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Packet
public import Parabolic.Normalize

@[expose] public section
open MeasureTheory
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Parabolic

variable {k : ℕ} {r : ℝ}

/-- The spatial dilation contributes degree k and the time dilation degree two. -/
theorem volume_map_scale (k : ℕ) (hr : 0 < r) :
    (volume : Measure (Point k)).map (scale r) =
      ENNReal.ofReal (r ^ (-(k : ℝ) - 2)) • (volume : Measure (Point k)) := by
  have hx : Measurable (fun x : Space k => r • x) := by fun_prop
  have ht : Measurable (fun t : ℝ => r ^ 2 • t) := by fun_prop
  have he := Measure.map_prod_map volume volume hx ht
  change _ = (volume : Measure (Point k)).map (scale r) at he
  rw [← he, Measure.map_addHaar_smul _ hr.ne',
    Measure.map_addHaar_smul _ (pow_ne_zero 2 hr.ne'), finrank_euclideanSpace_fin,
    Module.finrank_self, pow_one, abs_of_pos (by positivity : 0 < (r ^ k)⁻¹),
    abs_of_pos (by positivity : 0 < (r ^ 2)⁻¹), Measure.prod_smul_left,
    Measure.prod_smul_right, smul_smul, ← ENNReal.ofReal_mul (by positivity),
    Real.rpow_sub hr, Real.rpow_neg hr.le, Real.rpow_natCast, Real.rpow_two, div_eq_mul_inv]
  rfl

/-- Change variables through the dilation homeomorphism, without imposing
measurability or integrability on the integrand. -/
theorem integral_comp_scale {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Point k → E) (hr : 0 < r) :
    (∫ y, g (scale r y)) = (r ^ (-(k : ℝ) - 2)) • ∫ y, g y := by
  have he : MeasurableEmbedding (scale (d := k) r) := by
    have h := (par_homogeneous.normalizeHomeomorph par_invertibleTranslations
      (0 : Point k) hr).symm.measurableEmbedding
    change MeasurableEmbedding (denormalizeMap par (0 : Point k) r) at h
    have hd : denormalizeMap par (0 : Point k) r = scale r := by
      funext q
      simp [denormalizeMap, par]
    rwa [hd] at h
  rw [← he.integral_map g, volume_map_scale k hr, integral_smul_measure,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hr.le _)]

theorem packetWave_scale (r : ℝ) (p y : Point k) :
    packetWave (scale r p) y = packetWave p (scale r y) := by
  have he : spatialTimeDot (scale r p) y = spatialTimeDot p (scale r y) := by
    simp only [spatialTimeDot, scale, real_inner_smul_left, real_inner_smul_right]
    ring
  rw [packetWave, packetWave, he]

theorem packet_scale (f : Point k → ℂ) (hr : 0 < r) (p : Point k) :
    packet (f ∘ scale r) p =
      (↑(r ^ (-(k : ℝ) - 2)) : ℂ) * packet f (scale r⁻¹ p) := by
  have he (y : Point k) : packetWave (scale r⁻¹ p) (scale r y) = packetWave p y := by
    rw [packetWave_scale, scale_inv_scale hr]
  simpa only [he, packet, Function.comp_apply, Complex.real_smul] using
    integral_comp_scale (fun y => packetWave (scale r⁻¹ p) y * f y) hr

theorem packetWave_add_left (p q y : Point k) :
    packetWave (p + q) y = packetWave p y * packetWave q y := by
  have he : spatialTimeDot (p + q) y = spatialTimeDot p y + spatialTimeDot q y := by
    simp only [spatialTimeDot, Prod.fst_add, Prod.snd_add, inner_add_left]
    ring
  simp only [packetWave, he, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem packetWave_add_right (p y z : Point k) :
    packetWave p (y + z) = packetWave p y * packetWave p z := by
  have he : spatialTimeDot p (y + z) = spatialTimeDot p y + spatialTimeDot p z := by
    simp only [spatialTimeDot, Prod.fst_add, Prod.snd_add, inner_add_right]
    ring
  simp only [packetWave, he, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem packetWave_neg_left (p y : Point k) : packetWave (-p) y = packetWave p (-y) := by
  simp [packetWave, spatialTimeDot]

/-- Modulation translates the packet by the positive phase parameter. -/
theorem packet_modulate (f : Point k → ℂ) (p q : Point k) :
    packet (fun y => packetWave p y * f y) q = packet f (p + q) := by
  unfold packet
  simp_rw [packetWave_add_left, mul_assoc, mul_left_comm (packetWave q _) (packetWave p _)]

theorem packet_modulate_neg (f : Point k → ℂ) (p x : Point k) :
    packet (fun y => packetWave p y * f y) (-x) = packet f (p - x) := by
  rw [packet_modulate, sub_eq_add_neg]

private theorem packet_volume_haar (k : ℕ) : (volume : Measure (Point k)).IsAddHaarMeasure := by
  change Measure.IsAddHaarMeasure ((volume : Measure (Space k)).prod (volume : Measure ℝ))
  infer_instance

theorem packet_reflect (f : Point k → ℂ) (x : Point k) :
    packet (fun y => f (-y)) x = packet f (-x) := by
  have := packet_volume_haar k
  have h := integral_neg_eq_self (fun y => packetWave (-x) y * f y) volume
  simpa only [packet, packetWave_neg_left, neg_neg] using h

theorem packet_modulate_reflect (f : Point k → ℂ) (p x : Point k) :
    packet (fun y => packetWave p (-y) * f (-y)) x = packet f (p - x) :=
  (packet_reflect (fun y => packetWave p y * f y) x).trans (packet_modulate_neg f p x)

/-- Translation in the integration variable gives a phase factor. -/
theorem packet_translate (f : Point k → ℂ) (p q : Point k) :
    packet (fun y => f (y - p)) q = packetWave q p * packet f q := by
  have := packet_volume_haar k
  have he (y : Point k) : packetWave q y = packetWave q p * packetWave q (y - p) := by
    rw [← packetWave_add_right, add_sub_cancel]
  calc
    _ = ∫ y, packetWave q p * (packetWave q (y - p) * f (y - p)) := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun y => by dsimp only; rw [he y, mul_assoc]
    _ = _ := by
      rw [integral_const_mul, integral_sub_right_eq_self (fun y => packetWave q y * f y) p]
      rfl

theorem packet_modulate_scale_neg (f : Point k → ℂ) (hr : 0 < r) (p x : Point k) :
    packet (fun y => packetWave p y * f (scale r y)) (-x) =
      (↑(r ^ (-(k : ℝ) - 2)) : ℂ) * packet f (scale r⁻¹ (par p x)) :=
  (packet_modulate_neg (f ∘ scale r) p x).trans (packet_scale f hr (p - x))

end Parabolic
