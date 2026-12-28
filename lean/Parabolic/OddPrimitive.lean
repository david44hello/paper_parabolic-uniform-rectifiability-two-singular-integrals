-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddBlock
public import Parabolic.ParamSmooth
public import Parabolic.PlaneZero

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Parabolic.Odd

variable {d : ℕ} {B : ℝ} {H : Point d → ℝ}

section Shift

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Point d → E}

/-- On the lower time half-space the primitive can be computed over a
fixed interval of translates. Translation preserves both derivative bounds. -/
private def shiftIntegral (f : Point d → E) (z : Point d) : E :=
  ∫ u in (-3 : ℝ)..0, f (z + (0, u))

private theorem smooth_shift (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun p : Point d × ℝ => f (p.1 + (0, p.2))) :=
  hf.comp (contDiff_fst.add (contDiff_const.prodMk contDiff_snd))

private theorem fderiv_shiftIntegral (hf : ContDiff ℝ ∞ f) :
    fderiv ℝ (shiftIntegral f) = shiftIntegral (fderiv ℝ f) := by
  funext z
  have hd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := volume) (a := -3) (b := 0) (f := fun (y : Point d) u => f (y + (0, u)))
    (univ_mem : (univ : Set (Point d)) ∈ 𝓝 z)
    ((smooth_shift hf).of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).contDiffOn
  simp only [fderiv_comp_add_right] at hd
  exact hd.fderiv

private theorem norm_shiftIntegral (hb : ∀ z, ‖f z‖ ≤ B) (z : Point d) :
    ‖shiftIntegral f z‖ ≤ 3 * B := by
  unfold shiftIntegral
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (fun u _ => hb _)).trans ?_
  norm_num
  exact (mul_comm _ _).le

end Shift

private theorem block_shiftIntegral (h : SmoothBlock B H) :
    SmoothBlock (3 * B) (shiftIntegral H) := by
  have h₁ := h.smooth.fderiv_right (m := ∞) (by simp)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ContDiff.parametric_intervalIntegral (n := ⊤) (a := -3) (b := 0)
      (μ := volume) (smooth_shift h.smooth)
  · intro z
    rw [← Real.norm_eq_abs]
    exact norm_shiftIntegral (fun y => by rw [Real.norm_eq_abs]; exact h.bound y) z
  · rw [fderiv_shiftIntegral h.smooth]
    exact norm_shiftIntegral h.first
  · rw [fderiv_shiftIntegral h.smooth, fderiv_shiftIntegral h₁]
    exact norm_shiftIntegral h.second

private theorem block_of_local {F : Point d → ℝ}
    (h : ∀ z, ∃ G : Point d → ℝ, SmoothBlock B G ∧ F =ᶠ[𝓝 z] G) :
    SmoothBlock B F := by
  constructor
  · apply contDiff_iff_contDiffAt.mpr
    intro z
    obtain ⟨G, hG, he⟩ := h z
    exact hG.smooth.contDiffAt.congr_of_eventuallyEq he
  · intro z
    obtain ⟨G, hG, he⟩ := h z
    rw [he.eq_of_nhds]
    exact hG.bound z
  · intro z
    obtain ⟨G, hG, he⟩ := h z
    rw [he.fderiv_eq]
    exact hG.first z
  · intro z
    obtain ⟨G, hG, he⟩ := h z
    rw [(he.fderiv (𝕜 := ℝ)).fderiv_eq]
    exact hG.second z

private def timePrim (H : Point d → ℝ) (z : Point d) : ℝ :=
  ∫ u in (-1 : ℝ)..z.2, H (z.1, u)

private theorem timePrim_spatial (ho : spatialOdd H) : spatialOdd (timePrim H) := by
  intro x t
  unfold spatialOdd at ho
  simp only [timePrim, ho, intervalIntegral.integral_neg]

private theorem timePrim_even (hc : Continuous H) (ho : spatialOdd H)
    (he : ∀ z, H (-z) = H z) (x : Space d) (t : ℝ) :
    timePrim H (x, -t) = timePrim H (x, t) := by
  have ht (u : ℝ) : H (x, -u) = -H (x, u) := by
    have h := he (x, u)
    change H (-x, -u) = H (x, u) at h
    rw [ho] at h
    simpa only [neg_neg] using congrArg Neg.neg h
  have hi := intervalIntegral.integral_comp_neg (a := -t) (b := t) (fun u => H (x, u))
  simp only [ht, intervalIntegral.integral_neg, neg_neg] at hi
  have hz : (∫ u in -t..t, H (x, u)) = 0 := by linarith only [hi]
  have h : Continuous (fun u : ℝ => H (x, u)) :=
    hc.comp (continuous_const.prodMk continuous_id)
  apply Eq.symm
  apply sub_eq_zero.mp
  exact (intervalIntegral.integral_interval_sub_left (h.intervalIntegrable (-1) t)
    (h.intervalIntegrable (-1) (-t))).trans hz

private theorem gauge_time_far (x : Space d) {t : ℝ} (ht : 1 ≤ |t|) :
    2 ≤ gauge (x, t) := by
  have h : 4 * |t| ≤ gauge (x, t) ^ 2 := four_mul_abs_snd_le_gauge_sq (x, t)
  by_contra! hlt
  have hs := pow_lt_pow_left₀ hlt (gauge_nonneg _) (by norm_num : 2 ≠ 0)
  linarith

/-- On the negative half-fiber the gauge increases as time decreases. -/
private theorem timePrim_zero_left (hs : ∀ z, 2 ≤ gauge z → H z = 0)
    (x : Space d) {t : ℝ} (ht : t ≤ 0) (hg : 2 ≤ gauge (x, t)) :
    timePrim H (x, t) = 0 := by
  have he : EqOn (fun u : ℝ => H (x, u)) (fun _ => 0) (uIcc (-1 : ℝ) t) := by
    intro u hu
    apply hs
    rcases le_max_iff.mp hu.2 with h | h
    · exact gauge_time_far x (by linarith only [h, neg_le_abs u])
    · have hsq : t ^ 2 ≤ u ^ 2 := by
        rw [← sq_abs, ← sq_abs u, abs_of_nonpos ht, abs_of_nonpos (h.trans ht)]
        exact pow_le_pow_left₀ (neg_nonneg.mpr ht) (neg_le_neg h) 2
      refine hg.trans (Real.sqrt_le_sqrt (Real.sqrt_le_sqrt ?_))
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsq (by norm_num))
  change (∫ u in (-1 : ℝ)..t, H (x, u)) = 0
  rw [intervalIntegral.integral_congr he]
  simp

private theorem timePrim_zero (hc : Continuous H) (ho : spatialOdd H)
    (he : ∀ z, H (-z) = H z) (hs : ∀ z, 2 ≤ gauge z → H z = 0)
    (z : Point d) (hg : 2 ≤ gauge z) : timePrim H z = 0 := by
  rcases z with ⟨x, t⟩
  rcases le_total t 0 with ht | ht
  · exact timePrim_zero_left hs x ht hg
  rw [← timePrim_even hc ho he]
  exact timePrim_zero_left hs x (neg_nonpos.mpr ht) (by simpa only [gauge, neg_sq] using hg)

/-- For t ≤ 2, the lower limit t - 3 is in the part of the fiber
where the primitive is zero. -/
private theorem timePrim_eq_shift (hc : Continuous H) (hs : ∀ z, 2 ≤ gauge z → H z = 0)
    (z : Point d) (ht : z.2 ≤ 2) : timePrim H z = shiftIntegral H z := by
  rcases z with ⟨x, t⟩
  change t ≤ 2 at ht
  have h : Continuous (fun u : ℝ => H (x, u)) :=
    hc.comp (continuous_const.prodMk continuous_id)
  have hz : timePrim H (x, t + -3) = 0 :=
    timePrim_zero_left hs x (by linarith)
      (gauge_time_far x (by linarith only [ht, neg_le_abs (t + -3)]))
  calc
    timePrim H (x, t) = timePrim H (x, t) - timePrim H (x, t + -3) := by rw [hz, sub_zero]
    _ = ∫ u in (t + -3)..t, H (x, u) :=
      intervalIntegral.integral_interval_sub_left (h.intervalIntegrable (-1) t)
        (h.intervalIntegrable (-1) (t + -3))
    _ = shiftIntegral H (x, t) := by
      have hi := intervalIntegral.integral_comp_add_left (a := -3) (b := 0)
        (fun u => H (x, u)) t
      simpa only [shiftIntegral, Prod.mk_add_mk, add_zero] using hi.symm

private theorem timePrim_block (hB : 0 < B) (h : SmoothBlock B H) (ho : spatialOdd H)
    (he : ∀ z, H (-z) = H z) (hs : ∀ z, 2 ≤ gauge z → H z = 0) :
    SmoothBlock (3 * B) (timePrim H) := by
  apply block_of_local
  intro z
  rcases lt_or_ge z.2 2 with hz | hz
  · refine ⟨shiftIntegral H, block_shiftIntegral h, ?_⟩
    filter_upwards [(isOpen_lt continuous_snd (continuous_const (y := (2 : ℝ)))).mem_nhds hz]
      with q hq
    exact timePrim_eq_shift h.smooth.continuous hs q (le_of_lt hq)
  · have hzero : SmoothBlock (3 * B) (fun _ : Point d => (0 : ℝ)) := by
      have hn : 0 ≤ 3 * B := by positivity
      refine ⟨contDiff_const, by simp [hn], by simp [hn], ?_⟩
      intro q
      change ‖fderiv ℝ (fderiv ℝ (0 : Point d → ℝ)) q‖ ≤ 3 * B
      rw [fderiv_zero, fderiv_zero, Pi.zero_apply]
      apply ContinuousLinearMap.opNorm_le_bound _ hn
      intro y
      simpa using mul_nonneg hn (norm_nonneg y)
    refine ⟨_, hzero, ?_⟩
    have ht : 1 < z.2 := by linarith
    filter_upwards [(isOpen_lt (continuous_const (y := (1 : ℝ))) continuous_snd).mem_nhds ht]
      with q hq
    have hu : 1 < q.2 := hq
    exact timePrim_zero h.smooth.continuous ho he hs q
      (gauge_time_far q.1 (hu.le.trans (le_abs_self _)))

/-- A spatially odd and centrally even smooth block has a centrally odd
time primitive in the same gauge ball, with two uniform derivative bounds. -/
theorem odd_primitive (d : ℕ) {B : ℝ} (hB : 0 < B) :
    ∃ A : ℝ, 0 < A ∧ ∀ H : Point d → ℝ, SmoothBlock B H → spatialOdd H →
      (∀ z, H (-z) = H z) → (∀ z, 2 ≤ gauge z → H z = 0) →
      ∃ F : Point d → ℝ, SmoothBlock A F ∧ spatialOdd F ∧ (∀ z, F (-z) = -F z) ∧
        (∀ z, 2 ≤ gauge z → F z = 0) ∧
        ∀ (x : Space d) (t : ℝ), HasDerivAt (fun u => F (x, u)) (H (x, t)) t := by
  refine ⟨3 * B, by positivity, ?_⟩
  intro H h ho he hs
  have hc := h.smooth.continuous
  refine ⟨timePrim H, timePrim_block hB h ho he hs, timePrim_spatial ho, ?_,
    timePrim_zero hc ho he hs, ?_⟩
  · rintro ⟨x, t⟩
    change timePrim H (-x, -t) = -timePrim H (x, t)
    rw [timePrim_spatial ho x (-t), timePrim_even hc ho he]
  · intro x t
    have hf : Continuous (fun u : ℝ => H (x, u)) :=
      hc.comp (continuous_const.prodMk continuous_id)
    exact (hf.integral_hasStrictDerivAt (-1) t).hasDerivAt

end Parabolic.Odd
