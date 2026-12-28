-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Profiles
public import Parabolic.Mixed

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic
variable {d k n : ℕ} {s r C e : ℝ} {δ : Diff d}

theorem Inputs.PlaneFit.integral_le {μ : Measure (Point d)} {y : Point d}
    (h : Inputs.PlaneFit δ μ k s y r e) {f : Point d → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hf : Continuous f) (hs : HasCompactSupport f)
    (hsupp : tsupport f ⊆ ball δ y (100*r))
    (hlip : ∀ p q, |f p - f q| ≤ B * gauge (δ p q))
    (hz : ∀ (a : Space d) (L : Space k →ₗᵢ[ℝ] Space d), (∫ x, f x ∂verticalVolume a L) = 0) :
    |∫ x, f x ∂μ| ≤ r ^ (s+1) * e * B := by
  obtain ⟨a,L,c,_,hfit⟩ := h
  have h0 := hz a L
  rw [vertical_integral a L hf hs] at h0
  simpa only [h0,mul_zero,sub_zero] using hfit f B hB hf hsupp hlip

variable {H : Point (n+n) → ℝ} {U p y : Point (n+n)}

theorem FiberProfile.section_support (h : FiberProfile H) (s : ℝ) (hr : 0 < r)
    (hy : y ∈ ball (groupDiff n) U r) (hp : p ∈ closedBall (groupDiff n) U (3*r)) :
    tsupport (fun q => dilated s r H (groupDiff n p q)) ⊆ ball (groupDiff n) y (100*r) := by
  have hc : Continuous (fun q => gauge (groupDiff n p q)) :=
    continuous_gauge.comp (group_right_closed p).continuous
  have hsub : tsupport (fun q => dilated s r H (groupDiff n p q)) ⊆
      {q | gauge (groupDiff n p q) ≤ 2*r} := by
    apply closure_minimal _ (isClosed_Iic.preimage hc)
    intro q hq
    exact le_of_not_gt fun hn => hq (h.vanish s hr hn.le)
  intro q hq
  have hq' : gauge (groupDiff n p q) ≤ 2*r := hsub hq
  have hp' : gauge (groupDiff n U p) ≤ 3*r := hp
  have hy' : gauge (groupDiff n U y) < r := hy
  change gauge (groupDiff n y q) < 100*r
  linarith [group_triangle n y U q, group_triangle n U p q, gauge_groupDiff_comm y U]

/-- Bounds for the two input tests, with the output displacement in
normalized units. Both estimates are valid on the whole group. -/
theorem FiberProfile.dilated_lip (h : FiberProfile H) (s : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ r : ℝ, 0 < r →
      let F := fun p q => dilated s r H (groupDiff n p q)
      (∀ p q q', |F p q - F p q'| ≤
        (r^(-s) * r⁻¹ * B) * gauge (groupDiff n q q')) ∧
      ∀ p p' q q', |(F p q - F p' q) - (F p q' - F p' q')| ≤
        (r^(-s) * r⁻¹ * B * (gauge (groupDiff n p p') / r)) * gauge (groupDiff n q q') := by
  obtain ⟨B,hB,hfirst,hmix⟩ := group_mixed_estimate h.smooth h.outside
  refine ⟨B,hB,?_⟩
  intro r hr F
  let T := scale r⁻¹ (d := n+n)
  have he (x y) : F x y = r^(-s) * H (groupDiff n (T x) (T y)) := by
    unfold F dilated T
    rw [(group_homogeneous n).dilate]
  have hd (x y) : gauge (groupDiff n (T x) (T y)) = r⁻¹ * gauge (groupDiff n x y) := by
    unfold T
    rw [(group_homogeneous n).dilate, gauge_scale (inv_pos.mpr hr)]
  constructor
  · intro p q q'
    rw [he, he, ← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr _)]
    refine (mul_le_mul_of_nonneg_left (hfirst (T p) (T q) (T q'))
      (Real.rpow_nonneg hr.le _)).trans_eq ?_
    rw [hd]
    ring
  · intro p p' q q'
    simp only [he, ← mul_sub, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr (-s))]
    refine (mul_le_mul_of_nonneg_left (hmix (T p) (T p') (T q) (T q'))
      (Real.rpow_nonneg hr.le _)).trans_eq ?_
    rw [hd,hd]
    ring

theorem cancel_radial_factors (s : ℝ) (hr : 0 < r) (e B : ℝ) :
    r ^ (s+1) * e * (r ^ (-s) * r⁻¹ * B) = B * e := by
  rw [Real.rpow_add_one hr.ne', Real.rpow_neg hr.le]
  have hp : 0 < r^s := by positivity
  field_simp

/-- A single plane fit gives both the amplitude and the oscillation of
the convolution on the tripled ball. -/
theorem FiberProfile.compare (h : FiberProfile H) (s : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (μ : Measure (Point (n+n))) [IsLocallyFiniteMeasure μ],
      ∀ (k : ℕ) (r e : ℝ), 0 < r → ∀ U y, y ∈ ball (groupDiff n) U r →
      Inputs.PlaneFit (groupDiff n) μ k s y r e →
      let F := groupConv μ (dilated s r H)
      (∀ p ∈ closedBall (groupDiff n) U (3*r), |F p| ≤ B * e) ∧
      ∀ p ∈ closedBall (groupDiff n) U (3*r), ∀ q ∈ closedBall (groupDiff n) U (3*r),
        |F p - F q| ≤ B * e / r * gauge (groupDiff n p q) := by
  obtain ⟨B,hB,hb⟩ := h.dilated_lip s
  refine ⟨B,hB,?_⟩
  intro μ _ k r e hr U y hy hfit F
  let f := fun p q => dilated s r H (groupDiff n p q)
  have hc (p) : Continuous (f p) := (h.continuous s r).comp (group_right_closed p).continuous
  have ht (p) : HasCompactSupport (f p) :=
    (h.compact s hr).comp_isClosedEmbedding (group_right_closed p)
  have hi (ν : Measure (Point (n+n))) [IsLocallyFiniteMeasure ν] (p) :
      Integrable (f p) ν := (hc p).integrable_of_hasCompactSupport (ht p)
  obtain ⟨hl,hm⟩ := hb r hr
  constructor
  · intro p hp
    exact (hfit.integral_le (by positivity) (hc p) (ht p) (h.section_support s hr hy hp)
      (hl p) (fun a L => h.plane s hr a L p)).trans_eq (cancel_radial_factors s hr e B)
  · intro p hp q hq
    have hzero (a : Space (n+n)) (L : Space k →ₗᵢ[ℝ] Space (n+n)) :
        (∫ z, (f p z - f q z) ∂verticalVolume a L) = 0 := by
      rw [integral_sub (hi _ p) (hi _ q)]
      exact sub_eq_zero.mpr ((h.plane s hr a L p).trans (h.plane s hr a L q).symm)
    have hsupp : tsupport (fun z => f p z - f q z) ⊆ ball (groupDiff n) y (100*r) := by
      exact (tsupport_sub _ _).trans (union_subset (h.section_support s hr hy hp)
        (h.section_support s hr hy hq))
    have hD := gauge_nonneg (groupDiff n p q)
    have hh := hfit.integral_le (f := fun z => f p z - f q z)
      (B := r^(-s) * r⁻¹ * B * (gauge (groupDiff n p q) / r)) (by positivity)
      ((hc p).sub (hc q)) ((ht p).sub (ht q)) hsupp (hm p q) hzero
    rw [integral_sub (hi μ p) (hi μ q), ← mul_assoc, cancel_radial_factors s hr] at hh
    exact hh.trans_eq (by ring)

end Parabolic
