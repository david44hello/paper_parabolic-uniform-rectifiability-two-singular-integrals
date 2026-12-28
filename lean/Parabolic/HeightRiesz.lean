-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Definitions

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal RealInnerProductSpace CompactlySupported
noncomputable section
namespace Parabolic

/-- A bound through a linear map into a real Hilbert space suffices for
representation by an inner product, even if the map has a nontrivial kernel. -/
private theorem riesz_of_linear_bound {E H : Type*} [AddCommGroup E] [Module ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (T : E →ₗ[ℝ] H) (F : E →ₗ[ℝ] ℝ) {A : ℝ} (hA : 0 ≤ A)
    (hb : ∀ x, |F x| ≤ A * ‖T x‖) :
    ∃ w : H, ‖w‖ ≤ A ∧ ∀ x, F x = inner ℝ w (T x) := by
  have hcongr (x y : E) (hxy : T x = T y) : F x = F y := by
    have h := hb (x - y)
    rwa [map_sub, map_sub, hxy, sub_self, norm_zero, mul_zero, abs_nonpos_iff,
      sub_eq_zero] at h
  obtain ⟨S,hS⟩ := T.rangeRestrict.exists_rightInverse_of_surjective T.range_rangeRestrict
  have hTS (y : LinearMap.range T) : T (S y) = (y : H) :=
    congrArg Subtype.val (LinearMap.congr_fun hS y)
  let f := F.comp S
  have hf (y : LinearMap.range T) : ‖f y‖ ≤ A * ‖y‖ := by
    rw [Real.norm_eq_abs]
    exact (hb (S y)).trans_eq (by rw [hTS]; rfl)
  obtain ⟨G,hG,hn⟩ := exists_extension_norm_eq (LinearMap.range T) (f.mkContinuous A hf)
  refine ⟨(InnerProductSpace.toDual ℝ H).symm G,?_,?_⟩
  · rw [LinearIsometryEquiv.norm_map, hn]
    exact f.mkContinuous_norm_le hA hf
  · intro x
    rw [InnerProductSpace.toDual_symm_apply]
    exact (hcongr x (S (T.rangeRestrict x)) (hTS (T.rangeRestrict x)).symm).trans
      (hG (T.rangeRestrict x)).symm

/-- A linear functional on compactly supported tests controlled by the L²
norm has a measurable representing density with the same norm bound. -/
theorem height_riesz {d : ℕ} {ν : Measure (Point d)} (hν : ν.Regular)
    (F : C_c(Point d, ℝ) →ₗ[ℝ] ℝ) {A : ℝ} (hA : 0 < A)
    (hF : ∀ f : C_c(Point d, ℝ), |F f| ≤ A * Real.sqrt (∫ p, (f p)^2 ∂ν)) :
    ∃ w : Point d → ℝ, Measurable w ∧ MemLp w 2 ν ∧ eLpNorm w 2 ν ≤ ENNReal.ofReal A ∧
      ∀ f : C_c(Point d, ℝ), F f = ∫ p, f p * w p ∂ν := by
  have hm (f : C_c(Point d, ℝ)) : MemLp f 2 ν :=
    f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport
  let T : C_c(Point d, ℝ) →ₗ[ℝ] Lp ℝ 2 ν :=
    { toFun := fun f => (hm f).toLp f
      map_add' := fun f g => MemLp.toLp_add (hm f) (hm g)
      map_smul' := fun c f => MemLp.toLp_const_smul c (hm f) }
  have hT (f : C_c(Point d, ℝ)) : ⇑(T f) =ᵐ[ν] f := (hm f).coeFn_toLp
  have hb (f : C_c(Point d, ℝ)) : |F f| ≤ A * ‖T f‖ := by
    have he : (∫ p, (f p)^2 ∂ν) = ‖T f‖^2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hT f] with p hp
      rw [hp, Real.inner_apply, sq]
    simpa only [he, Real.sqrt_sq (norm_nonneg _)] using hF f
  obtain ⟨w,hw,hrep⟩ := riesz_of_linear_bound T F hA.le hb
  refine ⟨w,(Lp.stronglyMeasurable w).measurable,Lp.memLp w,?_,?_⟩
  · rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_lt_top w).ne]
    exact ENNReal.ofReal_le_ofReal (by rwa [← Lp.norm_def])
  · intro f
    rw [hrep, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hT f] with p hp
    rw [hp, Real.inner_apply, mul_comm]

end Parabolic
