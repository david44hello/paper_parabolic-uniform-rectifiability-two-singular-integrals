-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Inputs.Published

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ : ℕ → Measure (Point d)} {ν ρ : Measure (Point d)}
  {F : Point d × Point d → ℝ} {K : Set (Point d)} {A : ℝ}

namespace KernelUniform

theorem section_compact (hK : IsCompact K) (hs : tsupport F ⊆ K ×ˢ K) (p : Point d) :
    HasCompactSupport (fun q => F (p,q)) := by
  apply HasCompactSupport.of_support_subset_isCompact hK
  intro q hq
  exact (hs (subset_tsupport F (show F (p,q) ≠ 0 from hq))).2

theorem integral_eq (ρ : Measure (Point d)) (hs : tsupport F ⊆ K ×ˢ K) (p : Point d) :
    (∫ q, F (p,q) ∂ρ) = ∫ q in K, F (p,q) ∂ρ := by
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro q hq
  by_contra hn
  exact hq (hs (subset_tsupport F hn)).2

theorem integral_zero (ρ : Measure (Point d)) (hs : tsupport F ⊆ K ×ˢ K)
    {p : Point d} (hp : p ∉ K) : (∫ q, F (p,q) ∂ρ) = 0 := by
  apply integral_eq_zero_of_ae
  refine Eventually.of_forall fun q => ?_
  by_contra hn
  exact hp (hs (subset_tsupport F hn)).1

/-- The modulus of the integral in its first variable costs just the mass of K. -/
theorem integral_dist_le (hρ : ρ.Regular) (hF : Continuous F)
    (hK : IsCompact K) (hs : tsupport F ⊆ K ×ˢ K) {p z : Point d} {η : ℝ}
    (hd : ∀ q ∈ K, dist (F (p,q)) (F (z,q)) ≤ η) :
    dist (∫ q, F (p,q) ∂ρ) (∫ q, F (z,q) ∂ρ) ≤ η * ρ.real K := by
  have hi (x : Point d) : IntegrableOn (fun q => F (x,q)) K ρ :=
    (hF.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hK
  rw [integral_eq ρ hs p, integral_eq ρ hs z, dist_eq_norm, ← integral_sub (hi p) (hi z)]
  apply norm_setIntegral_le_of_norm_le_const hK.measure_lt_top
  intro q hq
  simpa only [dist_eq_norm] using hd q hq

end KernelUniform

/-- The integrated kernel is a compactly supported continuous test for
each regular measure, with a common support bound. -/
theorem kernel_integral_properties (hρ : ρ.Regular) (hF : Continuous F)
    (hK : IsCompact K) (hs : tsupport F ⊆ K ×ˢ K) :
    Continuous (fun p => ∫ q, F (p,q) ∂ρ) ∧
    HasCompactSupport (fun p => ∫ q, F (p,q) ∂ρ) ∧
    ∀ p ∉ K, (∫ q, F (p,q) ∂ρ) = 0 := by
  refine ⟨?_,?_,fun _ hp => KernelUniform.integral_zero ρ hs hp⟩
  · simp_rw [KernelUniform.integral_eq ρ hs]
    exact continuous_parametric_integral_of_continuous (f := fun p q => F (p,q)) hF hK
  · apply HasCompactSupport.of_support_subset_isCompact hK
    exact fun p hp => by_contra fun hn => hp (KernelUniform.integral_zero ρ hs hn)

/-- Weak convergence is uniform over the sections of a fixed continuous
kernel supported in K × K. Outside K both integrals vanish identically. -/
theorem Inputs.WeakOn.kernel_uniform (hw : Inputs.WeakOn μ ν univ)
    (hμ : ∀ j, (μ j).Regular) (hν : ν.Regular)
    (hF : Continuous F) (hK : IsCompact K) (hs : tsupport F ⊆ K ×ˢ K)
    (hA : 0 < A) (hmass : ∀ j, μ j K ≤ ENNReal.ofReal A) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ∀ p : Point d,
      |(∫ q, F (p,q) ∂μ j) - ∫ q, F (p,q) ∂ν| ≤ ε := by
  intro ε hε
  let I := fun (ρ : Measure (Point d)) (p : Point d) => ∫ q, F (p,q) ∂ρ
  have hpos : 0 < A + ν.real K := add_pos_of_pos_of_nonneg hA measureReal_nonneg
  let η := (ε/2) / (A + ν.real K)
  have hη : 0 < η := div_pos (half_pos hε) hpos
  have hu := (hK.prod hK).uniformContinuousOn_of_continuous hF.continuousOn
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuousOn_iff.mp hu η hη
  obtain ⟨Z,hZ,hfin,hcover⟩ := hK.finite_cover_balls hδ
  have ht : ∀ᶠ j in atTop, ∀ z ∈ Z, dist (I (μ j) z) (I ν z) < ε/2 := by
    refine (eventually_all_finite hfin).mpr fun z _ => ?_
    have hc : Continuous (fun q => F (z,q)) :=
      hF.comp (continuous_const.prodMk continuous_id)
    have h := hw _ hc (KernelUniform.section_compact hK hs z) (subset_univ _)
    exact Metric.tendsto_nhds.mp h _ (half_pos hε)
  filter_upwards [ht] with j hj
  intro p
  by_cases hp : p ∈ K
  · obtain ⟨z,hz,hpz⟩ := mem_iUnion₂.mp (hcover hp)
    have hd (q) (hq : q ∈ K) : dist (F (p,q)) (F (z,q)) ≤ η := by
      have hdist : dist (p,q) (z,q) < δ := by
        simpa using (show dist p z < δ from hpz)
      exact (hmod (p,q) ⟨hp,hq⟩ (z,q) ⟨hZ hz,hq⟩ hdist).le
    have hm : (μ j).real K ≤ A := ENNReal.toReal_le_of_le_ofReal hA.le (hmass j)
    have hleft : dist (I (μ j) p) (I (μ j) z) ≤ η * A :=
      (KernelUniform.integral_dist_le (hμ j) hF hK hs hd).trans
        (mul_le_mul_of_nonneg_left hm hη.le)
    have hright : dist (I ν z) (I ν p) ≤ η * ν.real K := by
      rw [dist_comm]
      exact KernelUniform.integral_dist_le hν hF hK hs hd
    rw [← Real.dist_eq]
    calc
      _ ≤ dist (I (μ j) p) (I (μ j) z) +
          (dist (I (μ j) z) (I ν z) + dist (I ν z) (I ν p)) :=
        (dist_triangle _ _ _).trans (add_le_add le_rfl (dist_triangle _ _ _))
      _ ≤ η * A + (ε/2 + η * ν.real K) :=
        add_le_add hleft (add_le_add (hj z hz).le hright)
      _ = ε/2 + η * (A + ν.real K) := by ring
      _ = ε := by rw [show η * (A + ν.real K) = ε/2 from div_mul_cancel₀ _ hpos.ne',add_halves]
  · rw [KernelUniform.integral_zero (μ j) hs hp, KernelUniform.integral_zero ν hs hp,
      sub_zero, abs_zero]
    exact hε.le

end Parabolic
