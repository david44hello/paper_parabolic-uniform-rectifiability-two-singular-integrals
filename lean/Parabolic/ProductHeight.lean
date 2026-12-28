-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.KernelUniform

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ : ℕ → Measure (Point d)} {ν : Measure (Point d)}
  {F : Point d × Point d → ℝ} {K : Set (Point d)} {A M : ℝ}
  {l : Filter ℕ} {v : ℕ → Point d → ℝ} {w : Point d → ℝ}

/-- Replacing the inner measure costs the uniform kernel error times
the absolute first moment of the height on K. -/
theorem KernelUniform.weighted_dist_le {ρ : Measure (Point d)} {u : Point d → ℝ}
    {η : ℝ} (hρ : ρ.Regular) (hν : ν.Regular) (hF : Continuous F) (hK : IsCompact K)
    (hs : tsupport F ⊆ K ×ˢ K) (hu : Continuous u)
    (herr : ∀ p, |(∫ q, F (p,q) ∂ρ) - ∫ q, F (p,q) ∂ν| ≤ η) :
    dist (∫ p, (∫ q, F (p,q) ∂ρ) * u p ∂ρ) (∫ p, (∫ q, F (p,q) ∂ν) * u p ∂ρ) ≤
      η * ∫ p in K, |u p| ∂ρ := by
  have hi (σ : Measure (Point d)) (hσ : σ.Regular) :
      Integrable (fun p => (∫ q, F (p,q) ∂σ) * u p) ρ := by
    obtain ⟨hc,hcomp,_⟩ := kernel_integral_properties hσ hF hK hs
    exact (hc.mul hu).integrable_of_hasCompactSupport hcomp.mul_right
  have hout (p) (hp : p ∉ K) :
      (∫ q, F (p,q) ∂ρ) * u p - (∫ q, F (p,q) ∂ν) * u p = 0 := by
    rw [integral_zero ρ hs hp, integral_zero ν hs hp, sub_self]
  have ha : IntegrableOn (fun p => |u p|) K ρ := hu.abs.continuousOn.integrableOn_compact hK
  rw [dist_eq_norm, ← integral_sub (hi ρ hρ) (hi ν hν),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hout, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (ha.const_mul _) (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (herr p) (abs_nonneg _)

/-- Convergence of the product pairing with a varying height on the first
factor. The height tests may converge along any filter finer than atTop. -/
theorem Inputs.WeakOn.tendsto_product_height (hw : Inputs.WeakOn μ ν univ)
    (hμ : ∀ j, (μ j).Regular) (hν : ν.Regular)
    (hF : Continuous F) (hK : IsCompact K) (hs : tsupport F ⊆ K ×ˢ K)
    (hA : 0 < A) (hmass : ∀ j, μ j K ≤ ENNReal.ofReal A)
    (hl : l ≤ atTop) (hv : ∀ j, Continuous (v j)) (hM : 0 < M)
    (hbound : ∀ᶠ j in l, (∫ p in K, |v j p| ∂μ j) ≤ M)
    (htest : ∀ f : Point d → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun j => ∫ p, f p * v j p ∂μ j) l (𝓝 (∫ p, f p * w p ∂ν))) :
    Tendsto (fun j => ∫ p, (∫ q, F (p,q) ∂μ j) * v j p ∂μ j) l
      (𝓝 (∫ p, (∫ q, F (p,q) ∂ν) * w p ∂ν)) := by
  obtain ⟨hc,hcomp,_⟩ := kernel_integral_properties hν hF hK hs
  have hfixed := htest _ hc hcomp
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hη := div_pos (half_pos hε) hM
  have hunif := (hw.kernel_uniform hμ hν hF hK hs hA hmass _ hη).filter_mono hl
  filter_upwards [hunif, hbound, Metric.tendsto_nhds.mp hfixed _ (half_pos hε)]
    with j hj hb ht
  have he := KernelUniform.weighted_dist_le (hμ j) hν hF hK hs (hv j) hj
  have he' := he.trans (mul_le_mul_of_nonneg_left hb hη.le)
  rw [div_mul_cancel₀ _ hM.ne'] at he'
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt he' ht).trans_eq (add_halves ε))

end Parabolic
