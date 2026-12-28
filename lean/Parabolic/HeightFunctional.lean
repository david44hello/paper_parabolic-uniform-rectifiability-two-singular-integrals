-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Inputs.Published
public import Parabolic.LimitKernel

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology CompactlySupported RealInnerProductSpace
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ : ℕ → Measure (Point d)} {ν : Measure (Point d)}
  {z : ℕ → Point d → ℝ} {A : ℝ}

private theorem height_test_memLp (hν : ν.Regular) (f : C_c(Point d, ℝ)) :
    MemLp f 2 ν :=
  f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport

/-- A compact test has a convergent L² norm under global weak convergence
because its square is itself a continuous compactly supported test. -/
theorem Inputs.WeakOn.tendsto_height_test_norm (hw : Inputs.WeakOn μ ν univ)
    (hμ : ∀ j, (μ j).Regular) (hν : ν.Regular) (f : C_c(Point d, ℝ)) :
    Tendsto (fun j => LimitKernel.N (μ j) f) atTop (𝓝 (LimitKernel.N ν f)) := by
  have hc : HasCompactSupport (fun p => f p ^ 2) := by
    simp only [sq]
    exact f.hasCompactSupport.mul_right
  have ht := (hw _ (f.continuous.pow 2) hc (subset_univ _)).sqrt
  rw [LimitKernel.norm_eq (height_test_memLp hν f)]
  refine ht.congr' (Eventually.of_forall fun j => ?_)
  exact (LimitKernel.norm_eq (height_test_memLp (hμ j) f)).symm

private theorem height_pairing_bound {ρ : Measure (Point d)} {g : Point d → ℝ}
    (hρ : ρ.Regular) (hg : MemLp g 2 ρ) (hA : 0 < A) (hub : eLpNorm g 2 ρ ≤ ENNReal.ofReal A)
    (f : C_c(Point d, ℝ)) :
    |∫ p, f p * g p ∂ρ| ≤ A * LimitKernel.N ρ f := by
  have hf := height_test_memLp hρ f
  rw [← LimitKernel.inner_eq hg hf]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [Lp.norm_toLp, Lp.norm_toLp]
  exact mul_le_mul_of_nonneg_right (ENNReal.toReal_le_of_le_ofReal hA.le hub)
    ENNReal.toReal_nonneg

/-- Uniform L² control on varying measures gives a single linear functional
on compactly supported tests along any prescribed ultrafilter extending atTop.
The temporary slack used for compactness disappears in the limit bound. -/
theorem height_functional (hμ : ∀ j, (μ j).Regular) (hν : ν.Regular)
    (hw : Inputs.WeakOn μ ν univ) (hZ : ∀ j, MemLp (z j) 2 (μ j))
    (hA : 0 < A) (hub : ∀ j, eLpNorm (z j) 2 (μ j) ≤ ENNReal.ofReal A)
    (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    ∃ F : C_c(Point d, ℝ) →ₗ[ℝ] ℝ,
      (∀ f, |F f| ≤ A * Real.sqrt (∫ p, (f p) ^ 2 ∂ν)) ∧
      ∀ f : C_c(Point d, ℝ), Tendsto (fun j => ∫ p, f p * z j p ∂μ j)
        (u : Filter ℕ) (𝓝 (F f)) := by
  have hi (j : ℕ) (f : C_c(Point d, ℝ)) : Integrable (fun p => f p * z j p) (μ j) :=
    (height_test_memLp (hμ j) f).integrable_mul (hZ j)
  let T : ℕ → C_c(Point d, ℝ) →ₗ[ℝ] ℝ := fun j =>
    { toFun := fun f => ∫ p, f p * z j p ∂μ j
      map_add' := by
        intro f g
        simp only [CompactlySupportedContinuousMap.add_apply, add_mul]
        exact integral_add (hi j f) (hi j g)
      map_smul' := by
        intro a f
        simp only [CompactlySupportedContinuousMap.smul_apply, RingHom.id_apply,
          smul_eq_mul, mul_assoc, integral_const_mul] }
  have hex (f : C_c(Point d, ℝ)) : ∃ t : ℝ, |t| ≤ A * LimitKernel.N ν f ∧
      Tendsto (fun j => T j f) (u : Filter ℕ) (𝓝 t) := by
    have hb (j) : |T j f| ≤ A * LimitKernel.N (μ j) f :=
      height_pairing_bound (hμ j) (hZ j) hA (hub j) f
    have ht := ((hw.tendsto_height_test_norm hμ hν f).const_mul A).mono_left hu
    let R := A * LimitKernel.N ν f + 1
    have he : ∀ᶠ j in (u : Filter ℕ), T j f ∈ Icc (-R) R := by
      filter_upwards [ht.eventually_lt_const (lt_add_one _)] with j hj
      exact abs_le.mp ((hb j).trans hj.le)
    obtain ⟨t, _, hl⟩ := (isCompact_Icc (a := -R) (b := R)).ultrafilter_le_nhds'
      (u.map (fun j => T j f)) (Ultrafilter.mem_map.mpr he)
    have hlim : Tendsto (fun j => T j f) (u : Filter ℕ) (𝓝 t) := hl
    exact ⟨t, le_of_tendsto_of_tendsto hlim.abs ht (Eventually.of_forall hb), hlim⟩
  choose L hL ht using hex
  let F : C_c(Point d, ℝ) →ₗ[ℝ] ℝ :=
    { toFun := L
      map_add' := fun f g => tendsto_nhds_unique (ht (f + g)) (by
        simpa only [map_add] using (ht f).add (ht g))
      map_smul' := fun a f => tendsto_nhds_unique (ht (a • f)) (by
        simpa only [map_smul, RingHom.id_apply] using (ht f).const_smul a) }
  refine ⟨F, ?_, ht⟩
  intro f
  rw [← LimitKernel.norm_eq (height_test_memLp hν f)]
  exact hL f

end Parabolic
