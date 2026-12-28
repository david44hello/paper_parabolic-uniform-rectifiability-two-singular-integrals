-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeatRigidity

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {k : ℕ} {v : Point k → ℝ} {s C γ : ℝ}

theorem height_measurable_of_local_norm
    (hf : ∀ R : ℝ, 1 ≤ R → MemLp v 2 (volume.restrict (ball par 0 R))) :
    AEStronglyMeasurable v volume := by
  let U := fun n : ℕ => ball par (0 : Point k) ((n:ℝ)+1)
  have he : (⋃ n, U n) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨n,hn⟩ := exists_nat_gt (gauge (par 0 x))
    exact mem_iUnion.mpr ⟨n, show gauge (par 0 x) < (n:ℝ)+1 by linarith⟩
  have hm (n) : AEStronglyMeasurable v (volume.restrict (U n)) :=
    (hf _ (le_add_of_nonneg_left (Nat.cast_nonneg n))).aestronglyMeasurable
  have h := aestronglyMeasurable_iUnion_iff.mpr hm
  rwa [he,Measure.restrict_univ] at h

/-- Lemma 5.2 with the L² norm growth, valid also for k = 0. Local
square integrability supplies a measurable representative. -/
theorem plane_rigidity (hs : s = (k:ℝ)+2) (hc : 0 < C)
    (hγ : 0 < γ) (hγ' : γ < 1)
    (hg : ∀ R : ℝ, 1 ≤ R → MemLp v 2 (volume.restrict (ball par 0 R)) ∧
      eLpNorm v 2 (volume.restrict (ball par 0 R)) ≤ ENNReal.ofReal (C*R^(s/2+1+γ)))
    (he : compactHeatEquation v) :
    ∃ (L : Space k →L[ℝ] ℝ) (a : ℝ), v =ᵐ[volume] fun p => L p.1 + a := by
  have hm := height_measurable_of_local_norm (fun R hR => (hg R hR).1)
  let u := hm.mk v
  have hu : v =ᵐ[volume] u := hm.ae_eq_mk
  have he' : compactHeatEquation u := by
    intro ψ hψ hcomp hz
    refine Eq.trans (integral_congr_ae ?_) (he ψ hψ hcomp hz)
    filter_upwards [hu] with p hp
    rw [hp]
  have hsq (R : ℝ) (hR : 1 ≤ R) :
      (∫⁻ p in ball par 0 R, ENNReal.ofReal ((u p)^2) ∂volume) ≤
        ENNReal.ofReal (C^2*R^(s+2+2*γ)) := by
    obtain ⟨hf,hf'⟩ := hg R hR
    have hv : MemLp u 2 (volume.restrict (ball par 0 R)) :=
      MemLp.ae_eq (ae_restrict_of_ae hu) hf
    have h := pow_le_pow_left₀ zero_le hf' 2
    rw [eLpNorm_congr_ae (ae_restrict_of_ae hu),eLpNorm_two_sq_eq_ofReal_integral hv,
      ofReal_integral_eq_lintegral_ofReal hv.integrable_sq (Eventually.of_forall fun _ => sq_nonneg _),
      ← ENNReal.ofReal_pow (by positivity),mul_pow, ← Real.rpow_mul_natCast (by linarith : 0 ≤ R),
      show (s/2+1+γ) * ((2:ℕ):ℝ) = s+2+2*γ by push_cast; ring] at h
    exact h
  obtain ⟨L,a,ha⟩ := heat_affine_rigidity hs (sq_pos_of_pos hc) hγ hγ'
    hm.stronglyMeasurable_mk.measurable hsq he'
  exact ⟨L,a,hu.trans ha⟩

end Parabolic
