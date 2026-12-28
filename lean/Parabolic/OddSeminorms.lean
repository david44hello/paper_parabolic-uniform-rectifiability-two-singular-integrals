-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddCoordinates
public import Parabolic.OddRaw

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

open scoped ContDiff
namespace Odd
variable {d j : ℕ} {s r : ℝ} {K : Point d → ℝ}

/-- Coordinate derivative estimates. Each spatial slot contributes one
power of the gauge, and each time slot contributes two. -/
def CoordinateBounds (s : ℝ) (K : Point d → ℝ) : Prop :=
  ∀ j : ℕ, ∀ i : Fin j → Option (Fin d), ∃ A : ℝ, ∀ p : Point d, p ≠ 0 →
    gauge p ^ s * (∏ l, coordScale (gauge p) (i l)) *
      |iteratedFDeriv ℝ j K p (fun l => unitCoord d (i l))| ≤ A

theorem coordScale_pos (hr : 0 < r) (i : Option (Fin d)) : 0 < coordScale r i := by
  cases i <;> simp only [coordScale] <;> positivity

private theorem coordScale_bound {u : ℝ} (hr : 0 < r) (hu : r ≤ 2*u)
    (i : Option (Fin d)) : coordScale r i ≤ 4 * coordScale u i := by
  have hu' : 0 < u := by linarith
  cases i <;> simp only [coordScale]
  · nlinarith
  · linarith

private theorem coordScale_prod (i : Fin j → Option (Fin d)) {u : ℝ}
    (hs : 0 < s) (hr : 0 < r) (hu : r ≤ 2*u) :
    r ^ s * (∏ l, coordScale r (i l)) ≤
      2 ^ s * 4 ^ j * (u ^ s * ∏ l, coordScale u (i l)) := by
  have hu' : 0 < u := by linarith
  calc
    _ ≤ (2*u)^s * ∏ l, (4 * coordScale u (i l)) :=
      mul_le_mul (Real.rpow_le_rpow hr.le hu hs.le)
        (Finset.prod_le_prod₀ (fun l _ => (coordScale_pos hr _).le)
          (fun l _ => coordScale_bound hr hu _))
        (Finset.prod_nonneg fun l _ => (coordScale_pos hr _).le) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow (by norm_num) hu'.le, Finset.prod_mul_distrib]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring

theorem coordinate_to_annulus (hs : 0 < s)
    (hsmooth : ContDiffOn ℝ ∞ K ({0}ᶜ : Set (Point d))) (h : CoordinateBounds s K) :
    ∃ B : ℕ → ℝ, ∀ j r, 0 < r → ∀ z : Point d, gauge z ∈ Icc (1/2) 2 →
      ‖iteratedFDeriv ℝ j (fun w => r ^ s * K (scale r w)) z‖ ≤ B j := by
  choose A hA using h
  let T := fun j => ∑ i, |A j i|
  refine ⟨fun j => ((d:ℝ)+1)^j * (2 ^ s * 4 ^ j * T j), ?_⟩
  intro j r hr z hz
  have hu : r ≤ 2 * gauge (scale r z) := by
    rw [gauge_scale hr]
    nlinarith [hz.1]
  have hn : scale r z ≠ 0 := by
    intro he
    rw [he, gauge_zero] at hu
    linarith
  have hc : ContDiffAt ℝ j K (scale r z) :=
    (hsmooth.contDiffAt (isOpen_compl_singleton.mem_nhds hn)).of_le (by simp)
  have ht : 0 ≤ T j := Finset.sum_nonneg fun i _ => abs_nonneg _
  apply coord_norm_bound _ _ (by positivity)
  intro i
  rw [iteratedFDeriv_mul_scale_unitCoord _ _ _ _ hc, abs_mul, abs_of_pos
    (mul_pos (Real.rpow_pos_of_pos hr _) (Finset.prod_pos fun _ _ => coordScale_pos hr _))]
  refine (mul_le_mul_of_nonneg_right (coordScale_prod i hs hr hu) (abs_nonneg _)).trans ?_
  rw [mul_assoc (2^s * 4^j)]
  exact mul_le_mul_of_nonneg_left ((hA j i _ hn).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun i => |A j i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i))))
    (by positivity)

private theorem unitCoord_norm (d : ℕ) (i : Option (Fin d)) : ‖unitCoord d i‖ = 1 := by
  cases i <;> simp [unitCoord, Prod.norm_def, EuclideanSpace.single, PiLp.norm_single]

theorem coordinate_of_oddClass {B : ℕ → ℝ} (hK : OddClass s B K) :
    CoordinateBounds s K := by
  intro j i
  refine ⟨B j, ?_⟩
  intro p hp
  let r := gauge p
  let z := scale r⁻¹ p
  have hr : 0 < r := (gauge_nonneg _).lt_of_ne (Ne.symm (mt (gauge_eq_zero_iff p).mp hp))
  have he : scale r z = p := scale_scale_inv hr _
  have hz : gauge z ∈ Icc (1/2) 2 := by
    rw [show gauge z = 1 by
      unfold z
      rw [gauge_scale (inv_pos.mpr hr), show gauge p = r from rfl, inv_mul_cancel₀ hr.ne']]
    constructor <;> norm_num
  have hc : ContDiffAt ℝ j K (scale r z) := by
    rw [he]
    exact (hK.2.1.contDiffAt (isOpen_compl_singleton.mem_nhds hp)).of_le (by simp)
  have h := (iteratedFDeriv ℝ j (fun w => r^s * K (scale r w)) z).le_opNorm
    (fun l => unitCoord d (i l))
  simp only [unitCoord_norm, Finset.prod_const_one, mul_one, Real.norm_eq_abs] at h
  have h' := h.trans (hK.2.2 j r hr z hz)
  rw [iteratedFDeriv_mul_scale_unitCoord _ _ _ _ hc, he, abs_mul, abs_of_pos
    (mul_pos (Real.rpow_pos_of_pos hr _) (Finset.prod_pos fun _ _ => coordScale_pos hr _))] at h'
  exact h'

/-- At positive exponent the rescaled derivative condition agrees with
the coordinate inequalities, including all mixed space and time derivatives. -/
theorem oddClass_iff_coordinates (hs : 0 < s) :
    (∃ B, OddClass s B K) ↔
    (∀ x t, (x,t) ≠ (0 : Point d) → K (-x,t) = -K (x,t)) ∧
      ContDiffOn ℝ ∞ K ({0}ᶜ : Set (Point d)) ∧ CoordinateBounds s K := by
  constructor
  · rintro ⟨_,h⟩
    exact ⟨h.1,h.2.1,coordinate_of_oddClass h⟩
  · rintro ⟨ho,hc,h⟩
    obtain ⟨B,hB⟩ := coordinate_to_annulus hs hc h
    exact ⟨B,ho,hc,hB⟩

end Odd

end Parabolic
