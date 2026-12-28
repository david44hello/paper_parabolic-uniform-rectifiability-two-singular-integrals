-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Recenter
public import Parabolic.Retained

@[expose] public section
open MeasureTheory Filter
open scoped Classical
noncomputable section
namespace Parabolic.Odd

variable {d : ℕ}

/-- The coefficient of an adjacent pair of centers, summed over finer levels. -/
def coeff (μ : Measure (Point d)) (θ : ℤ → Point d → Point d → ℝ)
    (f : ℤ → Point d → ℝ) (b h : ℤ) (U V : Point d) : ℝ :=
  ∑ j ∈ Finset.Ico h b, ∫ x, θ h U x * θ (h - 1) V x * f j x ∂μ

/-- The coefficient of a center at the coarsest level. -/
def coarse (μ : Measure (Point d)) (θ : ℤ → Point d → Point d → ℝ)
    (f : ℤ → Point d → ℝ) (a b : ℤ) (U : Point d) : ℝ :=
  ∑ j ∈ Finset.Ico a b, ∫ x, θ a U x * f j x ∂μ

/-- Telescope the projections of the remaining tail at each level. -/
private theorem projection_telescope {a b : ℤ} (hab : a < b) (P : ℤ → ℤ → ℝ) :
    (∑ j ∈ Finset.Ico a b, P j j) =
      (∑ j ∈ Finset.Ico a b, P a j) +
      ∑ h ∈ Finset.Ico (a + 1) b, ∑ j ∈ Finset.Ico h b,
        (P h j - P (h - 1) j) := by
  let F (h : ℤ) := ∑ j ∈ Finset.Ico h b, P (h - 1) j
  have hI (h : ℤ) (hh : h < b) :
      Finset.Ico h b = insert h (Finset.Ico (h + 1) b) := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  have hn (h : ℤ) : h ∉ Finset.Ico (h + 1) b := by
    simp only [Finset.mem_Ico]
    omega
  have hsplit (h : ℤ) (hh : h < b) :
      (∑ j ∈ Finset.Ico h b, P h j) = P h h + F (h + 1) := by
    rw [hI h hh, Finset.sum_insert (hn h)]
    simp only [F, add_sub_cancel_right]
  have hstep (h : ℤ) (hh : h ∈ Finset.Ico (a + 1) b) :
      (∑ j ∈ Finset.Ico h b, (P h j - P (h - 1) j)) =
        P h h + (F (h + 1) - F h) := by
    rw [Finset.sum_sub_distrib, hsplit h (Finset.mem_Ico.mp hh).2, add_sub_assoc]
  have hb : F b = 0 := by simp [F]
  rw [hsplit a hab, Finset.sum_congr rfl hstep, Finset.sum_add_distrib,
    Retained.telescope F (show a + 1 ≤ b by omega), hb,
    hI a hab, Finset.sum_insert (hn a)]
  ring

/-- Expand an adjacent projection difference using both partitions.
The partitions need only reproduce the given function almost everywhere. -/
private theorem projection_step {μ : Measure (Point d)}
    {S T : Finset (Point d)} {p q : Point d → Point d → ℝ} {g : Point d → ℝ}
    (u v : Point d → ℝ)
    (hp : ∀ᵐ y ∂μ, (∑ U ∈ S, p U y) * g y = g y)
    (hq : ∀ᵐ y ∂μ, (∑ V ∈ T, q V y) * g y = g y)
    (hip : ∀ U ∈ S, Integrable (fun y => p U y * g y) μ)
    (hiq : ∀ V ∈ T, Integrable (fun y => q V y * g y) μ)
    (hipq : ∀ U ∈ S, ∀ V ∈ T,
      Integrable (fun y => p U y * q V y * g y) μ) :
    (∑ U ∈ S, (∫ y, p U y * g y ∂μ) * u U) -
      (∑ V ∈ T, (∫ y, q V y * g y ∂μ) * v V) =
      ∑ U ∈ S, ∑ V ∈ T, (∫ y, p U y * q V y * g y ∂μ) * (u U - v V) := by
  have hi₁ (U) (hU : U ∈ S) :
      Integrable (fun y => p U y * g y * u U) μ :=
    (hip U hU).mul_const _
  have hi₂ (V) (hV : V ∈ T) :
      Integrable (fun y => q V y * g y * v V) μ :=
    (hiq V hV).mul_const _
  have hi₃ (U) (hU : U ∈ S) (V) (hV : V ∈ T) :
      Integrable (fun y => p U y * q V y * g y * (u U - v V)) μ :=
    (hipq U hU V hV).mul_const _
  have he :
      (fun y => (∑ U ∈ S, p U y * g y * u U) -
        ∑ V ∈ T, q V y * g y * v V) =ᵐ[μ]
      (fun y => ∑ U ∈ S, ∑ V ∈ T, p U y * q V y * g y * (u U - v V)) := by
    filter_upwards [hp, hq] with y hyp hyq
    simp only [mul_sub, Finset.sum_sub_distrib]
    refine congrArg₂ (fun r s : ℝ => r - s) ?_ ?_
    · refine Finset.sum_congr rfl fun U _ => ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum,
        mul_assoc (p U y) _ (g y), hyq]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun V _ => ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul,
        mul_comm _ (q V y), mul_assoc (q V y) _ (g y), hyp]
  have h := integral_congr_ae he
  rw [integral_sub (integrable_finsetSum S hi₁) (integrable_finsetSum T hi₂),
    integral_finsetSum S hi₁, integral_finsetSum T hi₂,
    integral_finsetSum S (fun U hU => integrable_finsetSum T (hi₃ U hU))] at h
  simp only [integral_mul_const] at h
  refine h.trans (Finset.sum_congr rfl fun U hU => ?_)
  rw [integral_finsetSum T (hi₃ U hU)]
  simp only [integral_mul_const]

/-- Finite decomposition of the antisymmetric contribution into recentered
terms, the coarsest projection and adjacent differences of corrections. -/
theorem anti_decomposition {μ : Measure (Point d)} {a b : ℤ}
    {J : ℤ → Finset (Point d)} {θ : ℤ → Point d → Point d → ℝ}
    {f : ℤ → Point d → ℝ} (ζ : ℤ → Point d → Point d → ℝ)
    (hab : a < b)
    (hpart : ∀ h ∈ Finset.Ico a b, ∀ᵐ x ∂μ, ∀ j ∈ Finset.Ico a b,
      (∑ U ∈ J h, θ h U x) * f j x = f j x)
    (hi : ∀ h ∈ Finset.Ico a b, ∀ U ∈ J h, ∀ j ∈ Finset.Ico h b,
      Integrable (fun x => θ h U x * f j x) μ)
    (hi₂ : ∀ h ∈ Finset.Ico (a + 1) b, ∀ U ∈ J h, ∀ V ∈ J (h - 1),
      ∀ j ∈ Finset.Ico h b,
        Integrable (fun x => θ h U x * θ (h - 1) V x * f j x) μ) :
    ∀ᵐ x ∂μ, (∑ j ∈ Finset.Ico a b, f j x) =
      (∑ j ∈ Finset.Ico a b, ∑ U ∈ J j,
        recentered (fun y => θ j U y * f j y)
          (∫ y, θ j U y * f j y ∂μ) (ζ j U) x) +
      (∑ U ∈ J a, coarse μ θ f a b U * ζ a U x) +
      ∑ h ∈ Finset.Ico (a + 1) b, ∑ U ∈ J h, ∑ V ∈ J (h - 1),
        coeff μ θ f b h U V * (ζ h U x - ζ (h - 1) V x) := by
  have hall : ∀ᵐ x ∂μ, ∀ h ∈ Finset.Ico a b, ∀ j ∈ Finset.Ico a b,
      (∑ U ∈ J h, θ h U x) * f j x = f j x :=
    (eventually_all_finset (Finset.Ico a b)).mpr hpart
  filter_upwards [hall] with x hx
  let P (h j : ℤ) := ∑ U ∈ J h, (∫ y, θ h U y * f j y ∂μ) * ζ h U x
  have hbase : (∑ j ∈ Finset.Ico a b, P a j) =
      ∑ U ∈ J a, coarse μ θ f a b U * ζ a U x := by
    unfold P
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [coarse, Finset.sum_mul]
  have hdiff (h : ℤ) (hh : h ∈ Finset.Ico (a + 1) b) :
      (∑ j ∈ Finset.Ico h b, (P h j - P (h - 1) j)) =
        ∑ U ∈ J h, ∑ V ∈ J (h - 1),
          coeff μ θ f b h U V * (ζ h U x - ζ (h - 1) V x) := by
    obtain ⟨hah, hhb⟩ := Finset.mem_Ico.mp hh
    have hf : h ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨by omega, hhb⟩
    have hc : h - 1 ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hstep (j : ℤ) (hj : j ∈ Finset.Ico h b) :
        P h j - P (h - 1) j =
          ∑ U ∈ J h, ∑ V ∈ J (h - 1),
            (∫ y, θ h U y * θ (h - 1) V y * f j y ∂μ) *
              (ζ h U x - ζ (h - 1) V x) := by
      obtain ⟨hhj, hjb⟩ := Finset.mem_Ico.mp hj
      have hj₀ : j ∈ Finset.Ico a b := Finset.mem_Ico.mpr ⟨by omega, hjb⟩
      have hj₁ : j ∈ Finset.Ico (h - 1) b := Finset.mem_Ico.mpr ⟨by omega, hjb⟩
      exact projection_step (μ := μ) (S := J h) (T := J (h - 1))
        (p := θ h) (q := θ (h - 1)) (g := f j)
        (fun U => ζ h U x) (fun V => ζ (h - 1) V x)
        ((hpart h hf).mono fun y hy => hy j hj₀)
        ((hpart (h - 1) hc).mono fun y hy => hy j hj₀)
        (fun U hU => hi h hf U hU j hj)
        (fun V hV => hi (h - 1) hc V hV j hj₁)
        (fun U hU V hV => hi₂ h hh U hU V hV j hj)
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun V _ => ?_
    rw [coeff, Finset.sum_mul]
  have hdiag := projection_telescope hab P
  rw [hbase, Finset.sum_congr rfl hdiff] at hdiag
  rw [add_assoc, ← hdiag]
  simp only [P, recentered, Finset.sum_sub_distrib, sub_add_cancel]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← Finset.sum_mul, hx j hj j hj]

end Parabolic.Odd
