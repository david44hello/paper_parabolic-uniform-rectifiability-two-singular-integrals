-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.LocalScalar
public import Parabolic.FitCap
public import Parabolic.Zeta

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Parabolic
variable {n k : ℕ} {s C : ℝ}

/-- Simultaneous single-ball estimates for the scalar piece and its primitive. -/
theorem profile_pair (n : ℕ) (s : ℝ) (B : ℝ) (N : ℕ) :
    let δ := groupDiff n
    ∃ D : ℝ, 0 < D ∧ ∀ (μ : Measure (Point (n+n))) [IsLocallyFiniteMeasure μ]
      (k : ℕ) (r e : ℝ), 0 < r → 0 ≤ e → ∀ U y, y ∈ ball δ U r →
      Inputs.PlaneFit δ μ k s y r e →
      ∀ (J : Finset (Point (n+n))) (E : Set (Point (n+n))) (θ τ : Point (n+n) → Point (n+n) → ℝ),
        TimePartition δ J E r B N θ τ → U ∈ J →
        let H := localScalar μ s r θ τ U
        (∀ x, |H x| ≤ D * e) ∧
        (∀ x y, |H x - H y| ≤ D * e / r * gauge (δ x y)) ∧
        |∫ x, H x ∂μ| ≤ D * r^s * e^2 := by
  intro δ
  obtain ⟨A,hA,ha⟩ := (primitive_profile (d := n+n) s).compare s
  obtain ⟨A',hA',ha'⟩ := (scalar_profile (d := n+n) s).compare s
  have hmax := add_pos hA hA'
  have hd := TimePartition.multiplyConstant_pos hmax B N
  refine ⟨_,hd,?_⟩
  intro μ _ k r e hr he U y hy hfit J E θ τ h hu H
  obtain ⟨hf,hfl⟩ := ha μ k r e hr U y hy hfit
  obtain ⟨hg,hgl⟩ := ha' μ k r e hr U y hy hfit
  have h₁ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (a := A) hA'.le) he
  have h₂ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (a := A') hA.le) he
  obtain ⟨_,hsize,hlip⟩ := h.local_multiply hu hr hmax he
    (F := groupConv μ (dilated s r (scalarPrimitive s)))
    (G := groupConv μ (dilated s r (scalarUnit s)))
    (fun x hx => (hf x hx).trans h₁) (fun x hx => (hg x hx).trans h₂)
    (fun x hx z hz => (hfl x hx z hz).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right h₁ hr.le) (gauge_nonneg _)))
    (fun x hx z hz => (hgl x hx z hz).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right h₂ hr.le) (gauge_nonneg _)))
  exact ⟨hsize,hlip,h.scalar_mean hu hr hy hfit hd.le he hlip⟩

/-- The coefficient is capped before centering. The cap uses the trivial
zero-density competitor and the actual growth constant of the measure. -/
theorem local_scalar_estimate (n : ℕ) (hs : 0 < s) (hC : 0 < C) (B : ℝ) (N : ℕ) :
    let δ := groupDiff n
    ∃ W : ℝ, 0 < W ∧ ∀ W' ≥ W, ∀ μ : Measure (Point (n+n)), ADR δ s C μ →
      ∀ (k : ℕ) (r e : ℝ), 0 < r → Below δ μ r → 0 ≤ e →
      ∀ U ∈ μ.support, ∀ y ∈ μ.support ∩ ball δ U r,
      Inputs.PlaneFit δ μ k s y r e →
      ∀ (J : Finset (Point (n+n))) (E : Set (Point (n+n))) (θ τ : Point (n+n) → Point (n+n) → ℝ),
        TimePartition δ J E r B N θ τ → U ∈ J →
        let H := localScalar μ s r θ τ U
        RecenterData δ μ U (closedBall δ U (2*r)) s W' r (min e 1)
          (∫ x, H x ∂μ) H (normalizedZeta δ μ U r) := by
  intro δ
  obtain ⟨T,hT,hcap⟩ := exists_planeFit_cap_of_adr n hs.le hC
  obtain ⟨D,hD,hbound⟩ := profile_pair n s B N
  obtain ⟨W,hW,hZ⟩ := (group_homogeneous n).exists_recenterData (group_triangle n)
    gauge_groupDiff_comm hs.le hC (D * T^2)
  refine ⟨W,hW,?_⟩
  intro W' hW' μ hμ k r e hr hb he U hu y hy hfit J E θ τ h hU H
  have := hμ.regular
  have ht := zero_lt_one.trans_le hT
  have hm := le_min he zero_le_one
  have hf := hcap μ hμ y hy.1 r hr e he k hfit
  obtain ⟨hsize,hlip,hmean⟩ := hbound μ k r _ hr (mul_nonneg ht.le hm) U y hy.2 hf J E θ τ h hU
  have hc : Continuous H := NetPartition.continuous_of_gauge_lip (group_homogeneous n) hlip
  have hle : D * (T * min e 1) ≤ D * T^2 * min e 1 := by
    rw [← mul_assoc, sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right ht.le hT) hD.le) hm
  refine hZ W' hW' μ hμ U hu r hr hb _ ⟨hm,min_le_right _ _⟩ H hc.measurable
    (fun _ hx => (h.scalar_support hU μ s) (subset_tsupport H hx))
    (fun x => (hsize x).trans hle)
    (fun x z => (hlip x z).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hle hr.le) (gauge_nonneg _))) ?_
  exact hmean.trans_eq (by ring)

end Parabolic
