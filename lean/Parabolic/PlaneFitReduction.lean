-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddDescent
public import Parabolic.HOddSelected
public import Parabolic.LocalScalar

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

/-- Recover regularity on the original space by measuring compact images.
Support balls and the diameter condition pull back with no change of scale. -/
theorem ADR.of_lifted {d : ℕ} {s C : ℝ} {ν : Measure (Point d)}
    (h : ADR (groupDiff d) s C (Parabolic.lifted ν)) : ADR par s C ν := by
  have he := (subgroup_isometry d).isClosedEmbedding
  have : (Parabolic.lifted ν).Regular := h.regular
  have : IsFiniteMeasureOnCompacts ν := by
    constructor
    intro K hK
    have hfin : Parabolic.lifted ν (subgroup d '' K) < ∞ :=
      (hK.image he.continuous).measure_lt_top
    rwa [Parabolic.lifted, he.measurableEmbedding.map_apply,
      preimage_image_eq _ he.injective] at hfin
  refine ⟨by infer_instance, (below_lifted ν 0).mp h.diameter, h.positive, ?_⟩
  intro p hp r hr hD
  have hp' : subgroup d p ∈ (Parabolic.lifted ν).support := by
    rw [support_lifted]
    exact mem_image_of_mem _ hp
  have hb := h.bounds _ hp' r hr ((below_lifted ν r).mpr hD)
  rwa [Parabolic.lifted, he.measurableEmbedding.map_apply, subgroup_ball] at hb

/-- Restrict the fitting test to the inner ball and write the plane
integral in its spatial and time coordinates. -/
theorem Odd.Fits.planeFit {n k : ℕ} {μ : Measure (Point (n+n))}
    {s r A e c : ℝ} {x : Point (n+n)} {a : Space (n+n)}
    {P : Space k →ₗᵢ[ℝ] Space (n+n)}
    (h : Odd.Fits (groupDiff n) μ s x r 200 A e a P c) (hr : 0 < r) :
    Inputs.PlaneFit (groupDiff n) μ k s x r e := by
  refine ⟨a, P, c, h.1, ?_⟩
  intro f B hB hf hs hl
  have hsub : ball (groupDiff n) x (100 * r) ⊆ ball (groupDiff n) x (200 * r) :=
    fun y hy => (show gauge (groupDiff n x y) < 100 * r from hy).trans (by linarith)
  have hk : HasCompactSupport f :=
    (compact_group_ball x (by positivity : 0 < 100 * r)).of_isClosed_subset
      (isClosed_tsupport f) (fun y hy => (show gauge (groupDiff n x y) < 100 * r from hs hy).le)
  rw [← vertical_integral a P hf hk]
  exact h.2.2.2 f hf (hs.trans hsub) B hB hl

/-- On the lifted family we can choose a minimizing plane inside the
subgroup, then use the prescribed fit for that particular minimizer. -/
theorem fitted_lifts {d k : ℕ} (hk : k < d)
    (hc : Inputs.CaoBestOn d k (range (lifted (d := d)))) :
    Inputs.Cao43_44On d k (range (lifted (d := d))) := by
  unfold Inputs.Cao43_44On
  intro δ s hd hkd C M hC hM
  obtain ⟨L, A, hL, hA, hfit⟩ := hc hd hkd C M hC hM
  refine ⟨10 * L, A, by linarith, zero_lt_one.trans_le hA, ?_⟩
  rintro _ ⟨ν, rfl⟩ hν hsq
  obtain ⟨e, he, henergy⟩ := hfit (lifted ν) (mem_range_self ν) hν hsq
  refine ⟨e, ?_, henergy⟩
  intro i hi x hx
  rw [support_lifted] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨hn, hbest⟩ := he i hi (subgroup d p) (by rw [support_lifted]; exact mem_image_of_mem _ hp)
  have hL₀ : 0 < L := by linarith
  obtain ⟨a, P, hmin⟩ := Odd.exists_lifted_minimizer (ADR.of_lifted hν) hk.le p
    (mul_pos hL₀ (dyadic_pos i))
  obtain ⟨c, h⟩ := hbest _ _ hmin
  exact ⟨hn, h.planeFit (dyadic_pos i)⟩

/-- For the full group the stronger premise already supplies a plane
at each retained center. The error function and its packing bound persist. -/
theorem fitted_group {n k : ℕ} (hc : Inputs.CaoFits n k) :
    Inputs.Cao43_44On n k univ := by
  unfold Inputs.Cao43_44On
  intro δ s hn hk C M hC hM
  obtain ⟨L, A, hL, hA, hfit⟩ := hc hn hk C M hC hM
  refine ⟨10 * L, A, by linarith, zero_lt_one.trans_le hA, ?_⟩
  intro μ _ hμ hsq
  obtain ⟨e, he, henergy⟩ := hfit μ hμ hsq
  refine ⟨e, ?_, henergy⟩
  intro i hi x hx
  obtain ⟨hnn, a, P, c, h⟩ := he i hi x hx
  exact ⟨hnn, h.planeFit (dyadic_pos i)⟩

end Parabolic
