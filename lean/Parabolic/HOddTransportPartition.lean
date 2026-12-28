-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddGrid
public import Parabolic.OddPlane
public import Parabolic.OddTransportLip
public import Parabolic.HOddGrid
public import Parabolic.HOddPlane
public import Parabolic.HOddTransportLip
public import Parabolic.HOddDimension

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Classical
noncomputable section
namespace Parabolic.Odd.Heis

variable {n k N : ℕ} {μ : Measure (Point (n+n))}
  {s A B B' C R t : ℝ} {p U : Point (n+n)} {I : Finset ℤ}
  {h l : ℤ} {g H : Point (n+n) → ℝ}

theorem transport_partition (G : LocalGrid μ k s A B N p R I)
    (hμ : ADR (groupDiff n) s C μ) (hh : h ∈ I) (hl : l ∈ I) (hhl : h ≤ l)
    (ht : 0 < t) (htl : t ≤ dyadicRadius l / 2)
    (_hU : U ∈ G.J h) (hpU : gauge ((groupDiff n) p U) ≤ R / 2)
    (hg : Test (dyadicRadius h) B' g)
    (hgs : Function.support g ⊆ closedBall (groupDiff n) U (2 * dyadicRadius h))
    (hH : Continuous H) (hvan : ∀ z, 4 ≤ gauge z → H z = 0) :
    (∫ x, ∫ y, transport s (dyadicRadius l / 2) t g H x y ∂μ ∂μ) -
      (∫ x, ∫ y, transport s (dyadicRadius l) t g H x y ∂μ ∂μ) =
    ∑ W ∈ (G.J l).filter (fun W => gauge ((groupDiff n) U W) ≤ 12 * dyadicRadius h),
      ∫ x, ∫ y, G.θ l W x *
        (transport s (dyadicRadius l / 2) t g H x y -
          transport s (dyadicRadius l) t g H x y) ∂μ ∂μ := by
  have : μ.Regular := hμ.regular
  let r := dyadicRadius l
  have hr : r ≤ dyadicRadius h := Retained.radius_anti hhl
  have hhalf : r / 2 ≤ r := by
    linarith only [show 0 < r from Retained.radius_pos l]
  let S := closedBall (groupDiff n) U (10 * dyadicRadius h)
  let J := (G.J l).filter (fun W => gauge ((groupDiff n) U W) ≤ 12 * dyadicRadius h)
  let T (u : ℝ) := Function.uncurry (transport s u t g H)
  let D (z : Point (n+n) × Point (n+n)) := T (r / 2) z - T r z
  let Q (W : Point (n+n)) (z : Point (n+n) × Point (n+n)) := G.θ l W z.1 * D z
  have hK : IsCompact S := isCompact_closedBall_group U (10 * dyadicRadius h)
  have hint (F : Point (n+n) × Point (n+n) → ℝ) (hF : Continuous F)
      (hs : Function.support F ⊆ S ×ˢ S) : Integrable F (μ.prod μ) :=
    hF.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (hK.prod hK) hs)
  have hcont (u : ℝ) : Continuous (T u) :=
    continuous_transport s u t hH hg.continuous
  have hsupp (u : ℝ) (hu : t ≤ u) (hur : u ≤ r) :
      Function.support (T u) ⊆ S ×ˢ S := by
    intro z hz
    exact (transport_support hvan hgs ht hu (hur.trans hr)
      (s := s) (p := z.1) (q := z.2) hz).2
  have hf := hsupp (r / 2) htl hhalf
  have hc := hsupp r (htl.trans hhalf) le_rfl
  have hi₁ := hint (T (r / 2)) (hcont (r / 2)) hf
  have hi₂ := hint (T r) (hcont r) hc
  have hDc : Continuous D := (hcont (r / 2)).sub (hcont r)
  have hD : Function.support D ⊆ S ×ˢ S := by
    intro z hz
    change T (r / 2) z - T r z ≠ 0 at hz
    by_cases hzero : T (r / 2) z = 0
    · have hn : T r z ≠ 0 := by
        intro he
        exact hz (by rw [hzero, he, sub_self])
      exact hc hn
    exact hf hzero
  have hiQ (W : Point (n+n)) (hW : W ∈ J) : Integrable (Q W) (μ.prod μ) := by
    have hθ := (G.test l hl W (Finset.mem_filter.mp hW).1).continuous
    refine hint (Q W) ((hθ.comp continuous_fst).mul hDc) ?_
    intro z hz
    change G.θ l W z.1 * D z ≠ 0 at hz
    exact hD (show D z ≠ 0 from right_ne_zero_of_mul hz)
  have hsum (x : Point (n+n)) (hx : x ∈ μ.support) (hxS : x ∈ S) :
      ∑ W ∈ J, G.θ l W x = 1 := by
    have hUx : gauge ((groupDiff n) U x) ≤ 10 * dyadicRadius h := hxS
    have hpx : gauge ((groupDiff n) p x) ≤ R := by
      linarith only [(group_triangle n) p U x, hpU, hUx, G.small h hh, dyadic_pos h]
    refine Eq.trans ?_ ((G.partition l hl).sum_one x ⟨hx, hpx⟩)
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro W hW hn
    by_contra hne
    have hWx : gauge ((groupDiff n) W x) ≤ 2 * r := G.slice hl hW hne
    rw [gauge_groupDiff_comm W x] at hWx
    apply hn
    refine Finset.mem_filter.mpr ⟨hW, ?_⟩
    linarith only [(group_triangle n) U x W, hUx, hWx, hr]
  have hae : ∀ᵐ z ∂μ.prod μ, z.1 ∈ μ.support :=
    Measure.quasiMeasurePreserving_fst.ae
      (show ∀ᵐ x ∂μ, x ∈ μ.support from Measure.support_mem_ae)
  calc
    _ = (∫ z, T (r / 2) z ∂μ.prod μ) - (∫ z, T r z ∂μ.prod μ) :=
      congrArg₂ (fun a b : ℝ => a - b)
        (integral_prod (T (r / 2)) hi₁).symm (integral_prod (T r) hi₂).symm
    _ = ∫ z, D z ∂μ.prod μ := (integral_sub hi₁ hi₂).symm
    _ = ∫ z, ∑ W ∈ J, Q W z ∂μ.prod μ := by
      apply integral_congr_ae
      filter_upwards [hae] with z hz
      change D z = ∑ W ∈ J, G.θ l W z.1 * D z
      rw [← Finset.sum_mul]
      by_cases hn : D z = 0
      · rw [hn, mul_zero]
      rw [hsum z.1 hz (hD hn).1, one_mul]
    _ = ∑ W ∈ J, ∫ z, Q W z ∂μ.prod μ := integral_finsetSum J hiQ
    _ = _ := by
      refine Finset.sum_congr rfl ?_
      intro W hW
      exact integral_prod (Q W) (hiQ W hW)

end Parabolic.Odd.Heis
