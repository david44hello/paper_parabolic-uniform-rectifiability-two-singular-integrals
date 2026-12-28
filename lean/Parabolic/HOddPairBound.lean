-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddPlane
public import Parabolic.OddTransportLip
public import Parabolic.OddGrid
public import Parabolic.HOddPlane
public import Parabolic.HOddTransportLip
public import Parabolic.HOddGrid
public import Parabolic.HOddDouble
public import Parabolic.HOddDimension

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic.Odd.Heis


variable {n k : ℕ} {s A B C : ℝ}

/-- Test first against a single coarse plane, then against each of the
finer approximants. The constants are independent of all three scales. -/
theorem pair_estimates (k n : ℕ) (hs : s = (k:ℝ)+2)
    (hC : 0 < C) (hA : 0 < A) (hB : 0 < B) :
    ∃ D : ℝ, 0 < D ∧
    ∀ μ : Measure (Point (n+n)), ADR (groupDiff n) s C μ →
    ∀ (H : Point (n+n) → ℝ), SmoothBlock B H → spatialOdd H →
      (∀ z, 4 ≤ gauge z → H z = 0) → (∀ z, H (-z) = - H z) →
    ∀ R t : ℝ, 0 < t → t ≤ R →
    ∀ g : Point (n+n) → ℝ, Test R B g →
    ∀ U ∈ μ.support, ∀ r : ℝ, 0 < r → ∀ e : ℝ, 0 ≤ e →
    (∃ (a : Space (n+n)) (P : Space k →ₗᵢ[ℝ] Space (n+n)) (c : ℝ), Fits (groupDiff n) μ s U r 90 A e a P c) →
    (r = R → Function.support g ⊆ closedBall (groupDiff n) U (2*R) →
      |∫ x, ∫ y, transport s R t g H x y ∂μ ∂μ| ≤
        D * (t / R) * (R^s * e)) ∧
    (t ≤ r/2 → r ≤ R → ∀ θ : Point (n+n) → ℝ, Test r B θ →
      Function.support θ ⊆ closedBall (groupDiff n) U (2*r) →
      |∫ x, ∫ y, θ x * (transport s (r/2) t g H x y - transport s r t g H x y) ∂μ ∂μ| ≤
        D * (t / R) * (r^s * e)) := by
  have hs₀ : 0 < s := by rw [hs]; positivity
  obtain ⟨P,hP,hfit⟩ := double_fit_bound k n hs hC hA
  obtain ⟨F,hF,hg₁⟩ := transport_bounds hB
  obtain ⟨T,hT,hg₂⟩ := localized_transport_bounds hs₀ hB
  refine ⟨P * F + P * T, by positivity, ?_⟩
  intro μ hμ H hH hodd hz ho R t ht htR g hg U hU r hr e he h
  obtain ⟨a,L,c,hf⟩ := h
  have hR := ht.trans_le htR
  have h := hfit μ hμ U hU r hr e he a L c hf
  have hc := hH.smooth.continuous
  have hK := compact_of_gauge_support hz
  constructor
  · rintro rfl hsub
    have hk : HasCompactSupport g :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall_group _ _) hsub
    obtain ⟨_,hp,hq⟩ := hg₁ hg hH hz s ht htR le_rfl
    have hfar (x y : Point (n+n))
        (hh : 15*r ≤ gauge ((groupDiff n) U x) ∨ 15*r ≤ gauge ((groupDiff n) U y)) :
        transport s r t g H x y = 0 := by
      by_contra hn
      obtain ⟨_,hx,hy⟩ := transport_support hz hsub ht htR le_rfl hn
      rcases hh with h'|h' <;> linarith
    refine (h (F * (t/r)) (by positivity) (transport s r t g H)
      (continuous_transport _ _ _ hc hg.continuous) hfar hp hq
      (transport_plane_zero hs hr ht hc hK ho hodd hg.continuous hk a L)).trans ?_
    rw [add_mul, add_mul]
    exact le_add_of_le_of_nonneg (le_of_eq (by ring)) (by positivity)
  · intro ht' hr' θ hθ hsub
    obtain ⟨hcont,hfar,hp,hq⟩ := hg₂ ht ht' hr' hg hH hz hθ hsub
    refine (h (T * (t/R)) (by positivity) _ hcont hfar hp hq
      (transport_plane_step hs hr (by positivity) hc hK hg.continuous a L θ)).trans ?_
    rw [add_mul, add_mul, add_comm]
    exact le_add_of_le_of_nonneg (le_of_eq (by ring)) (by positivity)

end Parabolic.Odd.Heis
