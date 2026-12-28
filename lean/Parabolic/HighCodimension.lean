-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.CornerSteps
public import Parabolic.Coordinates
public import Parabolic.VertexGap
public import Parabolic.Targets

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

/-- Theorem 1.2, every codimension at least three. The example is the
four-corner measure times a cube, at a single time. -/
theorem high_codimension : HighCodimTarget := by
  intro d k hd s
  let μ := cornerMeasure hd
  obtain ⟨C,hC,hμ,hK,hE⟩ := exists_cornerMeasure_adr hd
  obtain ⟨x,hx,y,hy,hxy⟩ := hμ.diameter
  let r₀ := min 1 (gauge (par x y) / 2)
  have hr : 0 < r₀ := lt_min one_pos (half_pos hxy)
  have hr1 : r₀ ≤ 1 := min_le_left _ _
  have hD : Below par μ r₀ :=
    ⟨x,hx,y,hy,(min_le_right _ _).trans_lt (half_lt_self hxy)⟩
  let n := 2 + (k+1)
  let c := 1 / (256 * (n:ℝ))
  have hc : 0 < c := by unfold c n; positivity
  have hv (p : Point d) (hp : p ∈ μ.support) (r : ℝ) (hr' : 0 < r) (hrr : r < r₀)
      (m : ℕ) (hm : m < n) : HasPlaneVertices μ m p r c := by
    intro a V hV
    exact vertex_of_coordinate_steps (cornerIndex hd) hp hr'
      (corner_steps hd p hp r hr' (hrr.trans_le hr1)) a V (hV.trans_lt hm)
  let G := (r₀ ^ s)⁻¹
  have hG : 0 < G := by unfold G; positivity
  have hm : μ univ ≤ ENNReal.ofReal (G * r₀ ^ s) := by
    unfold G μ
    rw [inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one, measure_univ]
  have hs : 1 ≤ s := by unfold s; linarith [Nat.cast_nonneg (α := ℝ) k]
  obtain ⟨ε,hε,hpack⟩ := hsdc_of_vertices (k := k) hμ hs hc hr hD hG hm
    (fun p hp r hr' hrr => ⟨hv p hp r hr' hrr _ (by unfold n; omega),
      hv p hp r hr' hrr _ (by unfold n; omega)⟩)
  refine ⟨μ,C,ε,G,hμ,hK,hε,hG,hpack,?_,?_⟩
  · intro p hp q hq _
    have ht (z : Point d) (hz : z ∈ μ.support) : z.2 = 0 := by
      change z ∈ (cornerMeasure hd).support at hz
      rw [hE] at hz
      obtain ⟨w,_,rfl⟩ := hz
      rfl
    exact heat_zero_on_slice s ((ht p hp).trans (ht q hq).symm)
  · rintro ⟨M,_,hM⟩
    exact not_square_of_vertices (k := k) hμ hc hr hD
      (fun p hp r hr' hrr => hv p hp r hr' hrr k (by unfold n; omega)) M hM
end Parabolic
