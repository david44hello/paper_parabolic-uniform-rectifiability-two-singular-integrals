-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.VertexGap
public import Parabolic.ProjectionLimit

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Parabolic

variable {d : ℕ} {x y : Point d} {M r ε : ℝ}

/-- Symmetry transfers the Lipschitz estimate to the center of the tent. -/
theorem vertexTent_center_lipschitz (x y : Point d) (r : ℝ) (q : Point d) :
    |vertexTent x r q - vertexTent y r q| ≤ gauge (par x y) := by
  have he (p : Point d) : vertexTent p r q = vertexTent q r p := by
    rw [vertexTent, vertexTent, par, par, ← neg_sub q p, gauge_neg]
  rw [he x, he y]
  exact vertexTent_lipschitz q r x y

/-- All tents needed here have a common compact support bound. -/
theorem vertexTent_support_two (hx : x ∈ closedBall par 0 1) (hr : r ≤ 1) :
    Function.support (vertexTent x r) ⊆ closedBall par 0 2 := by
  intro q hq
  have h : gauge (par x q) < r := by
    exact lt_of_not_ge fun hn => hq (max_eq_right (sub_nonpos.mpr hn))
  have hx' : gauge (par 0 x) ≤ 1 := hx
  exact (par_triangle 0 x q).trans (by linarith)

theorem vertexTent_compact_two (hx : x ∈ closedBall par 0 1) (hr : r ≤ 1) :
    HasCompactSupport (vertexTent x r) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall_par 0 2)
    (vertexTent_support_two hx hr)

/-- The local absolute first moment controls changes in the test center. -/
theorem vertexTent_integral_sub_le {ν : Measure (Point d)} {u : Point d → ℝ}
    (hν : ν.Regular) (hu : Continuous u) (hr : r ≤ 1)
    (hx : x ∈ closedBall par 0 1) (hy : y ∈ closedBall par 0 1) :
    |(∫ q, vertexTent x r q * u q ∂ν) - ∫ q, vertexTent y r q * u q ∂ν| ≤
      gauge (par x y) * ∫ q in ball par 0 3, |u q| ∂ν := by
  have hi (z : Point d) (hz : z ∈ closedBall par 0 1) :
      Integrable (fun q => vertexTent z r q * u q) ν :=
    ((continuous_vertexTent z r).mul hu).integrable_of_hasCompactSupport
      (vertexTent_compact_two hz hr).mul_right
  have hz (z : Point d) (h : z ∈ closedBall par 0 1) (q : Point d) (hq : q ∉ ball par 0 3) :
      vertexTent z r q = 0 := by
    by_contra hn
    have hq' : gauge (par 0 q) ≤ 2 := vertexTent_support_two h hr hn
    exact hq (hq'.trans_lt (by norm_num : (2:ℝ) < 3))
  have hout (q : Point d) (hq : q ∉ ball par 0 3) :
      vertexTent x r q * u q - vertexTent y r q * u q = 0 := by
    rw [hz x hx q hq, hz y hy q hq, zero_mul, sub_self]
  have ha : IntegrableOn (fun q => |u q|) (ball par 0 3) ν :=
    (hu.abs.continuousOn.integrableOn_compact (isCompact_closedBall_par 0 3)).mono_set
      (fun q hq => (show gauge (par 0 q) < 3 from hq).le)
  rw [← integral_sub (hi x hx) (hi y hy), ← setIntegral_eq_integral_of_forall_compl_eq_zero hout,
    ← Real.norm_eq_abs, ← integral_const_mul]
  refine norm_integral_le_of_norm_le (ha.const_mul _) (Eventually.of_forall fun q => ?_)
  rw [Real.norm_eq_abs, ← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (vertexTent_center_lipschitz x y r q) (abs_nonneg _)

private theorem tent_center_cover (d : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ I : Finset (Point d), (∀ y ∈ I, y ∈ closedBall par 0 1) ∧
      ∀ x ∈ closedBall par 0 1, ∃ y ∈ I, gauge (par y x) < η := by
  classical
  let K := closedBall par (0 : Point d) 1
  let U : K → Set (Point d) := fun z => ball par z.val η
  have ho (z : K) : IsOpen (U z) :=
    isOpen_Iio.preimage (continuous_gauge.comp (continuous_const.sub continuous_id))
  have hc : K ⊆ ⋃ z : K, U z := by
    intro x hx
    refine mem_iUnion.mpr ⟨⟨x,hx⟩,?_⟩
    change gauge (par x x) < η
    simpa [par,gauge] using hη
  obtain ⟨I,hI⟩ := (isCompact_closedBall_par (0 : Point d) 1).elim_finite_subcover U ho hc
  refine ⟨I.image Subtype.val,?_,?_⟩
  · intro y hy
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp hy
    exact z.property
  · intro x hx
    obtain ⟨z,hz,hxz⟩ := mem_iUnion₂.mp (hI hx)
    exact ⟨z.val,Finset.mem_image_of_mem _ hz,hxz⟩

/-- Along any filter, weak convergence of signed tests is uniform over
all tent centers in the closed unit ball at each fixed radius in (0,1]. -/
theorem tent_uniform (l : Filter ℕ) {μ : ℕ → Measure (Point d)} {v : ℕ → Point d → ℝ}
    (hμ : ∀ j, (μ j).Regular) (hv : ∀ j, Continuous (v j)) (hM : 0 < M)
    (hbound : ∀ᶠ j in l, (∫ p in ball par 0 3, |v j p| ∂μ j) ≤ M)
    (hw : ∀ f : Point d → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun j => ∫ p, f p * v j p ∂μ j) l (𝓝 0))
    (_hr : 0 < r) (hr : r ≤ 1) (hε : 0 < ε) :
    ∀ᶠ j in l, ∀ x ∈ closedBall par 0 1, |∫ q, vertexTent x r q * v j q ∂μ j| ≤ ε := by
  obtain ⟨I,hI,hcover⟩ := tent_center_cover d (div_pos (half_pos hε) hM)
  let F := fun j (z : Point d) => ∫ q, vertexTent z r q * v j q ∂μ j
  have ht : ∀ᶠ j in l, ∀ z ∈ I, |F j z| < ε/2 := by
    refine (eventually_all_finset I).mpr fun z hz => ?_
    have h := hw (vertexTent z r) (continuous_vertexTent z r) (vertexTent_compact_two (hI z hz) hr)
    simpa only [Real.dist_eq, sub_zero, F] using Metric.tendsto_nhds.mp h _ (half_pos hε)
  filter_upwards [hbound,ht] with j hj hj'
  intro x hx
  obtain ⟨z,hz,hd⟩ := hcover x hx
  have he : |F j z - F j x| ≤ ε/2 := by
    refine (vertexTent_integral_sub_le (hμ j) (hv j) hr (hI z hz) hx).trans ?_
    refine (mul_le_mul_of_nonneg_left hj (Real.sqrt_nonneg _)).trans ?_
    exact (le_div_iff₀ hM).mp hd.le
  change |F j x| ≤ ε
  calc
    _ = |F j z - (F j z - F j x)| := by rw [sub_sub_cancel]
    _ ≤ |F j z| + |F j z - F j x| := abs_sub _ _
    _ ≤ ε := by linarith [hj' z hz]

end Parabolic
