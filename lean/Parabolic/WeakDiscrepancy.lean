-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Inputs.Published
public import Parabolic.Sharp
public import Parabolic.WBP
public import Parabolic.ProjectionLimit

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ : ℕ → Measure (Point d)} {σ : Measure (Point d)}
  {A ε : ℝ} {f g : Point d → ℝ}

/-- The precise test class appearing in the discrepancy on the fourfold ball. -/
def discrepancyTestsFour (d : ℕ) : Set (Point d → ℝ) :=
  {f | tsupport f ⊆ ball par 0 4 ∧ ∀ x y, |f x - f y| ≤ gauge (par x y)}

private theorem test_four_continuous (hf : f ∈ discrepancyTestsFour d) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hc : Continuous (fun y => gauge (par y x)) :=
    continuous_gauge.comp (continuous_id.sub continuous_const)
  have hx : gauge (par x x) < ε := by simpa [par, gauge] using hε
  filter_upwards [(hc.tendsto x).eventually_lt_const hx] with y hy
  rw [Real.dist_eq]
  exact (hf.2 y x).trans_lt hy

private theorem test_four_compact (hf : f ∈ discrepancyTestsFour d) :
    HasCompactSupport f := by
  refine (isCompact_closedBall_par (0 : Point d) 4).of_isClosed_subset (isClosed_tsupport f) ?_
  intro x hx
  exact (show gauge (par 0 x) < 4 from hf.1 hx).le

private theorem test_four_zero (hf : f ∈ discrepancyTestsFour d) {x : Point d}
    (hx : x ∉ ball par 0 4) : f x = 0 :=
  Function.notMem_support.mp fun h => hx (hf.1 (subset_tsupport _ h))

/-- A finite net in the uniform norm on the compact ball, with representatives
in the original class. Sample at finitely many nearby points, approximate the
evaluation vectors in a finite box and lift them back to actual tests. -/
theorem exists_finite_discrepancy_tests (d : ℕ) (hε : 0 < ε) :
    ∃ T ⊆ discrepancyTestsFour d, T.Finite ∧
      ∀ f ∈ discrepancyTestsFour d, ∃ g ∈ T,
        ∀ x ∈ closedBall par 0 4, |f x - g x| ≤ ε := by
  let z : Point d := (0, 4)
  have hz : z ∉ ball par 0 4 := by
    have h : gauge (par 0 z) = 4 := by
      have hn : 0 ≤ gauge (par 0 z) := Real.sqrt_nonneg _
      apply (pow_left_inj₀ hn (by norm_num) (by decide : 4 ≠ 0)).mp
      rw [gauge_fourth]
      norm_num [par, z]
    exact fun hx => (show gauge (par 0 z) < 4 from hx).ne h
  let U := fun p : Point d => {x | gauge (par x p) < ε / 3}
  have ho (p) : IsOpen (U p) :=
    isOpen_Iio.preimage (continuous_gauge.comp (continuous_id.sub continuous_const))
  have hcov : closedBall par (0 : Point d) 4 ⊆ ⋃ p, U p := by
    intro x _
    refine mem_iUnion.mpr ⟨x, ?_⟩
    change gauge (par x x) < ε / 3
    simpa [par, gauge] using (by positivity : 0 < ε / 3)
  obtain ⟨I, hI⟩ := (isCompact_closedBall_par (0 : Point d) 4).elim_finite_subcover U ho hcov
  let eval : (Point d → ℝ) → (↥I → ℝ) := fun f i => f i
  let b : ↥I → ℝ := fun i => gauge (par i z)
  have hbox : eval '' discrepancyTestsFour d ⊆ Icc (-b) b := by
    rintro _ ⟨f, hf, rfl⟩
    have hb (i : ↥I) : -b i ≤ f i ∧ f i ≤ b i := by
      have h := hf.2 i z
      rw [test_four_zero hf hz, sub_zero, abs_le] at h
      exact h
    exact ⟨fun i => (hb i).1, fun i => (hb i).2⟩
  obtain ⟨S, hS, hfin, hnet⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_Icc.totallyBounded.subset hbox) (ε / 3) (by positivity)
  obtain ⟨T, hT, hTf, heq⟩ := hfin.exists_subset_finite_image_eq hS
  refine ⟨T, hT, hTf, ?_⟩
  intro f hf
  obtain ⟨y, hy, hfy⟩ := mem_iUnion₂.mp (hnet (mem_image_of_mem eval hf))
  rw [← heq] at hy
  obtain ⟨g, hg, rfl⟩ := hy
  refine ⟨g, hg, ?_⟩
  intro x hx
  obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hI hx)
  have hnear : gauge (par x p) < ε / 3 := hxp
  have hmid : dist (f p) (g p) < ε / 3 :=
    (dist_le_pi_dist (eval f) (eval g) ⟨p, hp⟩).trans_lt hfy
  rw [Real.dist_eq] at hmid
  have hg' := (hT hg).2 x p
  rw [abs_sub_comm] at hg'
  linarith only [abs_sub_le (f x) (f p) (g x), abs_sub_le (f p) (g p) (g x),
    hf.2 x p, hmid, hg', hnear]

private theorem test_four_integral_sub (hσ : σ.Regular)
    (hf : f ∈ discrepancyTestsFour d) (hg : g ∈ discrepancyTestsFour d)
    (hd : ∀ x ∈ closedBall par 0 4, |f x - g x| ≤ ε) :
    |(∫ x, f x ∂σ) - ∫ x, g x ∂σ| ≤ ε * σ.real (closedBall par 0 4) := by
  have hi : Integrable f σ :=
    (test_four_continuous hf).integrable_of_hasCompactSupport (test_four_compact hf)
  have hj : Integrable g σ :=
    (test_four_continuous hg).integrable_of_hasCompactSupport (test_four_compact hg)
  have hz : ∀ x ∉ closedBall par 0 4, f x - g x = 0 := by
    intro x hx
    have ho : x ∉ ball par 0 4 := fun h => hx (show gauge (par 0 x) < 4 from h).le
    rw [test_four_zero hf ho, test_four_zero hg ho, sub_zero]
  rw [← integral_sub hi hj, ← setIntegral_eq_integral_of_forall_compl_eq_zero hz,
    ← Real.norm_eq_abs]
  exact norm_setIntegral_le_of_norm_le_const (isCompact_closedBall_par _ _).measure_lt_top
    (fun x hx => by simpa using hd x hx)

/-- Pass from weak convergence on each of finitely many representatives to
uniform convergence on the whole Lipschitz class. -/
theorem Inputs.WeakOn.uniform_discrepancy_tests
    (hw : Inputs.WeakOn μ σ (ball par 0 5)) (hμ : ∀ i, (μ i).Regular) (hσ : σ.Regular)
    (hmass : ∀ i, μ i (closedBall par 0 4) ≤ ENNReal.ofReal A) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ f ∈ discrepancyTestsFour d,
      |(∫ x, f x ∂μ i) - ∫ x, f x ∂σ| ≤ ε := by
  let K := closedBall par (0 : Point d) 4
  let D := |A| + 1 + σ.real K
  have hD : 0 < D := add_pos_of_pos_of_nonneg (by positivity) measureReal_nonneg
  let η := ε / D
  have hη : 0 < η := div_pos hε hD
  obtain ⟨T, hT, hfin, hnet⟩ := exists_finite_discrepancy_tests d hη
  have ht : ∀ᶠ i in atTop, ∀ g ∈ T, |(∫ x, g x ∂μ i) - ∫ x, g x ∂σ| < η := by
    refine (eventually_all_finite hfin).mpr fun g hg => ?_
    have hg' := hT hg
    have hs : tsupport g ⊆ ball par 0 5 := fun x hx =>
      (show gauge (par 0 x) < 4 from hg'.1 hx).trans (by norm_num)
    have h := hw g (test_four_continuous hg') (test_four_compact hg') hs
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp h η hη
  filter_upwards [ht] with i hi
  intro f hf
  obtain ⟨g, hg, hdist⟩ := hnet f hf
  have hmi : (μ i).real K ≤ |A| := ENNReal.toReal_le_of_le_ofReal (abs_nonneg _)
    ((hmass i).trans (ENNReal.ofReal_le_ofReal (le_abs_self _)))
  have hleft := (test_four_integral_sub (hμ i) hf (hT hg) hdist).trans
    (mul_le_mul_of_nonneg_left hmi hη.le)
  have hright := test_four_integral_sub hσ hf (hT hg) hdist
  rw [abs_sub_comm] at hright
  calc
    _ ≤ |(∫ x, f x ∂μ i) - ∫ x, g x ∂μ i| +
        |(∫ x, g x ∂μ i) - ∫ x, f x ∂σ| := abs_sub_le _ _ _
    _ ≤ η * |A| + (η + η * σ.real K) :=
      add_le_add hleft ((abs_sub_le _ (∫ x, g x ∂σ) _).trans (add_le_add (hi g hg).le hright))
    _ = η * D := by unfold D; ring
    _ = ε := div_mul_cancel₀ ε hD.ne'

/-- Weak convergence on the fivefold ball controls the discrepancy on the
fourfold ball under a uniform mass bound there. -/
theorem Inputs.WeakOn.tendsto_discrepancy
    (hw : Inputs.WeakOn μ σ (ball par 0 5)) (hμ : ∀ i, (μ i).Regular) (hσ : σ.Regular)
    (hmass : ∀ i, μ i (closedBall par 0 4) ≤ ENNReal.ofReal A) :
    Tendsto (fun i => discrepancy par (μ i) σ (ball par 0 4)) atTop (𝓝 0) := by
  apply ENNReal.tendsto_nhds_zero.mpr
  intro ε hε
  by_cases htop : ε = ∞
  · exact Eventually.of_forall fun _ => htop ▸ le_top
  have he := ENNReal.toReal_pos hε.ne' htop
  filter_upwards [hw.uniform_discrepancy_tests hμ hσ hmass he] with i hi
  unfold discrepancy
  refine iSup_le fun f => iSup_le fun hs => iSup_le fun hl => ?_
  exact (ENNReal.ofReal_le_ofReal (hi f ⟨hs, hl⟩)).trans ENNReal.ofReal_toReal_le

end Parabolic
