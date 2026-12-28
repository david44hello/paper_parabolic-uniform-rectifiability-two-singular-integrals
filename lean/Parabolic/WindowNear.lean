-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeatSplit
public import Parabolic.HeatDominated
public import Parabolic.WindowHeat
public import Parabolic.HeatDecay
public import Parabolic.HeatRadial

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology ContDiff SchwartzMap
noncomputable section
namespace Parabolic

variable {k : ℕ} {ψ : Point k → ℝ}

/-- The real integrand in the compact heat equation. -/
def realHeatDifference (ψ : Point k → ℝ) (p w : Point k) : ℝ :=
  (2 * ψ p - ψ (p + w) - ψ (p - w)) / 2 * heat ((k : ℝ) + 2) w

theorem measurable_realHeatDifference (hψ : Continuous ψ) (p : Point k) :
    Measurable (realHeatDifference ψ p) := by
  have hc : Continuous (fun w => (2 * ψ p - ψ (p + w) - ψ (p - w)) / 2) := by
    fun_prop
  exact hc.measurable.mul (measurable_heat _)

@[simp] theorem realHeatDifference_zero (ψ : Point k → ℝ) (p : Point k) :
    realHeatDifference ψ p 0 = 0 := by
  simp [realHeatDifference, heat]

/-- One integrable majorant works at every center. The near term gains
two powers from the centered second difference, and the far term only
uses the uniform bound on the test. -/
theorem realHeatDifference_majorant (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∃ H : Point k → ℝ, Integrable H volume ∧
      ∀ p w, |realHeatDifference ψ p w| ≤ H w := by
  have hcont : ContDiff ℝ ∞ (fun p => (ψ p : ℂ)) := Complex.ofRealCLM.contDiff.comp hψ
  have hcomp : HasCompactSupport (fun p => (ψ p : ℂ)) :=
    hc.comp_left (g := Complex.ofReal) Complex.ofReal_zero
  let g := hcomp.toSchwartzMap hcont
  have hg (p) : g p = (ψ p : ℂ) := rfl
  have he (p w : Point k) : heatDifference g p w = (realHeatDifference ψ p w : ℂ) := by
    simp only [heatDifference, realHeatDifference, hg]
    push_cast
    rfl
  obtain ⟨L, hL, hsize, _⟩ := heat_size_difference k
  have hi := nearHeat_integrable (k := k) ⟨L, hL, hsize⟩
  have hj := farHeat_integrable (k := k) ⟨L, hL, hsize⟩
  obtain ⟨A, hA, hsec⟩ := schwartz_second_difference g (k + 4)
  obtain ⟨B, _, hval⟩ := schwartz_bound g
  let H := fun w : Point k => A * (‖w‖ ^ 2 * |nearHeat w|) + 2 * B * |farHeat w|
  refine ⟨H, (hi.const_mul A).add (hj.abs.const_mul (2 * B)), ?_⟩
  intro p w
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← he, heatDifference_split]
  refine (norm_add_le _ _).trans (add_le_add ?_ (farDifference_domination hval p w))
  exact (nearDifference_bound hA hsec p w).trans
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hA.le (heightWeight_le_one p))
      (by positivity))

theorem realHeatDifference_uniform (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∃ D : ℝ, 0 < D ∧ ∀ p : Point k, Integrable (realHeatDifference ψ p) volume ∧
      (∫ w, |realHeatDifference ψ p w|) ≤ D := by
  obtain ⟨H, hH, hbound⟩ := realHeatDifference_majorant hψ hc
  refine ⟨max 1 (∫ w, H w), lt_max_of_lt_left zero_lt_one, ?_⟩
  intro p
  have hi : Integrable (realHeatDifference ψ p) volume := by
    refine hH.mono' (measurable_realHeatDifference hψ.continuous p).aestronglyMeasurable ?_
    exact Eventually.of_forall fun w => by rw [Real.norm_eq_abs]; exact hbound p w
  exact ⟨hi, (integral_mono hi.abs hH (hbound p)).trans (le_max_right _ _)⟩

private theorem window_near_domination (f : Point k → ℝ) (a b : ℝ) (w : Point k) :
    ‖window a b w * f w‖ ≤ |f w| := by
  rw [norm_mul, Real.norm_of_nonneg (window_range a b w).1, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (window_range a b w).2

theorem window_integral_bound {f : Point k → ℝ} (hf : Integrable f volume) (a b : ℝ) :
    Integrable (fun w => window a b w * f w) volume ∧
      |∫ w, window a b w * f w| ≤ ∫ w, |f w| := by
  have hm : AEStronglyMeasurable (fun w => window a b w * f w) volume :=
    (continuous_window a b).aestronglyMeasurable.mul hf.aestronglyMeasurable
  have hd := Eventually.of_forall (window_near_domination f a b) (f := ae volume)
  refine ⟨hf.abs.mono' hm hd, ?_⟩
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le hf.abs hd

/-- At each nonzero displacement the expanding window is eventually one.
At the origin the vanishing of f suffices for pointwise convergence. -/
theorem tendsto_window_integral {f : Point k → ℝ} (hf : Integrable f volume)
    (hz : f 0 = 0) :
    Tendsto (fun n : ℕ => ∫ w, window (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) w * f w)
      atTop (𝓝 (∫ w, f w)) := by
  let F := fun (n : ℕ) (w : Point k) => window (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) w * f w
  refine tendsto_integral_of_dominated_convergence (F := F) (f := f)
    (fun w => |f w|) (fun n => (window_integral_bound hf _ _).1.aestronglyMeasurable)
    hf.abs (fun n => Eventually.of_forall (window_near_domination f _ _)) ?_
  refine Eventually.of_forall fun w => tendsto_nhds_of_eventually_eq ?_
  by_cases hw : w = 0
  · exact Eventually.of_forall fun _ => by simp [F, hw, hz]
  have hp : 0 < gauge w :=
    (gauge_nonneg w).lt_of_ne (Ne.symm (mt (gauge_eq_zero_iff w).mp hw))
  have ha := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const (half_pos hp)
  have hb : ∀ᶠ n : ℕ in atTop, 2 * gauge w ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [ha, hb] with n hn hn'
  unfold F
  rw [window_middle (by positivity) (by positivity) (by linarith) (by linarith), one_mul]

/-- A common bound for the full absolute integral and all windowed tests,
together with convergence as the inner radius shrinks and the outer radius grows. -/
theorem window_near (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) :
    ∃ D : ℝ, 0 < D ∧ ∀ p : Point k,
      Integrable (realHeatDifference ψ p) volume ∧
      (∫ w, |realHeatDifference ψ p w|) ≤ D ∧
      (∀ a b : ℝ, Integrable (fun w => window a b w * realHeatDifference ψ p w) volume ∧
        |∫ w, window a b w * realHeatDifference ψ p w| ≤ D) ∧
      Tendsto (fun n : ℕ => ∫ w, window (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1) w *
        realHeatDifference ψ p w) atTop (𝓝 (∫ w, realHeatDifference ψ p w)) := by
  obtain ⟨D, hD, hbound⟩ := realHeatDifference_uniform hψ hc
  refine ⟨D, hD, ?_⟩
  intro p
  obtain ⟨hi, hb⟩ := hbound p
  refine ⟨hi, hb, ?_, tendsto_window_integral hi (realHeatDifference_zero ψ p)⟩
  intro a b
  obtain ⟨hi', hb'⟩ := window_integral_bound hi a b
  exact ⟨hi', hb'.trans hb⟩

end Parabolic
