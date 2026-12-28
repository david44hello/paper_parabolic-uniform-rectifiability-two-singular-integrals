-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.CenteredBulk
public import Parabolic.WOT
public import Parabolic.PairTail

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d : ℕ} {s G R F L : ℝ} {μ : Measure (Point d)} {v g : Point d → ℝ}

/-- The sharp annuli used for the weak operator limit. -/
def sharpWindow (n : ℕ) (p : Point d) : ℝ :=
  (Ioo (1/((n:ℝ)+1)) ((n:ℝ)+2)).indicator (fun _ => (1:ℝ)) (gauge p)

theorem sharpWindow_measurable (d n : ℕ) : Measurable (sharpWindow n : Point d → ℝ) :=
  (measurable_const.indicator measurableSet_Ioo).comp measurable_gauge

theorem sharpWindow_neg (n : ℕ) (p : Point d) : sharpWindow n (-p) = sharpWindow n p := by
  simp only [sharpWindow,gauge_neg]

theorem sharpWindow_le (n : ℕ) (p : Point d) : |sharpWindow n p| ≤ 1 := by
  unfold sharpWindow
  simp only [indicator]
  split <;> norm_num

theorem eventually_sharpWindow {p : Point d} (hp : 0 < gauge p) :
    ∀ᶠ n : ℕ in atTop, sharpWindow n p = 1 := by
  have h₁ := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hp
  have h₂ : ∀ᶠ n : ℕ in atTop, gauge p < (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [h₁,h₂] with n hn hn'
  exact indicator_of_mem (show gauge p ∈ Ioo (1/((n:ℝ)+1)) ((n:ℝ)+2) from
    ⟨hn,by linarith⟩) (fun _ => (1:ℝ))

/-- Dominated convergence after antisymmetrization on a fixed ball about x.
The diagonal term vanishes even before exploiting regularity of the measure. -/
theorem sharpWindow_tendsto_bulk {x : Point d}
    (hi : let ρ := μ.restrict (ball par x R)
          Integrable (fun z : Point d × Point d =>
            (v z.1 - v z.2) * (g z.1 - g z.2) * heat s (par z.1 z.2)) (ρ.prod ρ)) :
    Tendsto (fun n : ℕ => weightedPairAt μ s g v x R (sharpWindow n)) atTop
      (𝓝 (bulkPairAt μ s g v x R)) := by
  let ρ := μ.restrict (ball par x R)
  let f := fun z : Point d × Point d =>
    (v z.1-v z.2) * (g z.1-g z.2) * heat s (par z.1 z.2)
  have hi' : Integrable f (ρ.prod ρ) := hi
  let u := fun (n : ℕ) (z : Point d × Point d) => f z * sharpWindow n (par z.1 z.2)
  have ht : Tendsto (fun n => ∫ z, u n z ∂ρ.prod ρ) atTop (𝓝 (∫ z, f z ∂ρ.prod ρ)) := by
    refine tendsto_integral_of_dominated_convergence _ ?_ hi'.norm ?_ ?_
    · exact fun n => hi'.aestronglyMeasurable.mul
        (((sharpWindow_measurable d n).comp measurable_uncurry_par).aestronglyMeasurable)
    · intro n
      filter_upwards with z
      unfold u
      rw [norm_mul,Real.norm_eq_abs (sharpWindow _ _)]
      exact mul_le_of_le_one_right (norm_nonneg _) (sharpWindow_le n _)
    · filter_upwards with z
      apply tendsto_nhds_of_eventually_eq
      by_cases hz : z.1 = z.2
      · exact Eventually.of_forall fun n => by simp [u,f,hz]
      have hp := lt_of_le_of_ne (gauge_nonneg (par z.1 z.2)) (fun he =>
        hz (sub_eq_zero.mp ((gauge_eq_zero_iff _).mp he.symm)))
      filter_upwards [eventually_sharpWindow hp] with n hn
      simp only [u,hn,mul_one]
  simp only [bulkPairAt,weightedPairAt]
  exact ht.div_const _

end Parabolic
