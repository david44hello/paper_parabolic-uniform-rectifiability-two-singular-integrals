-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.WindowPair
public import Parabolic.HeightWeak
public import Parabolic.PairTail

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d : ℕ} {s A B C a b : ℝ} {δ : ℕ → ℝ} {ν : Measure (Point d)}
  {μ : ℕ → Measure (Point d)} {v : ℕ → Point d → ℝ} {w g : Point d → ℝ}
  {l : Filter ℕ}

/-- On fixed compact sets, both the underlying masses and the total
variations of the height measures are bounded. -/
theorem height_compact_mass (hs : 0 < s) (hC : 0 < C) (hA : 0 < A)
    (hμ : ∀ j, ADR par s C (μ j)) (hv : ∀ j, HeightBounds (μ j) s (δ j) A B (v j))
    (hδ : ∀ j, 0 < δ j) (ht : Tendsto δ l (𝓝 0))
    {K : Set (Point d)} (hK : IsCompact K) :
    ∃ G D : ℝ, 0 < G ∧ 0 < D ∧ (∀ j, μ j K ≤ ENNReal.ofReal G) ∧
      ∀ᶠ j in l, (∫ p in K, |v j p| ∂μ j) ≤ D := by
  obtain ⟨G,hG,hu⟩ := par_upper_growth_all_centers d hs hC
  obtain ⟨r,hr,hrK⟩ := PairTail.exists_ball hK.isBounded 0
  let R := r+1
  have hr1 : 1 ≤ R := le_add_of_nonneg_left hr.le
  have hR := zero_lt_one.trans_le hr1
  have hsub : K ⊆ ball par 0 R := fun p hp =>
    (show gauge (par 0 p) < r from hrK hp).trans (lt_add_one r)
  refine ⟨G*R^s, Real.sqrt (A*G)*R^(s+1+1/4),by positivity,by positivity,
    fun j => (measure_mono hsub).trans (hu _ (hμ j) 0 R hR),?_⟩
  filter_upwards [eventually_height_radius hδ ht R] with j hj
  have := (hμ j).regular
  have hi : IntegrableOn (fun p => |v j p|) K (μ j) :=
    (hv j).cont.abs.continuousOn.integrableOn_compact hK
  have h := height_growth_l1 hG hA (hu _ (hμ j) 0) (hv j).cont.measurable (hv j).growth
    R hr1 hj
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ => abs_nonneg _)]
  exact (lintegral_mono_set hsub).trans h

/-- There is no diagonal singularity after the inner cutoff. The outer
cutoff keeps both variables in a fixed compact set for each compact g. -/
theorem tendsto_windowPair (hl : l ≤ atTop) (hs : 0 < s) (hC : 0 < C) (hA : 0 < A)
    (hμ : ∀ j, ADR par s C (μ j)) (hν : ν.Regular) (hw : Inputs.WeakOn μ ν univ)
    (hv : ∀ j, HeightBounds (μ j) s (δ j) A B (v j))
    (hδ : ∀ j, 0 < δ j) (ht : Tendsto δ l (𝓝 0))
    (hp : ∀ f : Point d → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun j => ∫ p, f p * v j p ∂μ j) l (𝓝 (∫ p, f p * w p ∂ν)))
    (ha : 0 < a) (hb : 0 < b) (hg : Continuous g) (hc : HasCompactSupport g) :
    Tendsto (fun j => windowPair (μ j) s g (v j) a b) l (𝓝 (windowPair ν s g w a b)) := by
  obtain ⟨r,_,hr⟩ := PairTail.exists_ball (show IsCompact (tsupport g) from hc).isBounded 0
  have hK := isCompact_closedBall_par (0 : Point d) (r+b)
  obtain ⟨G,D,hG,hD,hm,hl₁⟩ := height_compact_mass hs hC hA hμ hv hδ ht hK
  exact hw.tendsto_product_height (fun j => (hμ j).regular) hν
    (continuous_window_heat_test s ha b hg) hK
    (tsupport_window_heat_test s a hb ((subset_tsupport g).trans hr))
    hG hm hl (fun j => (hv j).cont) hD hl₁ hp

end Parabolic
