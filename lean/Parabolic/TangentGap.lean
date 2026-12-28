-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.GlobalSupport
public import Parabolic.MovingLimit
public import Parabolic.Separation
public import Parabolic.MetricData

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic
variable {d k m : ℕ} {s C η : ℝ} {ν σ : Measure (Point d)} {μ : ℕ → Measure (Point d)}

theorem mass_compact_uniform (hs : 0 < s) (hμ : ∀ j, ADR par s C (μ j)) :
    ∀ K : Set (Point d), IsCompact K → ∃ A : ℝ, ∀ j, μ j K ≤ ENNReal.ofReal A := by
  obtain ⟨A,_,hg⟩ := par_homogeneous.growth_all (d := d) gauge_par_comm par_triangle
    hs.le (hμ 0).positive
  intro K hK
  have hc : Continuous (fun x : Point d => gauge (par 0 x)) :=
    continuous_gauge.comp (continuous_const.sub continuous_id)
  obtain ⟨R,hR⟩ := hK.bddAbove_image hc.continuousOn
  refine ⟨A * (|R|+1)^s,fun j => le_trans (measure_mono ?_) (hg _ (hμ j) 0 _ (by positivity))⟩
  intro x hx
  exact (hR (mem_image_of_mem _ hx)).trans_lt (by linarith [le_abs_self R])

/-- Separation at a fixed scale passes to all weak limits satisfying
the original regularity, without assuming any limit packing inequality. -/
theorem SeparatedProducts.weak_limit (hs : 0 < s) (hμ : ∀ j, ADR par s C (μ j))
    (hν : ADR par s C ν) (hw : Inputs.WeakOn μ ν univ)
    (hgap : ∀ j, SeparatedProducts (μ j) s C k η) :
    SeparatedProducts ν s C k η := by
  intro x hx r hr hd m σ hσ hp hm
  have happrox := weakOn_support_approx_global hμ hν.regular hw
  obtain ⟨z,hz,ht⟩ := happrox x hx
  have hlim := hw.normalize_moving_global s hr ht (fun j => (hμ j).regular)
    (mass_compact_uniform hs hμ)
  refine discrepancy_lower_limit (ρ := fun j => normalizeMeasure par s (μ j) (z j) r)
    hs hν.positive (fun j => (hμ j).normalize par_homogeneous (z j) hr)
    (fun j => par_homogeneous.zero_mem_support_normalizeMeasure hr s (hz j))
    (hν.normalize par_homogeneous x hr).regular
    (fun f hf hc _ => hlim f hf hc (subset_univ _)) ?_
  filter_upwards [hd.eventually_par_of_support_approx happrox] with j hj
  exact hgap j _ (hz j) r hr hj m σ hσ hp hm

/-- At an unbounded support the separation property rules out a product at
the origin even on a single fourfold ball. -/
theorem SeparatedProducts.no_product (h : SeparatedProducts ν s C k η)
    (hη : 0 < η) (hν : ADR par s C ν) (hz : 0 ∈ ν.support) (hd : Below par ν 1)
    (hm : m = k+1 ∨ m = k+2) :
    ¬ LocalProduct par m (ball par 0 4) ν := by
  intro hp
  have he : normalizeMeasure par s ν 0 1 = ν := by
    have hmap : normalizeMap (par : Diff d) 0 1 = id := by
      funext p
      simp [normalizeMap,par,scale]
    simp [normalizeMeasure,hmap]
  have hg := h 0 hz 1 zero_lt_one hd m ν hν hp hm
  rw [he] at hg
  have hd0 : discrepancy par ν ν (ball par 0 4) = 0 := by simp [discrepancy]
  rw [hd0] at hg
  exact (ENNReal.ofReal_pos.mpr hη).not_ge hg

/-- A chain may start with the original measure and then use any finite
number of weak limits of positive rescalings. -/
inductive RescalingClosure (μ₀ : Measure (Point d)) (s C : ℝ) : Measure (Point d) → Prop
  | base : ADR par s C μ₀ → RescalingClosure μ₀ s C μ₀
  | limit {ν σ : Measure (Point d)} (p : ℕ → Point d) (r : ℕ → ℝ)
      (hr : ∀ j, 0 < r j) (prev : RescalingClosure μ₀ s C ν)
      (weak : Inputs.WeakOn (fun j => normalizeMeasure par s ν (p j) (r j)) σ univ)
      (regular : ADR par s C σ) : RescalingClosure μ₀ s C σ

theorem RescalingClosure.separation {μ₀ : Measure (Point d)}
    (h : RescalingClosure μ₀ s C ν) (hs : 0 < s) (hbase : SeparatedProducts μ₀ s C k η) :
    ADR par s C ν ∧ SeparatedProducts ν s C k η := by
  induction h with
  | base hμ => exact ⟨hμ,hbase⟩
  | limit p r hr _ hw hσ ih =>
    exact ⟨hσ,SeparatedProducts.weak_limit hs
      (fun j => ih.1.normalize par_homogeneous (p j) (hr j)) hσ hw
      (fun j => ih.2.normalize (p j) (hr j))⟩

end Parabolic
