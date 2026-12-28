-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.CorrectedLimit
public import Parabolic.WindowEquation
public import Parabolic.HeightContradiction

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d k : ℕ} {s A B C E b c : ℝ} {δ : ℕ → ℝ} {ν : Measure (Point d)}
  {μ : ℕ → Measure (Point d)} {v : ℕ → Point d → ℝ}

/-- A flat limit, normalized mass, height growth and a bounded local
energy force nonvanishing of a whole family of windowed pairings.
For each fixed large window the lower bound holds arbitrarily far out
in the original sequence, with the same bound for all those windows. -/
theorem window_detection (hd : 0 < d) (hs : s = (k:ℝ)+2)
    (hC : 0 < C) (hb : 0 < b) (hA : 0 < A) (hE : 0 < E)
    (hμ : ∀ j, ADR par s C (μ j)) (hsp : ∀ j, Spread (μ j) b)
    (hz : ∀ j, 0 ∈ (μ j).support) (hdiam : ∀ᶠ j in atTop, Below par (μ j) 1)
    (hv : ∀ j, HeightBounds (μ j) s (δ j) A B (v j))
    (hδ : ∀ j, 0 < δ j) (hδ' : ∀ j, δ j ≤ 1) (ht : Tendsto δ atTop (𝓝 0))
    (L : Space k →ₗᵢ[ℝ] Space d) (hc : 0 < c)
    (hν : ν = ENNReal.ofReal c • (volume : Measure (Point k)).map (linearChart L))
    (hw : Inputs.WeakOn μ ν univ)
    (hen : ∀ᶠ j in atTop, heatEnergy (μ j) s (ball par 0 2) (v j) ≤ ENNReal.ofReal E) :
    ∃ (f : ℕ → Point d → ℝ) (H D ε : ℝ), 1 ≤ H ∧ 0 < D ∧ 0 < ε ∧
      (∀ᶠ j in atTop, LocalHeatTest (μ j) s H D (f j)) ∧
      ∀ᶠ n : ℕ in atTop, ∃ᶠ j in atTop,
        ε < |windowPair (μ j) s (f j) (v j) (1/((n:ℝ)+1)) ((n:ℝ)+1)| := by
  obtain ⟨w,K,hm,hK,hg,hp,hne⟩ := height_detecting_test hd hs hC hb hA hE hμ hsp hz
    hdiam hv hδ hδ' ht L hc hν hw hen
  unfold compactHeatEquation at hne
  push Not at hne
  obtain ⟨ψ,hψ,hcomp,hzero,hbad⟩ := hne
  have hs' : 0 < s := by rw [hs]; positivity
  have hu := Ultrafilter.of_le (atTop : Filter ℕ)
  obtain ⟨f,H,D,hH,hD,hf,hlim⟩ := lift_corrected_test hu hs' hC hA hμ
    (plane_boundary hν).1 hw hz hdiam hv hδ (ht.mono_left hu) hp L hc hν hψ hcomp hzero
  let u := w ∘ linearChart L
  have hg' (R : ℝ) (hR : 1 ≤ R) : MemLp u 2 (volume.restrict (ball par 0 R)) ∧
      eLpNorm u 2 (volume.restrict (ball par 0 R)) ≤
        ENNReal.ofReal ((Real.sqrt c)⁻¹*K*R^(s/2+1+3/4)) := by
    simpa only [mul_assoc,u] using local_l2_linearChart L hc hν (hg R hR).2
  have hm' : Measurable u := hm.comp (isometry_linearChart L).continuous.measurable
  have hconv := ((tendsto_plane_windowPair hs (by positivity) hm' hg' hψ hcomp hzero).const_mul
    (c^2)).abs
  let m := ∫ p, u p * ∫ z, realHeatDifference ψ p z
  have hn : 0 < |c^2*m| := abs_pos.mpr (mul_ne_zero (pow_ne_zero 2 hc.ne') hbad)
  refine ⟨f,H,D,|c^2*m|/2,hH,hD,half_pos hn,hf,?_⟩
  filter_upwards [hconv.eventually_const_lt (half_lt_self hn)] with n hn'
  have htest := (hlim (1/((n:ℝ)+1)) ((n:ℝ)+1) (by positivity) (by positivity)).abs
  exact (htest.eventually_const_lt hn').frequently.filter_mono hu

end Parabolic
