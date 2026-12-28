-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.BoundaryPair
public import Parabolic.HeightWeak
public import Parabolic.PlaneBoundary
public import Parabolic.TentStrong
public import Parabolic.AffineVanish
public import Parabolic.PlaneRigidity

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d k : ℕ} {s A B C E K b c : ℝ} {δ : ℕ → ℝ} {ν : Measure (Point d)}
  {μ : ℕ → Measure (Point d)} {v : ℕ → Point d → ℝ} {w : Point d → ℝ}
  {l : Filter ℕ} [l.NeBot]

/-- The sphere is negligible for the plane measure, so the vanishing
of all affine tests passes to the limit on the open unit ball. -/
theorem limit_affine_orthogonal (hl : l ≤ atTop) (hA : 0 < A)
    (hμ : ∀ j, (μ j).Regular) (hν : ν.Regular) (hw : Inputs.WeakOn μ ν univ)
    (hbound : ν {p | gauge (par 0 p) = 1} = 0)
    (hv : ∀ j, HeightBounds (μ j) s (δ j) A B (v j))
    (hδ : ∀ j, 0 < δ j) (ht : Tendsto δ l (𝓝 0))
    (hm : Measurable w)
    (hn : eLpNorm w 2 (ν.restrict (ball par 0 2)) ≤ ENNReal.ofReal K)
    (hp : ∀ f : Point d → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun j => ∫ p, f p * v j p ∂μ j) l (𝓝 (∫ p, f p * w p ∂ν))) :
    ∀ u : Space d, ∀ t : ℝ, (∫ p in ball par 0 1, (t + inner ℝ u p.1) * w p ∂ν) = 0 := by
  let D := Real.sqrt (A * 2^(s+2+1/2))
  have hD : 0 < D := by unfold D; positivity
  have hsup : 0 < max D K := lt_max_of_lt_left hD
  have hs : ∀ᶠ j in l, eLpNorm (v j) 2 ((μ j).restrict (ball par 0 2)) ≤
      ENNReal.ofReal (max D K) := by
    filter_upwards [height_local_norm hA hv hδ ht (by norm_num : (1:ℝ) ≤ 2)] with j hj
    exact hj.2.trans (ENNReal.ofReal_le_ofReal (le_max_left _ _))
  have h := boundary_pair hl hμ hν hw hbound (fun i => (hv i).cont.measurable) hm hsup hs
    (hn.trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))) hp
  intro u t
  let g := fun p : Point d => t + inner ℝ u p.1
  have hlim := (h g (by unfold g; fun_prop)).abs
  have he := le_of_tendsto_of_tendsto hlim (ht.mul_const ‖u‖) (Eventually.of_forall
    (fun j => show |∫ p in ball par 0 1, g p * v j p ∂μ j| ≤ δ j * ‖u‖ from by
      simpa only [g,mul_comm (v j _)] using (hv j).orthogonal u t))
  rw [zero_mul] at he
  exact abs_nonpos_iff.mp he

/-- At a plane limit, bounded local energy and the compact heat equation
contradict the mass of the chosen component. Only the energy on B₂ is needed. -/
theorem height_contradiction (hl : l ≤ atTop) (hd : 0 < d) (hs : s = (k:ℝ)+2)
    (hC : 0 < C) (hb : 0 < b) (hA : 0 < A) (hE : 0 < E)
    (hμ : ∀ j, ADR par s C (μ j)) (hsp : ∀ j, Spread (μ j) b)
    (hz : ∀ j, 0 ∈ (μ j).support) (hdiam : ∀ᶠ j in l, Below par (μ j) 1)
    (hv : ∀ j, HeightBounds (μ j) s (δ j) A B (v j))
    (hδ : ∀ j, 0 < δ j) (ht : Tendsto δ l (𝓝 0))
    (L : Space k →ₗᵢ[ℝ] Space d) (hc : 0 < c)
    (hν : ν = ENNReal.ofReal c • (volume : Measure (Point k)).map (linearChart L))
    (hw : Inputs.WeakOn μ ν univ)
    (hen : ∀ᶠ j in l, heatEnergy (μ j) s (ball par 0 2) (v j) ≤ ENNReal.ofReal E)
    (hm : Measurable w) (hK : 0 < K)
    (hn : ∀ R : ℝ, 1 ≤ R →
      eLpNorm w 2 (ν.restrict (ball par 0 R)) ≤ ENNReal.ofReal (K*R^(s/2+1+3/4)))
    (hp : ∀ f : Point d → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun j => ∫ p, f p * v j p ∂μ j) l (𝓝 (∫ p, f p * w p ∂ν))) :
    ¬ compactHeatEquation (w ∘ linearChart L) := by
  intro heq
  obtain ⟨hr,hbdy⟩ := plane_boundary hν
  have horth := limit_affine_orthogonal hl hA (fun j => (hμ j).regular) hr hw (hbdy 1)
    hv hδ ht hm (hn 2 (by norm_num)) hp
  have hplane (R : ℝ) (hR : 1 ≤ R) :
      MemLp (w ∘ linearChart L) 2 (volume.restrict (ball par 0 R)) ∧
      eLpNorm (w ∘ linearChart L) 2 (volume.restrict (ball par 0 R)) ≤
        ENNReal.ofReal ((Real.sqrt c)⁻¹*K*R^(s/2+1+3/4)) := by
    simpa only [mul_assoc] using local_l2_linearChart L hc hν (hn R hR)
  obtain ⟨T,a,ha⟩ := plane_rigidity hs (by positivity)
    (by norm_num : (0:ℝ) < 3/4) (by norm_num) hplane heq
  have hzero := affine_vanish L hc hν hm ha horth
  have hs' : 0 < s := by rw [hs]; positivity
  refine height_nonzero l hd hs' hC hb hA hμ hsp hz hdiam hv
    (eventually_height_radius hδ ht 3) hE hen ?_
  intro f hf hfc
  have hi : (∫ p, f p * w p ∂ν) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [hzero] with p hp
    simp [hp]
  exact hi ▸ hp f hf hfc


/-- Extract a limiting component and a compact mean-zero test detecting it.
This is the contradiction side of the height argument, starting from
a flat weak limit and a local energy bound. -/
theorem height_detecting_test (hd : 0 < d) (hs : s = (k:ℝ)+2)
    (hC : 0 < C) (hb : 0 < b) (hA : 0 < A) (hE : 0 < E)
    (hμ : ∀ j, ADR par s C (μ j)) (hsp : ∀ j, Spread (μ j) b)
    (hz : ∀ j, 0 ∈ (μ j).support) (hdiam : ∀ᶠ j in atTop, Below par (μ j) 1)
    (hv : ∀ j, HeightBounds (μ j) s (δ j) A B (v j))
    (hδ : ∀ j, 0 < δ j) (hδ' : ∀ j, δ j ≤ 1) (ht : Tendsto δ atTop (𝓝 0))
    (L : Space k →ₗᵢ[ℝ] Space d) (hc : 0 < c)
    (hν : ν = ENNReal.ofReal c • (volume : Measure (Point k)).map (linearChart L))
    (hw : Inputs.WeakOn μ ν univ)
    (hen : ∀ᶠ j in atTop, heatEnergy (μ j) s (ball par 0 2) (v j) ≤ ENNReal.ofReal E) :
    ∃ (w : Point d → ℝ) (D : ℝ), Measurable w ∧ 0 < D ∧
      (∀ R : ℝ, 1 ≤ R → MemLp w 2 (ν.restrict (ball par 0 R)) ∧
        eLpNorm w 2 (ν.restrict (ball par 0 R)) ≤ ENNReal.ofReal (D*R^(s/2+1+3/4))) ∧
      (∀ f : Point d → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun j => ∫ p, f p * v j p ∂μ j) (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)
          (𝓝 (∫ p, f p * w p ∂ν))) ∧
      ¬ compactHeatEquation (w ∘ linearChart L) := by
  have hs' : 0 < s := by rw [hs]; positivity
  have hu := Ultrafilter.of_le (atTop : Filter ℕ)
  obtain ⟨w,D,hm,hD,hg,hp⟩ := height_weak_limit hs' hC hA hμ (plane_boundary hν).1 hw
    hv hδ hδ' (Ultrafilter.of atTop) hu
  exact ⟨w,D,hm,hD,hg,hp,height_contradiction hu hd hs hC hb hA hE hμ hsp hz
    (hdiam.filter_mono hu) hv hδ (ht.mono_left hu) L hc hν hw (hen.filter_mono hu)
    hm hD (fun R hR => (hg R hR).2) hp⟩

end Parabolic
