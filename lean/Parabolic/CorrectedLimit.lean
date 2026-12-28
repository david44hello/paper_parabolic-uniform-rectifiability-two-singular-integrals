-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.WindowLimit
public import Parabolic.WindowLinearity
public import Parabolic.TestCorrection
public import Parabolic.WindowPull
public import Parabolic.PlaneTestLift
public import Parabolic.TestEnergy

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d k : ℕ} {s A B C a b c : ℝ} {δ : ℕ → ℝ} {ν : Measure (Point d)}
  {μ : ℕ → Measure (Point d)} {v : ℕ → Point d → ℝ} {w g : Point d → ℝ}
  {l : Filter ℕ}

/-- Correcting the test by a vanishing multiple of the fixed tent does
not change the limit at any pair of fixed positive cutoff radii. -/
theorem corrected_window_limit (hl : l ≤ atTop) (hs : 0 < s) (hC : 0 < C) (hA : 0 < A)
    (hμ : ∀ j, ADR par s C (μ j)) (hν : ν.Regular) (hw : Inputs.WeakOn μ ν univ)
    (hv : ∀ j, HeightBounds (μ j) s (δ j) A B (v j))
    (hδ : ∀ j, 0 < δ j) (ht : Tendsto δ l (𝓝 0))
    (hp : ∀ f : Point d → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun j => ∫ p, f p * v j p ∂μ j) l (𝓝 (∫ p, f p * w p ∂ν)))
    (ha : 0 < a) (hb : 0 < b) (hg : Continuous g) (hc : HasCompactSupport g)
    {t : ℕ → ℝ} (ht' : Tendsto t l (𝓝 0)) :
    Tendsto (fun j => windowPair (μ j) s (fun p => g p - t j * vertexTent 0 1 p)
      (v j) a b) l (𝓝 (windowPair ν s g w a b)) := by
  have hη := continuous_vertexTent (0 : Point d) 1
  have hηc : HasCompactSupport (vertexTent (0 : Point d) 1) := vertexTent_compact_two
    (show (0 : Point d) ∈ closedBall par 0 1 from by
      change gauge (par 0 (0 : Point d)) ≤ 1; simp [par]) le_rfl
  have ht₁ := tendsto_windowPair hl hs hC hA hμ hν hw hv hδ ht hp ha hb hg hc
  have ht₂ := tendsto_windowPair hl hs hC hA hμ hν hw hv hδ ht hp ha hb hη hηc
  have h := ht₁.sub (ht'.mul ht₂)
  rw [zero_mul,sub_zero] at h
  exact h.congr' (Eventually.of_forall fun j =>
    (windowPair_sub_mul (hμ j).regular s ha hb hη hηc hg hc (hv j).cont _).symm)

/-- Corrected tests on the normalized measures. This collects the precise
properties needed for the testing estimate and the cutoff comparison. -/
structure LocalHeatTest (m : Measure (Point d)) (s H D : ℝ) (f : Point d → ℝ) : Prop where
  cont : Continuous f
  supp : Function.support f ⊆ ball par 0 H
  mean : (∫ p, f p ∂m) = 0
  sup : ∀ p, |f p| ≤ D
  lip : ∀ p q, |f p - f q| ≤ D * gauge (par p q)
  norm : eLpNorm f 2 m ≤ ENNReal.ofReal D
  energy : heatEnergy m s univ f ≤ ENNReal.ofReal D

open scoped ContDiff in
theorem lift_corrected_test (hl : l ≤ atTop) (hs : 0 < s) (hC : 0 < C) (hA : 0 < A)
    (hμ : ∀ j, ADR par s C (μ j)) (hν : ν.Regular) (hw : Inputs.WeakOn μ ν univ)
    (hz : ∀ j, 0 ∈ (μ j).support) (hd : ∀ᶠ j in atTop, Below par (μ j) 1)
    (hv : ∀ j, HeightBounds (μ j) s (δ j) A B (v j))
    (hδ : ∀ j, 0 < δ j) (ht : Tendsto δ l (𝓝 0))
    (hp : ∀ f : Point d → ℝ, Continuous f → HasCompactSupport f →
      Tendsto (fun j => ∫ p, f p * v j p ∂μ j) l (𝓝 (∫ p, f p * w p ∂ν)))
    (L : Space k →ₗᵢ[ℝ] Space d) (hc : 0 < c)
    (hplane : ν = ENNReal.ofReal c • (volume : Measure (Point k)).map (linearChart L))
    {ψ : Point k → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hcomp : HasCompactSupport ψ)
    (hzero : (∫ p, ψ p) = 0) :
    ∃ (f : ℕ → Point d → ℝ) (H D : ℝ), 1 ≤ H ∧ 0 < D ∧
      (∀ᶠ j in atTop, LocalHeatTest (μ j) s H D (f j)) ∧
      ∀ a b : ℝ, 0 < a → 0 < b →
        Tendsto (fun j => windowPair (μ j) s (f j) (v j) a b) l
          (𝓝 (c^2 * windowPair volume s ψ (w ∘ linearChart L) a b)) := by
  obtain ⟨g,hg,hgc,hgψ,K,hK,hgl⟩ := plane_test_lift L hψ hcomp
  have hmean : (∫ p, g p ∂ν) = 0 := by
    rw [integral_pull_linearChart L hc hplane]
    simp_rw [hgψ,hzero,mul_zero]
  obtain ⟨t,htt,he⟩ := correction_coefficients hC hμ hz hd hw hg.continuous hgc hmean
  obtain ⟨H,P,hH,hP,hbound⟩ := corrected_test_bounds hg.continuous hgc hK hgl
  obtain ⟨G,hG,hu⟩ := par_upper_growth_all_centers d hs hC
  obtain ⟨Q,hQ,htest⟩ := test_energy_and_eLpNorm d hs hG (by positivity : 0 < K+1)
    hP (zero_lt_one.trans_le hH)
  let f := fun (j : ℕ) (p : Point d) => g p - t j * vertexTent 0 1 p
  let D := max Q (max P (K+1))
  refine ⟨f,H,D,hH,lt_max_of_lt_left hQ,?_,?_⟩
  · filter_upwards [he] with j hj
    obtain ⟨hf,hfs,hfp,hfl⟩ := hbound _ hj.1
    obtain ⟨hen,hn⟩ := htest _ (hμ j).regular (hu _ (hμ j)) (f j) hf hfs hfp hfl
    have hQD := ENNReal.ofReal_le_ofReal (show Q ≤ D from le_max_left _ _)
    exact ⟨hf,hfs,hj.2,fun p => (hfp p).trans ((le_max_left _ _).trans (le_max_right _ _)),
      fun p q => (hfl p q).trans (mul_le_mul_of_nonneg_right
        ((le_max_right _ _).trans (le_max_right _ _)) (gauge_nonneg _)),
      hn.trans hQD,hen.trans hQD⟩
  · intro a b ha hb
    have h := corrected_window_limit hl hs hC hA hμ hν hw hv hδ ht hp ha hb hg.continuous hgc
      (htt.mono_left hl)
    rw [windowPair_pull L hc hplane,show g ∘ linearChart L = ψ from funext hgψ] at h
    exact h

end Parabolic
