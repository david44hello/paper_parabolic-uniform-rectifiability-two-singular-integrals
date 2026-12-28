-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.AncestorGrowth
public import Parabolic.HeightDetection
public import Parabolic.FlatScale
public import Parabolic.ProjectionScale

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d k : ℕ} {s C A M Q b : ℝ}

/-- One candidate for the parabolic alpha infimum. Its aperture is
measured in units of r, and the coefficient may vanish. -/
def PlaneComparison (μ : Measure (Point d)) (k : ℕ) (s : ℝ) (x : Point d)
    (r H ε : ℝ) : Prop :=
  ∃ (a : Space d) (U : Space k →ₗᵢ[ℝ] Space d) (c : ℝ), 0 ≤ c ∧
    ∀ f : Point d → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ ball par x (r*H) →
    ∀ B : ℝ, 0 ≤ B → (∀ p q, |f p-f q| ≤ B*gauge (par p q)) →
    |(∫ p, f p ∂μ) - c * ∫ z : Point k, f (a + U z.1,z.2)| ≤ B*(r^(s+1)*ε)

/-- Radius r is already enlarged. Ancestor centers need only stay within
half their enlarged radii of x. The ratio Q is the reciprocal lattice ratio. -/
def DominantBall (μ : Measure (Point d)) (k : ℕ) (s M Q : ℝ) (x : Point d)
    (r δ : ℝ) : Prop :=
  (betaSq par μ s k x r).toReal = δ^2 ∧
    ∃ (n : ℕ) (y : ℕ → Point d), Below par μ (r * Q^n) ∧ M * (Q^n)^(-1/4 : ℝ) ≤ δ ∧
      (∀ i ≤ n, gauge (par (y i) x) ≤ r * Q^i / 2) ∧
      ∀ i ≤ n, betaSq par μ s k (y i) (r * Q^i) ≤
        ENNReal.ofReal (M^2 * δ^2 * (Q^i)^(1/2 : ℝ))

/-- Failure of height testing on every component excludes a single
good plane model on the same enlarged ball. -/
theorem dominant_exclusion (hkd : k < d) (hC : 0 < C) (hb : 0 < b)
    (hM : 1 < M) (hQ : 2 ≤ Q) :
    let s := (k:ℝ)+2
    ∃ H ε : ℝ, 1 < H ∧ 0 < ε ∧ ε ≤ 1/4 ∧
      ∀ μ : Measure (Point d), ADR par s C μ → Spread μ b → ∀ x ∈ μ.support,
      ∀ r δ : ℝ, 0 < r → 0 < δ → δ ≤ ε → DominantBall μ k s M Q x r δ →
      (∀ (a : Space d) (V : Submodule ℝ (Space d)) (e : Space d), ‖e‖ = 1 →
        PairControl (normalizeMeasure par s μ x r) s (heightComponent δ a V e) H ε) →
      ¬ PlaneComparison μ k s x r H ε := by
  intro s
  have hs : 0 < s := by unfold s; positivity
  have hd : 0 < d := by omega
  obtain ⟨A,hA,hg⟩ := geometric_dominant_growth hs hM hQ
  obtain ⟨K,B,hK,hB,hsel⟩ := select_height hd hkd.le hC hA
  obtain ⟨H,ε,hH,he,he',hdet⟩ := normalized_height_detection hd (rfl : s = (k:ℝ)+2)
    hC hb hK hB
  refine ⟨H,ε,hH,he,he',?_⟩
  intro μ hμ hsp x hx r δ hr hδ hδε hdom htest hplane
  obtain ⟨hβ,n,y,hbelow,htop,hy,hanc⟩ := hdom
  let ν := normalizeMeasure par s μ x r
  have hν : ADR par s C ν := hμ.normalize par_homogeneous x hr
  have hz : 0 ∈ ν.support := par_homogeneous.zero_mem_support_normalizeMeasure hr s hx
  have hsmall := hδε.trans he'
  have hdiam : Below par ν (2*(δ⁻¹)^2) := by
    unfold ν
    rw [par_homogeneous.below_normalizeMeasure_iff hr]
    exact hbelow.mono (mul_le_mul_of_nonneg_left (ancestor_depth hQ n hM hδ hsmall htop) hr.le)
  have heq : (betaSq par ν s k 0 1).toReal = δ^2 := by
    have h := betaSq_normalizeMeasure (s := s) μ k hr x x zero_lt_one
    rw [par_homogeneous.normalizeMap_center,mul_one] at h
    exact (congrArg ENNReal.toReal h).trans hβ
  obtain ⟨V,e,_,hu,hf⟩ := hsel ν hν hz δ hδ (by linarith) heq hdiam
    (fun R hR hR' => hg d k μ x r δ n y hr hδ hsmall htop hy hanc R hR
      (by linarith [sq_nonneg δ⁻¹]))
  obtain ⟨a,U,c,_,hcomp⟩ := hplane
  exact hdet ν hν (hsp.normalize s x hr) hz δ hδ hδε hdiam _ hf (htest _ V e hu)
    ⟨_,U,c,flatApprox_normalize hr hcomp⟩

end Parabolic
