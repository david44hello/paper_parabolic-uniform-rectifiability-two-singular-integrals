-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Mathlib

@[expose] public section
open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace ContDiff
noncomputable section
namespace Parabolic

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev Point (d : ℕ) := Space d × ℝ
abbrev Diff (d : ℕ) := Point d → Point d → Point d
variable {d : ℕ}

/-- Parabolic subtraction. In the group case the second argument is inverted on the left. -/
def par : Diff d := fun p q => p - q

def gauge (z : Point d) : ℝ := Real.sqrt (Real.sqrt (‖z.1‖ ^ 4 + 16 * z.2 ^ 2))

def scale (r : ℝ) (z : Point d) : Point d := (r • z.1, r ^ 2 * z.2)

def ball (δ : Diff d) (p : Point d) (r : ℝ) : Set (Point d) :=
  {q | gauge (δ p q) < r}

def closedBall (δ : Diff d) (p : Point d) (r : ℝ) : Set (Point d) :=
  {q | gauge (δ p q) ≤ r}

/-- For nonnegative radii, strict inequality below the support diameter, including when the diameter is infinite. -/
def Below (δ : Diff d) (μ : Measure (Point d)) (r : ℝ) : Prop :=
  ∃ x ∈ μ.support, ∃ y ∈ μ.support, r < gauge (δ x y)

structure ADR (δ : Diff d) (s C : ℝ) (μ : Measure (Point d)) : Prop where
  regular : μ.Regular
  diameter : Below δ μ 0
  positive : 0 < C
  bounds : ∀ p ∈ μ.support, ∀ r : ℝ, 0 < r → Below δ μ r →
    ENNReal.ofReal (r ^ s / C) ≤ μ (ball δ p r) ∧
    μ (ball δ p r) ≤ ENNReal.ofReal (C * r ^ s)

def heat (s : ℝ) (z : Point d) : ℝ :=
  if z.2 = 0 then 0
  else |z.2| ^ (-(s + 1) / 2) * Real.exp (-(‖z.1‖ ^ 2) / (4 * |z.2|))

def evenHeat (s : ℝ) (z : Point d) : Space d := heat s z • z.1
def forwardHeat (s : ℝ) (z : Point d) : Space d := if 0 < z.2 then evenHeat s z else 0

def scalar (s : ℝ) (z : Point d) : ℝ :=
  gauge z ^ (-s) * (1 - 8 * s * z.2 ^ 2 / gauge z ^ 4)
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

def integralOn (δ : Diff d) (μ : Measure (Point d)) (K : Point d → F)
    (f : Point d → ℝ) (I : Set ℝ) (p : Point d) : F :=
  ∫ q in {q | gauge (δ p q) ∈ I}, f q • K (δ p q) ∂μ

def Converges (δ : Diff d) (μ : Measure (Point d)) (K : Point d → F)
    (f : Point d → ℝ) (I : Set ℝ) : Prop :=
  ∀ᵐ p ∂μ, IntegrableOn (fun q => f q • K (δ p q)) {q | gauge (δ p q) ∈ I} μ

def Annular (δ : Diff d) (μ : Measure (Point d)) (K : Point d → F) (M : ℝ) : Prop :=
  ∀ a b : ℝ, 0 < a → a < b → ∀ f : Point d → ℝ, MemLp f 2 μ →
    Converges δ μ K f (Ioo a b) ∧ MemLp (integralOn δ μ K f (Ioo a b)) 2 μ ∧
    eLpNorm (integralOn δ μ K f (Ioo a b)) 2 μ ≤ ENNReal.ofReal M * eLpNorm f 2 μ

def maximal (δ : Diff d) (μ : Measure (Point d)) (K : Point d → F)
    (f : Point d → ℝ) (p : Point d) : ℝ≥0∞ :=
  ⨆ a : ℝ, ⨆ (_ : 0 < a), ENNReal.ofReal ‖integralOn δ μ K f (Ioi a) p‖

def MaxBound (δ : Diff d) (μ : Measure (Point d)) (K : Point d → F) (M : ℝ) : Prop :=
  ∀ f : Point d → ℝ, MemLp f 2 μ →
    (∀ a : ℝ, 0 < a → Converges δ μ K f (Ioi a)) ∧ MemLp (maximal δ μ K f) 2 μ ∧
    eLpNorm (maximal δ μ K f) 2 μ ≤ ENNReal.ofReal M * eLpNorm f 2 μ

/-- Uniform derivative bounds on the fixed annulus, applied to every positive parabolic dilate. -/
def OddClass (s : ℝ) (B : ℕ → ℝ) (K : Point d → ℝ) : Prop :=
  (∀ x t, (x,t) ≠ (0 : Point d) → K (-x,t) = -K (x,t)) ∧
    ContDiffOn ℝ ∞ K ({0}ᶜ : Set (Point d)) ∧
    ∀ j r, 0 < r → ∀ z : Point d, gauge z ∈ Icc (1 / 2) 2 →
      ‖iteratedFDeriv ℝ j (fun w => r ^ s * K (scale r w)) z‖ ≤ B j

def spatialDistance (a : Space d) (V : Submodule ℝ (Space d)) (q : Point d) : ℝ :=
  Metric.infDist (q.1 - a) (V : Set (Space d))

def betaSq (δ : Diff d) (μ : Measure (Point d)) (s : ℝ) (k : ℕ)
    (p : Point d) (r : ℝ) : ℝ≥0∞ :=
  ⨅ a : Space d, ⨅ V : Submodule ℝ (Space d), ⨅ (_ : Module.finrank ℝ V = k),
    ENNReal.ofReal (r ^ (-s - 2)) *
      ∫⁻ q in ball δ p r, ENNReal.ofReal (spatialDistance a V q ^ 2) ∂μ

def Packing (δ : Diff d) (μ : Measure (Point d)) (s : ℝ)
    (g : Point d → ℝ → ℝ≥0∞) (M : ℝ) : Prop :=
  ∀ p ∈ μ.support, ∀ R : ℝ, 0 < R →
    (∫⁻ q in ball δ p R, (∫⁻ r in Ioo (0 : ℝ) R, g q r / ENNReal.ofReal r) ∂μ)
      ≤ ENNReal.ofReal (M * R ^ s)

def Square (δ : Diff d) (μ : Measure (Point d)) (s : ℝ) (k : ℕ) (M : ℝ) : Prop :=
  Packing δ μ s (betaSq δ μ s k) M

def Projection (μ : Measure (Point d)) (c : ℝ) : Prop :=
  ∀ p ∈ μ.support, ∀ r : ℝ, 0 < r → Below par μ r →
    ENNReal.ofReal (c * r ^ 2) ≤ volume (Prod.snd '' (μ.support ∩ closedBall par p r))

def Power (μ : Measure (Point d)) (s M θ : ℝ) : Prop :=
  ∀ p ∈ μ.support, ∀ r : ℝ, 0 < r → Below par μ r → ∀ U : Set ℝ, MeasurableSet U →
    μ (ball par p r ∩ Prod.snd ⁻¹' U) ≤
      ENNReal.ofReal (M * r ^ s) * (volume U / ENNReal.ofReal (r ^ 2)) ^ θ


/-- The standard complex structure in coordinates split into two equal blocks. -/
def rotate {n : ℕ} (z : Space (n+n)) : Space (n+n) :=
  WithLp.toLp 2 (Fin.addCases (fun i : Fin n => -z (Fin.natAdd n i))
    (fun i : Fin n => z (Fin.castAdd n i)))

def groupDiff (n : ℕ) : Diff (n+n) := fun p q =>
  (p.1 - q.1, p.2 - q.2 - inner ℝ (rotate q.1) p.1 / 2)

def horizontal {n : ℕ} (s : ℝ) (z : Point (n+n)) : Space (n+n) :=
  (gauge z ^ (s + 3))⁻¹ • (‖z.1‖ ^ 2 • z.1 + (4 * z.2) • rotate z.1)

/-- For par and groupDiff, left translation of plane volume in orthonormal coordinates times the time factor. -/
def productModel (δ : Diff d) {m : ℕ} (g : Point d) (L : Space m →ₗᵢ[ℝ] Space d)
    (ν : Measure ℝ) : Measure (Point d) :=
  ((volume : Measure (Space m)).prod ν).map
    (fun z : Point m => δ (L z.1, z.2) (-g))

def Isotropic (δ : Diff d) {m : ℕ} (L : Space m →ₗᵢ[ℝ] Space d) : Prop :=
  ∀ x y, (δ (L x,0) (L y,0)).2 = 0

def LocalProduct (δ : Diff d) (m : ℕ) (B : Set (Point d)) (σ : Measure (Point d)) : Prop :=
  ∃ (g : Point d) (L : Space m →ₗᵢ[ℝ] Space d) (ν : Measure ℝ),
    Isotropic δ L ∧ ν.Regular ∧ ν ≠ 0 ∧
    σ.restrict B = (productModel δ g L ν).restrict B

def discrepancy (δ : Diff d) (μ σ : Measure (Point d)) (B : Set (Point d)) : ℝ≥0∞ :=
  ⨆ f : Point d → ℝ, ⨆ (_ : tsupport f ⊆ B),
    ⨆ (_ : ∀ x y, |f x - f y| ≤ gauge (δ x y)),
      ENNReal.ofReal |(∫ x, f x ∂μ) - ∫ x, f x ∂σ|

def productError (δ : Diff d) (μ : Measure (Point d)) (s C : ℝ)
    (m : ℕ) (p : Point d) (r : ℝ) : ℝ≥0∞ :=
  ⨅ σ : Measure (Point d), ⨅ (_ : ADR δ s C σ),
    ⨅ (_ : LocalProduct δ m (ball δ p (3*r)) σ),
      ENNReal.ofReal (r ^ (-s - 1)) * discrepancy δ μ σ (ball δ p (3*r))

def HSDC (δ : Diff d) (μ : Measure (Point d)) (s C : ℝ) (k : ℕ) (ε M : ℝ) : Prop :=
  Packing δ μ s (fun p r =>
    if min (productError δ μ s C (k+1) p r) (productError δ μ s C (k+2) p r) <
      ENNReal.ofReal ε then 1 else 0) M

def Spread (μ : Measure (Point d)) (b : ℝ) : Prop :=
  ∀ p ∈ μ.support, ∀ r : ℝ, 0 < r → Below par μ r →
    ∃ u ∈ μ.support ∩ ball par p r, ∃ v ∈ μ.support ∩ ball par p r, b * r ^ 2 ≤ |u.2 - v.2|

def Flat (μ : Measure (Point d)) (k : ℕ) (c : ℝ → ℝ) : Prop :=
  (∀ ε : ℝ, 0 < ε → 0 < c ε) ∧
  ∀ ε : ℝ, 0 < ε → ∀ p ∈ μ.support, ∀ R : ℝ, 0 < R → Below par μ R →
    ∃ y ∈ μ.support, ∃ r : ℝ, c ε * R ≤ r ∧ ball par y (2*r) ⊆ ball par p R ∧
      ∃ (a : Space d) (V : Submodule ℝ (Space d)), Module.finrank ℝ V = k ∧
        ∃ e : ℝ, e < ε * r ∧ ∀ q ∈ μ.support ∩ ball par y r, spatialDistance a V q ≤ e
end Parabolic
namespace Parabolic
variable {d : ℕ}

/-- Geometric condition (i), with the dimension conclusion included. -/
def Geometric (μ : Measure (Point d)) (s M : ℝ) : Prop :=
  ∃ k : ℕ, k < d ∧ s = (k : ℝ) + 2 ∧ Square par μ s k M

/-- For M > 0 each alternative has one common upper bound M and, if needed, lower bound 1/M. -/
def Criterion (μ : Measure (Point d)) (s M : ℝ) : Prop :=
  Geometric μ s M ∨
    ((Annular par μ (forwardHeat s) M ∨ Annular par μ (evenHeat s) M) ∧
     (Annular par μ (scalar s) M ∨ Projection μ M⁻¹))

/-- Theorem 1.1. All bounds are chosen before the measure and the test kernel. -/
def MainTarget : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ s : ℝ, 0 < s → s < (d : ℝ) + 2 →
  ∀ C M : ℝ, 0 < C → 0 < M →
  ∃ N c θ : ℝ, 0 < N ∧ 0 < c ∧ 0 < θ ∧
    (∀ μ : Measure (Point d), ADR par s C μ → Criterion μ s M →
      Geometric μ s N ∧ Annular par μ (forwardHeat s) N ∧ Annular par μ (evenHeat s) N ∧
      Annular par μ (scalar s) N ∧ Projection μ c ∧ MaxBound par μ (scalar s) N ∧
      MaxBound par μ (forwardHeat s) N ∧ MaxBound par μ (evenHeat s) N ∧ Power μ s N θ) ∧
    (∀ B : ℕ → ℝ, ∃ L : ℝ, 0 < L ∧
      ∀ μ : Measure (Point d), ADR par s C μ → Criterion μ s M →
        ∀ K : Point d → ℝ, OddClass s B K → MaxBound par μ K L)

/-- Theorem 1.2 in codimensions one and two. -/
def LowCodimTarget : Prop :=
  ∀ (d k : ℕ), k < d → d ≤ k + 2 →
    let s : ℝ := (k : ℝ) + 2
    ∀ C M : ℝ, 0 < C → 0 < M →
      (∃ N η : ℝ, 0 < N ∧ 0 < η ∧ ∀ μ : Measure (Point d), ADR par s C μ →
        Square par μ s k M → HSDC par μ s C k η N ∧
          Annular par μ (forwardHeat s) N ∧ Annular par μ (evenHeat s) N) ∧
      (∀ ε : ℝ, 0 < ε → ∃ N : ℝ, 0 < N ∧ ∀ μ : Measure (Point d), ADR par s C μ →
        HSDC par μ s C k ε M →
          (Annular par μ (forwardHeat s) M ∨ Annular par μ (evenHeat s) M) →
          Square par μ s k N)

/-- Theorem 1.2 in each higher codimension. -/
def HighCodimTarget : Prop :=
  ∀ (d k : ℕ), k + 3 ≤ d →
    let s : ℝ := (k : ℝ) + 2
    ∃ (μ : Measure (Point d)) (C ε M : ℝ), ADR par s C μ ∧ IsCompact μ.support ∧
      0 < ε ∧ 0 < M ∧ HSDC par μ s C k ε M ∧
      (∀ p ∈ μ.support, ∀ q ∈ μ.support, p ≠ q →
        forwardHeat s (par p q) = 0 ∧ evenHeat s (par p q) = 0) ∧
      ¬ ∃ N : ℝ, 0 < N ∧ Square par μ s k N

def Bounded (δ : Diff d) (μ : Measure (Point d))
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (K : Point d → F) : Prop :=
  ∃ M : ℝ, 0 < M ∧ Annular δ μ K M

def StrongLemma (δ : Diff d) (μ : Measure (Point d)) (s : ℝ) (k : ℕ) : Prop :=
  ∃ M : ℝ, 0 < M ∧ Square δ μ s k M

/-- Corollary 7.1 for n positive, 0 ≤ k < 2n and (k + 2)-ADR measures.
Both kernels use the group difference. -/
def GroupTarget : Prop :=
  ∀ (n k : ℕ), 0 < n → k < n + n →
    let δ := groupDiff n
    let s : ℝ := (k : ℝ) + 2
    ∀ (μ : Measure (Point (n+n))) (C : ℝ), ADR δ s C μ →
      (StrongLemma δ μ s k ↔ Bounded δ μ (horizontal s) ∧ Bounded δ μ (scalar s)) ∧
      (StrongLemma δ μ s k →
        ∃ M : ℝ, 0 < M ∧ MaxBound δ μ (horizontal s) M ∧ MaxBound δ μ (scalar s) M)
end Parabolic
namespace Parabolic
variable {d : ℕ}
/-- An untruncated real kernel operator with a.e. absolute convergence and an L² bound. -/
def OpBound (δ : Diff d) (μ : Measure (Point d)) (K : Point d → ℝ) (M : ℝ) : Prop :=
  ∀ f : Point d → ℝ, MemLp f 2 μ →
    (∀ᵐ p ∂μ, Integrable (fun q => K (δ p q) * f q) μ) ∧
    MemLp (fun p => ∫ q, K (δ p q) * f q ∂μ) 2 μ ∧
    eLpNorm (fun p => ∫ q, K (δ p q) * f q ∂μ) 2 μ ≤ ENNReal.ofReal M * eLpNorm f 2 μ

/-- Smaller radii have larger indices. -/
def dyadicRadius (i : ℤ) : ℝ := (2 : ℝ) ^ (-i)

/-- For finite ball masses, integrable pairings and 0 < γ < 1 this tests weak boundedness
with a Hölder input on the support. Both functions may be set to zero off the support. -/
def WeakBoundedness (δ : Diff d) (μ : Measure (Point d)) (K : Point d → ℝ) (γ W : ℝ) : Prop :=
  ∀ x ∈ μ.support, ∀ R : ℝ, 0 < R → ∀ f g : Point d → ℝ,
    Measurable f → Measurable g →
    Function.support f ⊆ ball δ x R → Function.support g ⊆ ball δ x R →
    (∀ p, |f p| ≤ 1) → (∀ p, |g p| ≤ 1) →
    (∀ p ∈ μ.support, ∀ q ∈ μ.support, |f p - f q| ≤ (gauge (δ p q) / R)^γ) →
    |∫ p, g p * (∫ q, K (δ p q) * f q ∂μ) ∂μ| ≤ W * μ.real (ball δ x R)
end Parabolic
open Filter
open scoped Topology
namespace Parabolic.Inputs

/-- Reverse direction of Cao, Theorem 1.1, with the stronger all-scale packing
hypothesis when k < n. Used only for the group corollary. -/
def CaoReverse : Prop :=
  ∀ (n k : ℕ), 0 < n → k < n + n →
    let δ := groupDiff n
    let s : ℝ := (k : ℝ) + 2
    ∀ (μ : Measure (Point (n+n))) (C : ℝ), ADR δ s C μ →
      Bounded δ μ (horizontal s) →
      (k < n → ∃ ε M : ℝ, 0 < ε ∧ 0 < M ∧ HSDC δ μ s C k ε M) →
      StrongLemma δ μ s k
variable {d : ℕ}

def WeakOn (μ : ℕ → Measure (Point d)) (ν : Measure (Point d))
    (U : Set (Point d)) : Prop :=
  ∀ f : Point d → ℝ, Continuous f → HasCompactSupport f → tsupport f ⊆ U →
    Tendsto (fun j => ∫ x, f x ∂μ j) atTop (𝓝 (∫ x, f x ∂ν))

/-- Hoffman–Jaye, Lemma 2.5, restricted to higher-dimensional models.
The approximating product measures here are genuine translated products on the whole space. -/
def ProductLimit (δ : Diff d) : Prop :=
  ∀ k m : ℕ, k < m → m ≤ d → ∀ r R : ℝ, 0 < r → r < R →
  ∀ (μ σ : ℕ → Measure (Point d)) (ν : Measure (Point d)),
    (∀ j, (μ j).Regular) → ν.Regular → 0 ∈ ν.support →
    WeakOn μ ν (ball δ 0 R) →
    (∀ j, ∃ (g : Point d) (L : Space m →ₗᵢ[ℝ] Space d) (γ : Measure ℝ),
      Isotropic δ L ∧ γ.Regular ∧ γ ≠ 0 ∧ σ j = productModel δ g L γ) →
    Tendsto (fun j => discrepancy δ (μ j) (σ j) (ball δ 0 R)) atTop (𝓝 0) →
    ∃ (L : Space m →ₗᵢ[ℝ] Space d) (γ : Measure ℝ),
      Isotropic δ L ∧ γ.Regular ∧
        ν.restrict (ball δ 0 r) = (productModel δ 0 L γ).restrict (ball δ 0 r)

def HoffmanJaye25 : Prop :=
  (∀ d : ℕ, 0 < d → ProductLimit (par (d := d))) ∧
  (∀ n : ℕ, 0 < n → ProductLimit (groupDiff n))

/-- Hoffman–Jaye, Theorem 7.1(A), operator part for the unbounded time example.
The radius on the time line in the hypothesis uses the square-root metric. -/
def HoffmanJaye71A : Prop :=
  ∀ (d k : ℕ), k < d → ∀ (L : Space (k+1) →ₗᵢ[ℝ] Space d) (γ : Measure ℝ),
    γ.Regular → γ ≠ 0 →
    (∃ C : ℝ, 0 < C ∧ ∀ t ∈ γ.support, ∀ r : ℝ, 0 < r →
      ENNReal.ofReal (r / C) ≤ γ {u | 2 * Real.sqrt |t-u| < r} ∧
      γ {u | 2 * Real.sqrt |t-u| < r} ≤ ENNReal.ofReal (C * r)) →
    ∀ (B : ℕ → ℝ) (K : Point d → ℝ), OddClass ((k : ℝ)+2) B K →
      ∃ M : ℝ, 0 < M ∧ MaxBound par (productModel par 0 L γ) K M


/-- The forward annular implication of Cao, Theorem 1.1.
The extra packing conclusion for k < n is not needed here. -/
def CaoForward : Prop :=
  ∀ (n k : ℕ), 0 < n → k < n+n →
    let δ := groupDiff n
    let s : ℝ := (k:ℝ)+2
    ∀ (μ : Measure (Point (n+n))) (C : ℝ), ADR δ s C μ →
      StrongLemma δ μ s k → Bounded δ μ (horizontal s)

/-- Size (1.5) and regularity (1.6) for a power dominating function,
with exponent one and the two differences bounded separately. -/
def StandardKernel (δ : Diff d) (s B : ℝ) (K : Point d → ℝ) : Prop :=
  Measurable K ∧ ∀ x y z : Point d, 0 < gauge (δ x y) →
    gauge (δ x z) ≤ gauge (δ x y) / 2 →
    ‖K (δ x y)‖ ≤ B * gauge (δ x y) ^ (-s) ∧
    ‖K (δ x y) - K (δ z y)‖ ≤ B * gauge (δ x z) * gauge (δ x y) ^ (-s-1) ∧
    ‖K (δ y x) - K (δ y z)‖ ≤ B * gauge (δ x z) * gauge (δ x y) ^ (-s-1)

/-- The off-diagonal kernel identity as a pairing on separated supports.
The interval contains every contributing distance. -/
def Associated (δ : Diff d) (μ : Measure (Point d)) (K : Point d → ℝ)
    (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) : Prop :=
  ∀ (f g : Point d → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ),
    ∀ a b : ℝ, 0 < a → a < b →
    (∀ p q, g p ≠ 0 → f q ≠ 0 → gauge (δ p q) ∈ Ioo a b) →
      inner ℝ (T (hf.toLp f)) (hg.toLp g) =
        ∫ p, g p * integralOn δ μ K f (Ioo a b) p ∂μ

/-- Metric, separability and geometric doubling in the coordinates of the paper. -/
structure MetricData (δ : Diff d) (N : ℕ) : Prop where
  continuous : Continuous (Function.uncurry δ)
  sep : ∀ p q, gauge (δ p q) = 0 ↔ p = q
  symm : ∀ p q, gauge (δ p q) = gauge (δ q p)
  triangle : ∀ p q z, gauge (δ p z) ≤ gauge (δ p q) + gauge (δ q z)
  dense : ∃ D : Set (Point d), D.Countable ∧
    ∀ p r, 0 < r → ∃ q ∈ D, gauge (δ p q) < r
  doubling : ∀ p r, 0 < r → ∃ I : Finset (Point d), I.card ≤ N ∧
    ball δ p r ⊆ ⋃ q ∈ I, ball δ q (r/2)

/-- Hytönen–Liu–Yang–Yang Corollary 1.1(i), p = 2. Only the norm
inequality for the given measure, kernel and operator is used.
The dominating function is A times the s-th power of the radius. -/
def HLYY11i (δ : Diff d) : Prop :=
  ∀ N : ℕ, MetricData δ N → ∀ s A B M : ℝ, 0 < s → 0 < A → 0 < B → 0 < M →
    ∀ μ : Measure (Point d), μ.Regular → (∀ p, μ {p} = 0) →
      (∀ p r, 0 < r → μ (ball δ p r) ≤ ENNReal.ofReal (A * r ^ s)) →
      ∀ K : Point d → ℝ, StandardKernel δ s B K →
      ∀ T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, ‖T‖ ≤ M → Associated δ μ K T →
        ∃ L : ℝ, 0 < L ∧ ∀ f : Point d → ℝ, MemLp f 2 μ →
          (∀ a : ℝ, 0 < a → Converges δ μ K f (Ioi a)) →
          AEStronglyMeasurable (maximal δ μ K f) μ →
          eLpNorm (maximal δ μ K f) 2 μ ≤ ENNReal.ofReal L * eLpNorm f 2 μ


/-- Quantitative sufficiency from the proof of Auscher–Hytönen,
Theorem 12.3, pp. 28–29, with the Borel convention of the addendum.
For symmetric finite-range kernels the two tests coincide. The input
includes weak boundedness for every 0 < γ < 1 and an explicit estimate
of the constant component when one ball contains the entire support. -/
def AH123On (n : ℕ) (S : Set (Measure (Point (n+n)))) : Prop :=
  let δ := groupDiff n
  ∀ (N : ℕ), MetricData δ N →
  ∀ (s A D B H : ℝ),
    0 < s → 0 < A → 0 < D → 0 < B → 0 < H →
    ∀ W : ℝ → ℝ, (∀ γ, 0 < γ → γ < 1 → 0 < W γ) →
    ∃ M : ℝ, 0 < M ∧ ∀ μ ∈ S, μ.Regular →
    (∀ p r, 0 < r → μ (ball δ p r) ≤ ENNReal.ofReal (A * r ^ s)) →
    (∀ p ∈ μ.support, ∀ r : ℝ, 0 < r → μ (ball δ p (2*r)) ≤
      ENNReal.ofReal D * μ (ball δ p r)) →
    ∀ K : Point (n+n) → ℝ,
      Continuous K → HasCompactSupport K → (∀ᶠ z in 𝓝 0, K z = 0) →
      (∀ x y, K (δ x y) = K (δ y x)) → StandardKernel δ s B K →
      (∃ P : ℝ, 0 < P ∧ OpBound δ μ K P) →
      (∀ γ : ℝ, 0 < γ → γ < 1 → WeakBoundedness δ μ K γ (W γ)) →
      (∀ x ∈ μ.support, ∀ R : ℝ, 0 < R → ∃ a : ℝ,
        IntegrableOn (fun p => (∫ q, K (δ p q) ∂μ) - a) (ball δ x R) μ ∧
        (∫ p in ball δ x R, |(∫ q, K (δ p q) ∂μ) - a| ∂μ) ≤ H * μ.real (ball δ x R)) →
      (∀ x ∈ μ.support, ∀ R : ℝ, 0 < R → μ.support ⊆ ball δ x R →
        (∫ p, |∫ q, K (δ p q) ∂μ| ∂μ) ≤ H * μ.real univ) →
      OpBound δ μ K M

/-- A fixed measure suffices in Corollary 7.1. -/
def AH123 (n : ℕ) : Prop := ∀ μ, AH123On n {μ}

/-- For regular measures and positive radii, compare with one vertical
plane on the inner part of the fitting ball as in Cao (4.4). -/
def PlaneFit (δ : Diff d) (μ : Measure (Point d)) (k : ℕ) (s : ℝ)
    (x : Point d) (r e : ℝ) : Prop :=
  ∃ (a : Space d) (L : Space k →ₗᵢ[ℝ] Space d) (c : ℝ), 0 ≤ c ∧
    ∀ (f : Point d → ℝ) (B : ℝ), 0 ≤ B → Continuous f →
    tsupport f ⊆ ball δ x (100*r) →
    (∀ p q, |f p - f q| ≤ B * gauge (δ p q)) →
      |(∫ p, f p ∂μ) - c * ∫ v : Space k, ∫ t : ℝ, f (a + L v,t)| ≤
        r ^ (s+1) * e * B

/-- Cao (4.3)–(4.4) on retained dyadic levels. With aperture L₀ ≥ 200,
take L = 10 L₀ and eᵢ equal to aᵢ times the constant in (4.4).
Use (4.3) on the threefold ball. The bound A includes the square
of that constant. The choice of net and sampling are separate. -/
def Cao43_44On (n k : ℕ) (S : Set (Measure (Point (n+n)))) : Prop :=
  let δ := groupDiff n
  let s := (k:ℝ)+2
  0 < n → k < n+n → ∀ C M : ℝ, 0 < C → 0 < M →
    ∃ L A : ℝ, 1000 ≤ L ∧ 0 < A ∧ ∀ μ ∈ S, ADR δ s C μ →
      Square δ μ s k M → ∃ e : ℤ → Point (n+n) → ℝ,
      (∀ i, Below δ μ (L * dyadicRadius i) →
        ∀ x ∈ μ.support, 0 ≤ e i x ∧
          PlaneFit δ μ k s x (dyadicRadius i) (e i x)) ∧
      ∀ p ∈ μ.support, ∀ R : ℝ, 0 < R → Below δ μ (R/2) →
        ∀ I : Finset ℤ, (∀ i ∈ I, dyadicRadius i ≤ R ∧ Below δ μ (L * dyadicRadius i)) →
        (∑ i ∈ I, ∫⁻ x in ball δ p (3*R), ENNReal.ofReal ((e i x)^2) ∂μ) ≤
          ENNReal.ofReal (A * R^s)

/-- The group corollary only invokes (4.3)–(4.4) at a single measure. -/
def Cao43_44 (n k : ℕ) : Prop := ∀ μ, Cao43_44On n k {μ}
end Parabolic.Inputs
namespace Parabolic
variable {k : ℕ}

def compactHeatEquation (v : Point k → ℝ) : Prop :=
  ∀ ψ : Point k → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → (∫ p, ψ p) = 0 →
    (∫ p, v p * ∫ w : Point k, (2*ψ p - ψ (p+w) - ψ (p-w))/2 *
        heat ((k:ℝ)+2) w) = 0
end Parabolic
namespace Parabolic
variable {j d : ℕ}

def linearChart (L : Space j →ₗᵢ[ℝ] Space d) (p : Point j) : Point d := (L p.1,p.2)

/-- Inclusion into the first spatial block of the Heisenberg group. -/
def firstBlock (d : ℕ) : Space d →ₗᵢ[ℝ] Space (d+d) where
  toFun x := WithLp.toLp 2 (Fin.addCases (fun i : Fin d => x i) (fun _ : Fin d => (0:ℝ)))
  map_add' := by
    intro x y
    ext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;>
      simp only [PiLp.add_apply, Fin.addCases_left, Fin.addCases_right, add_zero]
  map_smul' := by
    intro a x
    ext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;>
      simp only [PiLp.smul_apply, Fin.addCases_left, Fin.addCases_right,
        RingHom.id_apply, smul_zero]
  norm_map' := by
    intro x
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_add]
    simp only [LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
      Fin.addCases_left, Fin.addCases_right, inner_zero_right,
      Finset.sum_const_zero, add_zero]

def subgroup (d : ℕ) := linearChart (firstBlock d)
def lifted (μ : Measure (Point d)) : Measure (Point (d+d)) := μ.map (subgroup d)
variable {X : Type} [MeasurableSpace X]

/-- A measurable nested partition below one top. Indexing a cell by
any of its points avoids giving the same cell different names along a path.
Finiteness is required separately on each level. -/
structure StopGrid (S : Set X) where
  cell : ℕ → X → Set X
  root : ∀ x ∈ S, cell 0 x = S
  finite : ∀ i, (cell i '' S).Finite
  meas : ∀ i x, x ∈ S → MeasurableSet (cell i x)
  mem : ∀ i x, x ∈ S → x ∈ cell i x
  sub : ∀ i x, x ∈ S → cell i x ⊆ S
  same : ∀ i x, x ∈ S → ∀ y ∈ cell i x, cell i y = cell i x
  nest : ∀ i j, i ≤ j → ∀ x ∈ S, cell j x ⊆ cell i x
namespace StopGrid
variable {S : Set X} (G : StopGrid S)

/-- Measurable subtrees, with generation numbers relative to the top.
When x belongs to S, each active set consists of whole cells. -/
def Tree (x : X) (i n : ℕ) (D : ℕ → Set X) : Prop :=
  (∀ j < n, MeasurableSet (D j) ∧ D j ⊆ G.cell i x ∧
    ∀ y ∈ D j, G.cell (i+j) y ⊆ D j) ∧
  ∀ j < n, ∀ t ≤ j, D j ⊆ D t

/-- For square-integrable coefficients, sum of squared L² norms on active sets in generations i through i+n−1. -/
def cost (μ : Measure X) (f : ℕ → X → ℝ) (D : ℕ → Set X) (i n : ℕ) : ℝ :=
  ∑ t ∈ Finset.range n, ∫ p in D t, (f (i+t) p)^2 ∂μ

/-- For finite top mass and square-integrable coefficients, bound the finite-tree
plane discrepancy cost by P times the sum of top mass and beta cost. -/
def PlanePacking (G : StopGrid S) (μ : Measure X) (β α : ℕ → X → ℝ) (P : ℝ) : Prop :=
  ∀ x ∈ S, ∀ i n D, G.Tree x i n D →
    cost μ α D i n ≤ P * (μ.real (G.cell i x) + cost μ β D i n)
end StopGrid

/-- For R > 0 and Q ≥ 2, the top cube has length R and successive lengths have ratio 1/Q. -/
structure Lattice (μ : Measure (Point d)) (S : Set (Point d)) (Q R c J : ℝ)
    extends StopGrid S where
  inhabited : S.Nonempty
  supp : S ⊆ μ.support
  center : ℕ → Point d → Point d
  center_mem : ∀ i p, p ∈ S → center i p ∈ cell i p
  center_eq : ∀ i p, p ∈ S → ∀ q ∈ cell i p, center i q = center i p
  inner : ∀ i p, p ∈ S → μ.support ∩ ball par (center i p) (c * (R / Q^i)) ⊆ cell i p
  outer : ∀ i p, p ∈ S → cell i p ⊆ ball par (center i p) (J * (R / Q^i))

/-- The ambient test on the original ball for regular measures and positive radii in Heisenberg coordinates.
The time coordinate on a vertical plane ranges over the whole line. -/
def GroupComparison (ν : Measure (Point (d+d))) (k : ℕ) (s : ℝ)
    (x : Point (d+d)) (r L ε : ℝ) : Prop :=
  ∃ (a : Space (d+d)) (U : Space k →ₗᵢ[ℝ] Space (d+d)) (c : ℝ), 0 ≤ c ∧
    ∀ f : Point (d+d) → ℝ, Continuous f → HasCompactSupport f →
    tsupport f ⊆ ball (groupDiff d) x (r*L) →
    ∀ B : ℝ, 0 ≤ B → (∀ p q, |f p-f q| ≤ B*gauge (groupDiff d p q)) →
    |(∫ p, f p ∂ν) - c * ∫ z : Point k, f (a + U z.1,z.2)| ≤ B*(r^(s+1)*ε)

def groupAlpha (ν : Measure (Point (d+d))) (k : ℕ) (s : ℝ)
    (x : Point (d+d)) (r L : ℝ) : ℝ≥0∞ :=
  ⨅ ε : ℝ, ⨅ (_ : 0 ≤ ε), ⨅ (_ : GroupComparison ν k s x r L ε), ENNReal.ofReal ε

/-- The bad-plane cost needed in the stopping argument. It is truncated,
so its square is bounded by the square of the ambient alpha number. -/
def Lattice.ambient {μ : Measure (Point d)} {S : Set (Point d)} {Q R c J : ℝ}
    (G : Lattice μ S Q R c J) (k : ℕ) (s L : ℝ) (i : ℕ) (p : Point d) : ℝ :=
  S.indicator (fun q =>
    (min 1 (groupAlpha (lifted μ) k s (subgroup d (G.center i q)) (R/Q^i) L)).toReal) p
namespace Lattice
variable {μ : Measure (Point d)} {S : Set (Point d)} {Q R c J : ℝ} (G : Lattice μ S Q R c J)

/-- On the top this is the beta coefficient of the pushed-forward measure
when its square is finite. It is zero for infinite square and off the top. -/
def liftedBeta (k : ℕ) (s h : ℝ) (i : ℕ) (p : Point d) : ℝ :=
  S.indicator (fun q => Real.sqrt (betaSq (groupDiff d) (lifted μ) s k
    (subgroup d (G.center i q)) (h * (R / Q^i))).toReal) p
end Lattice
namespace Inputs

/-- Cao, Section 2.1 and Lemma 3.1, for measures supported on the first
spatial block times the time line. A grid on this subgroup is written in
its isometric parabolic coordinates. Both coefficients are ambient.
The retained cells meet the ball of radius r and have a common lattice
length R with r ≤ R ≤ Qr. Their centers are separated and the
family is finite. The scale ratio and the beta enlargement are fixed
before the aperture of the plane test. Truncating alpha at one weakens
the asserted estimate. -/
def Cao31 (d k : ℕ) : Prop :=
  0 < d → k < d →
  let s := (k:ℝ)+2
  ∀ C : ℝ, 0 < C →
    ∃ Q c J h : ℝ, 2 ≤ Q ∧ 0 < c ∧ c ≤ 1 ∧ 1 ≤ J ∧ 10*(1+J) < h ∧
    ∀ L : ℝ, 1 ≤ L → ∃ P : ℝ, 0 < P ∧
    ∀ μ : Measure (Point d), ADR (groupDiff d) s C (lifted μ) →
    ∀ x ∈ μ.support, ∀ r : ℝ, 0 < r → Below (groupDiff d) (lifted μ) (Q*r) →
    ∃ R : ℝ, r ≤ R ∧ R ≤ Q*r ∧ ∃ I : Finset (Set (Point d)),
      (↑I : Set (Set (Point d))).PairwiseDisjoint id ∧
      μ.support ∩ ball par x r ⊆ ⋃ S ∈ I, S ∧
      ∀ S ∈ I, (S ∩ ball par x r).Nonempty ∧
        ∃ G : Lattice μ S Q R c J,
          G.toStopGrid.PlanePacking μ (G.liftedBeta k s h) (G.ambient k s L) P
end Inputs
end Parabolic
namespace Parabolic

/-- For finite ball masses, test mean oscillation with a freely chosen constant on each positive-radius support-centered ball. -/
def MeanOsc (δ : Diff d) (μ : Measure (Point d)) (F : Point d → ℝ) (D : ℝ) : Prop :=
  ∀ x ∈ μ.support, ∀ R : ℝ, 0 < R → ∃ a : ℝ,
    IntegrableOn (fun p => F p - a) (ball δ x R) μ ∧
    (∫ p in ball δ x R, |F p - a| ∂μ) ≤ D * μ.real (ball δ x R)
namespace Inputs

/-- One side of the quantitative T(1) hypotheses, with oscillation modulo constants.
For integrable kernel sections and finite total mass the last field controls the
constant component when one ball contains the support. -/
structure AH123Tests {d : ℕ} (δ : Diff d) (μ : Measure (Point d)) (K : Point d → ℝ)
    (W : ℝ → ℝ) (H : ℝ) : Prop where
  weak : ∀ γ : ℝ, 0 < γ → γ < 1 → WeakBoundedness δ μ K γ (W γ)
  oscillation : MeanOsc δ μ (fun p => ∫ q, K (δ p q) ∂μ) H
  whole : ∀ x ∈ μ.support, ∀ R : ℝ, 0 < R → μ.support ⊆ ball δ x R →
    (∫ p, |∫ q, K (δ p q) ∂μ| ∂μ) ≤ H * μ.real univ

/-- Quantitative sufficiency in Auscher–Hytönen, arXiv:1110.5766v3,
Definition 12.1 and (12.2) on p. 27, Theorem 12.3 and its proof on
pp. 28–29. This specializes the same input as AH123On to antisymmetric
real kernels. The transpose has kernel -K. The two tests have identical
budgets, and the auxiliary L² operator bound P can depend on the kernel. -/
def AH123AntiOn (n : ℕ) (S : Set (Measure (Point (n+n)))) : Prop :=
  let δ := groupDiff n
  ∀ (N : ℕ) (_metric : MetricData δ N) (s A D B H : ℝ)
    (_hs : 0 < s) (_hA : 0 < A) (_hD : 0 < D) (_hB : 0 < B) (_hH : 0 < H)
    (W : ℝ → ℝ) (_hW : ∀ γ, 0 < γ → γ < 1 → 0 < W γ),
    ∃ M : ℝ, 0 < M ∧ ∀ (μ : Measure (Point (n+n))) (_hmem : μ ∈ S) (_hreg : μ.Regular)
      (_growth : ∀ p r, 0 < r → μ (ball δ p r) ≤ ENNReal.ofReal (A * r ^ s))
      (_doubling : ∀ p ∈ μ.support, ∀ r : ℝ, 0 < r → μ (ball δ p (2*r)) ≤
        ENNReal.ofReal D * μ (ball δ p r))
      (K : Point (n+n) → ℝ) (_cont : Continuous K) (_compact : HasCompactSupport K)
      (_vanish : ∀ᶠ z in 𝓝 0, K z = 0)
      (_anti : ∀ x y, K (δ x y) = -K (δ y x))
      (_standard : StandardKernel δ s B K)
      (_aux : ∃ P : ℝ, 0 < P ∧ OpBound δ μ K P)
      (_direct : AH123Tests δ μ K W H) (_transpose : AH123Tests δ μ (-K) W H),
      OpBound δ μ K M

/-- The fixed-measure version of the antisymmetric input. -/
def AH123Anti (n : ℕ) : Prop := ∀ μ, AH123AntiOn n {μ}
end Inputs

/-- Cao, Proposition 1.2, (S) ⇒ (R), with the uniform bound from §4
restricted to the specified class of measures. -/
def Inputs.CaoForwardOn (n k : ℕ) (S : Set (Measure (Point (n+n)))) : Prop :=
  let s := (k : ℝ) + 2
  ∀ C M : ℝ, 0 < C → 0 < M → 0 < n → k < n+n →
    ∃ P : ℝ, 0 < P ∧ ∀ μ ∈ S, ADR (groupDiff n) s C μ →
      Square (groupDiff n) μ s k M → Annular (groupDiff n) μ (horizontal s) P
end Parabolic
open Filter
open scoped Topology
namespace Parabolic
variable {d k : ℕ}

def affineChart (a : Space d) (L : Space k →ₗᵢ[ℝ] Space d) (z : Point k) : Point d :=
  (a + L z.1, z.2)

def verticalVolume (a : Space d) (L : Space k →ₗᵢ[ℝ] Space d) : Measure (Point d) :=
  ((volume : Measure (Space k)).prod volume).map (affineChart a L)
namespace Odd
variable {d k : ℕ}

/-- The beta infimum is attained by this parametrization at the stated radius. -/
def Minimizes (δ : Diff d) (μ : Measure (Point d)) (s : ℝ) (p : Point d) (r : ℝ)
    (a : Space d) (L : Space k →ₗᵢ[ℝ] Space d) : Prop :=
  betaSq δ μ s k p r = ENNReal.ofReal (r^(-s-2)) *
    ∫⁻ q in ball δ p r, ENNReal.ofReal (spatialDistance a (LinearMap.range L.toLinearMap) q ^ 2) ∂μ

/-- For regular measures and positive radii one plane controls both quadratic distance and test discrepancy. -/
def Fits (δ : Diff d) (μ : Measure (Point d)) (s : ℝ) (p : Point d) (r H B e : ℝ)
    (a : Space d) (L : Space k →ₗᵢ[ℝ] Space d) (c : ℝ) : Prop :=
  0 ≤ c ∧ c ≤ B ∧
  (∫⁻ q in ball δ p (H*r), ENNReal.ofReal (spatialDistance a (LinearMap.range L.toLinearMap) q ^ 2) ∂μ)
    ≤ ENNReal.ofReal (r^(s+2) * e^2) ∧
  ∀ f : Point d → ℝ, Continuous f → tsupport f ⊆ ball δ p (H*r) →
    ∀ M : ℝ, 0 ≤ M → (∀ x y, |f x - f y| ≤ M * gauge (δ x y)) →
    |(∫ q, f q ∂μ) - c * ∫ q, f q ∂verticalVolume a L| ≤ r^(s+1) * e * M
end Odd

/-- Cao (4.3) and (4.4), including the beta-minimizing property and the
upper density bound in Section 4.2. Use an aperture at least 400 and
retain scales whose tenfold enlarged aperture fits below the diameter.
The constants in both inequalities are absorbed into the error. -/
def Inputs.CaoBestOn (n k : ℕ) (S : Set (Measure (Point (n+n)))) : Prop :=
  let δ := groupDiff n
  let s := (k:ℝ)+2
  0 < n → k < n+n → ∀ C M : ℝ, 0 < C → 0 < M →
    ∃ L A : ℝ, 400 ≤ L ∧ 1 ≤ A ∧ ∀ μ ∈ S, ADR δ s C μ →
      Square δ μ s k M → ∃ e : ℤ → Point (n+n) → ℝ,
      (∀ i, Below δ μ (10 * L * dyadicRadius i) →
        ∀ x ∈ μ.support, 0 ≤ e i x ∧
          ∀ (a : Space (n+n)) (P : Space k →ₗᵢ[ℝ] Space (n+n)),
            Odd.Minimizes δ μ s x (L * dyadicRadius i) a P →
            ∃ c : ℝ, Odd.Fits δ μ s x (dyadicRadius i) 200 A (e i x) a P c) ∧
      ∀ p ∈ μ.support, ∀ R : ℝ, 0 < R → Below δ μ (R/2) →
        ∀ I : Finset ℤ, (∀ i ∈ I, dyadicRadius i ≤ R ∧ Below δ μ (10*L * dyadicRadius i)) →
        (∑ i ∈ I, ∫⁻ x in ball δ p (3*R), ENNReal.ofReal ((e i x)^2) ∂μ) ≤
          ENNReal.ofReal (A * R^s)
end Parabolic
namespace Parabolic
namespace Inputs

/-- Quantitative use of Hytönen–Liu–Yang–Yang Corollary 1.1(i).
The only conclusion used is the norm inequality for p=2, with fixed
metric, growth, standard kernel and operator bounds. -/
def HLYYUniform (d : ℕ) : Prop :=
  let δ := (par : Diff d)
  ∀ N : ℕ, MetricData δ N → ∀ s A B M : ℝ, 0 < s → 0 < A → 0 < B → 0 < M →
    ∃ L : ℝ, 0 < L ∧ ∀ μ : Measure (Point d), μ.Regular → (∀ p, μ {p} = 0) →
      (∀ p r, 0 < r → μ (ball δ p r) ≤ ENNReal.ofReal (A * r ^ s)) →
      ∀ K : Point d → ℝ, StandardKernel δ s B K →
      ∀ T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, ‖T‖ ≤ M → Associated δ μ K T →
        ∀ f : Point d → ℝ, MemLp f 2 μ →
          (∀ a : ℝ, 0 < a → Converges δ μ K f (Ioi a)) →
          AEStronglyMeasurable (maximal δ μ K f) μ →
          eLpNorm (maximal δ μ K f) 2 μ ≤ ENNReal.ofReal L * eLpNorm f 2 μ

/-- The two-sided metric testing estimate from the proof of
Auscher–Hytönen Theorem 12.3 on the support, for the parabolic metric. -/
def AHPar (d : ℕ) : Prop :=
  let δ := (par : Diff d)
  ∀ (N : ℕ) (_metric : MetricData δ N) (s A D B H : ℝ)
    (_hs : 0 < s) (_hA : 0 < A) (_hD : 0 < D) (_hB : 0 < B) (_hH : 0 < H)
    (W : ℝ → ℝ) (_hW : ∀ γ, 0 < γ → γ < 1 → 0 < W γ),
    ∃ M : ℝ, 0 < M ∧ ∀ (μ : Measure (Point d)) (_hreg : μ.Regular)
      (_growth : ∀ p r, 0 < r → μ (ball δ p r) ≤ ENNReal.ofReal (A * r ^ s))
      (_doubling : ∀ p ∈ μ.support, ∀ r : ℝ, 0 < r → μ (ball δ p (2*r)) ≤
        ENNReal.ofReal D * μ (ball δ p r))
      (K : Point d → ℝ) (_cont : Continuous K) (_compact : HasCompactSupport K)
      (_vanish : ∀ᶠ z in 𝓝 0, K z = 0)
      (_standard : StandardKernel δ s B K)
      (_aux : ∃ P : ℝ, 0 < P ∧ OpBound δ μ K P)
      (_direct : AH123Tests δ μ K W H) (_transpose : AH123Tests δ μ (fun z => K (-z)) W H),
      OpBound δ μ K M
end Inputs
end Parabolic
namespace Parabolic

/-- Cao (4.3) and (4.4). For each support center and retained dyadic radius r with
10Lr below the diameter, one plane controls quadratic distance and test discrepancy. -/
def Inputs.CaoFits (n k : ℕ) : Prop :=
  let δ := groupDiff n
  let s := (k : ℝ) + 2
  0 < n → k < n+n → ∀ C M : ℝ, 0 < C → 0 < M →
    ∃ L A : ℝ, 400 ≤ L ∧ 1 ≤ A ∧ ∀ μ : Measure (Point (n+n)), ADR δ s C μ →
      Square δ μ s k M → ∃ e : ℤ → Point (n+n) → ℝ,
      (∀ i, Below δ μ (10 * L * dyadicRadius i) →
        ∀ x ∈ μ.support, 0 ≤ e i x ∧
          ∃ (a : Space (n+n)) (P : Space k →ₗᵢ[ℝ] Space (n+n)) (c : ℝ),
            Odd.Fits δ μ s x (dyadicRadius i) 200 A (e i x) a P c) ∧
      ∀ p ∈ μ.support, ∀ R : ℝ, 0 < R → Below δ μ (R / 2) →
        ∀ I : Finset ℤ, (∀ i ∈ I, dyadicRadius i ≤ R ∧ Below δ μ (10 * L * dyadicRadius i)) →
        (∑ i ∈ I, ∫⁻ x in ball δ p (3 * R), ENNReal.ofReal ((e i x) ^ 2) ∂μ) ≤
          ENNReal.ofReal (A * R ^ s)
namespace Inputs

/-- Quantitative use of Hytönen–Liu–Yang–Yang Corollary 1.1(i).
The only conclusion used is the norm inequality for p=2, with fixed
metric, growth, standard kernel and operator bounds. -/
def HLYYGroup (n : ℕ) : Prop :=
  let δ := groupDiff n
  ∀ N : ℕ, MetricData δ N → ∀ s A B M : ℝ, 0 < s → 0 < A → 0 < B → 0 < M →
    ∃ L : ℝ, 0 < L ∧ ∀ μ : Measure (Point (n+n)), μ.Regular → (∀ p, μ {p} = 0) →
      (∀ p r, 0 < r → μ (ball δ p r) ≤ ENNReal.ofReal (A * r ^ s)) →
      ∀ K : Point (n+n) → ℝ, StandardKernel δ s B K →
      ∀ T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, ‖T‖ ≤ M → Associated δ μ K T →
        ∀ f : Point (n+n) → ℝ, MemLp f 2 μ →
          (∀ a : ℝ, 0 < a → Converges δ μ K f (Ioi a)) →
          AEStronglyMeasurable (maximal δ μ K f) μ →
          eLpNorm (maximal δ μ K f) 2 μ ≤ ENNReal.ofReal L * eLpNorm f 2 μ
end Inputs
end Parabolic

/- Maximal lower truncations retain only distances strictly greater than each positive cutoff.
For OddClass at exponent s, the real kernel is smooth away from zero and odd in the spatial variable there. On the closed gauge annulus from one half to two, every positive rescaling by r with amplitude r^s has its jth derivative bounded in operator norm by B j, for each natural j including zero.
At support centers with 0 < r < D, ADR bounds open-ball mass between r^s/C and C r^s.
Square packs squared beta numbers for affine spatial planes of dimension exactly k.
HSDC packs points and scales where either normalized product error is strictly below ε.
Product discrepancy tests real 1-Lipschitz functions with closed support contained in the triple ball.
The relative radius factor f(ε) is positive at every positive tolerance. The support points
in the subball lie within one common distance e < εr of a single affine spatial k-plane.
ADR requires a regular measure, positive support diameter D and a positive regularity constant C. Annular bounds require almost-everywhere absolute convergence for each real L² input and a uniform L² output bound on every open annulus with 0 < a < b. Square and HSDC test every support center and every positive outer radius. Projection with b > 0 requires the support in every closed support-centered ball of radius 0 < r < D to project to a time set of length at least b r². In HSDC the comparison measures have the same regularity constant C and agree on the triple ball with a translated product of isotropic plane volume of dimension k+1 or k+2 and a regular nonzero time measure. Threshold and packing bound are positive. For each support-centered open ball of radius 0 < R < D, spread with b > 0 gives two support points in the ball separated in time by at least b R². Flatness gives, for each ε > 0, a support-centered subball of radius r ≥ f(ε)R with its double in the original ball and spatial error strictly below εr. -/
namespace Parabolic
variable {n k : ℕ} {s C : ℝ}
/-- On the Heisenberg group with integers n > 0 and 0 ≤ k < 2n, s = k + 2 and fixed C,M > 0, assume the plane and testing estimates uniformly on S. The scalar annular bound is uniform on the s-ADR members of S with regularity constant C and square bound M. -/
theorem uniform_group_scalar {S : Set (Measure (Point (n+n)))} {M : ℝ}
    (hc : Inputs.Cao43_44On n k S) (ha : Inputs.AH123On n S)
    (hn : 0 < n) (hk : k < n+n) (hs : s = (k:ℝ)+2) (hC : 0 < C) (hM : 0 < M) :
    ∃ P : ℝ, 0 < P ∧ ∀ μ ∈ S, ADR (groupDiff n) s C μ →
      Square (groupDiff n) μ s k M → Annular (groupDiff n) μ (scalar s) P := by
  sorry

/-- Corollary 7.1 for integers n > 0 and 0 ≤ k < 2n and (k + 2)-ADR measures on the Heisenberg group. Assume both Cao implications, plane estimates for all natural n,k and the testing, group product-limit and maximal estimates for every positive integer n. When the square estimate holds, the maximal bounds retain distances strictly greater than each positive lower cutoff. -/
theorem group_corollary (hf : Inputs.CaoForward) (hc : Inputs.CaoReverse)
    (hfit : ∀ n k, Inputs.Cao43_44 n k) (ha : ∀ n, 0 < n → Inputs.AH123 n)
    (hj : ∀ n, 0 < n → Inputs.ProductLimit (groupDiff n))
    (hl : ∀ n, 0 < n → Inputs.HLYY11i (groupDiff n)) : GroupTarget := by
  sorry
end Parabolic
namespace Parabolic
variable {d k : ℕ} {s C M b ε : ℝ} {μ : Measure (Point d)}

theorem high_codimension : HighCodimTarget := by
  sorry

/-- For integer d > 0, 0 < s < d + 2 and s-ADR, assume a time-even heat L² annular bound M > 0, projection bound b > 0 and the maximal estimate on the Heisenberg group of parameter d. -/
theorem projection_dimension (hh : Inputs.HLYY11i (groupDiff d)) (hd : 0 < d)
    (hs : 0 < s) (hs' : s < (d:ℝ)+2) (hM : 0 < M)
    (hμ : ADR par s C μ) (h : Annular par μ (evenHeat s) M)
    (hb : 0 < b) (hproj : Projection μ b) :
    ∃ k : ℕ, k < d ∧ s = (k:ℝ)+2 := by
  sorry

/-- For integers 0 ≤ k < d and s = k + 2, fix positive bounds M,b. Assume the group maximal estimate at parameter d. Require s-ADR with C, the time-even heat L² annular bound M and the projection bound b. -/
theorem projection_flat (hh : Inputs.HLYY11i (groupDiff d)) (hk : k < d)
    (he : s = (k:ℝ)+2) (hM : 0 < M) (hb : 0 < b) (C : ℝ) (_hC : 0 < C) :
    ∃ c : ℝ → ℝ, (∀ ε : ℝ, 0 < ε → 0 < c ε) ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      Annular par μ (evenHeat s) M → Projection μ b → Spread μ (b/16) ∧ Flat μ k c := by
  sorry

/-- For integer d > 0 and 0 < s < d + 2, assume s-ADR and a common positive L² annular bound for time-even heat and scalar kernels, given the group maximal input at parameter d and parabolic product limit. -/
theorem scalar_dimension (hh : Inputs.HLYY11i (groupDiff d))
    (hj : Inputs.ProductLimit (par : Diff d)) (hd : 0 < d)
    (hs : 0 < s) (hs' : s < (d:ℝ)+2) (hM : 0 < M)
    (hμ : ADR par s C μ) (h : Annular par μ (evenHeat s) M)
    (hq : Annular par μ (scalar s) M) : ∃ k : ℕ, k < d ∧ s = (k:ℝ)+2 := by
  sorry

/-- For integers 0 ≤ k < d and s = k + 2, fix C,M positive. Assume the group maximal input at parameter d and parabolic product limit. Require s-ADR with C and both time-even heat and scalar L² annular bounds with M. -/
theorem scalar_flat (hh : Inputs.HLYY11i (groupDiff d)) (hj : Inputs.ProductLimit (par : Diff d))
    (hk : k < d) (he : s = (k:ℝ)+2) (hM : 0 < M) (hC : 0 < C) :
    ∃ (b : ℝ) (c : ℝ → ℝ), 0 < b ∧ (∀ ε : ℝ, 0 < ε → 0 < c ε) ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      Annular par μ (evenHeat s) M → Annular par μ (scalar s) M → Spread μ b ∧ Flat μ k c := by
  sorry

/-- For integers 0 ≤ k < d ≤ s = k + 2, assume the group maximal input at parameter d and the parabolic product limit. Fix positive C,M,ε,P. Require s-ADR with C, the time-even heat L² annular bound M and HSDC with the same C, positive threshold ε and packing bound P. -/
theorem hsdc_flat (hh : Inputs.HLYY11i (groupDiff d)) (hj : Inputs.ProductLimit (par : Diff d))
    (hk : k < d) (he : s = (k:ℝ)+2) (hsd : (d:ℝ) ≤ s)
    (hM : 0 < M) (hC : 0 < C) (hε : 0 < ε) (P : ℝ) (_hP : 0 < P) :
    ∃ (b : ℝ) (c : ℝ → ℝ), 0 < b ∧ (∀ ε : ℝ, 0 < ε → 0 < c ε) ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      Annular par μ (evenHeat s) M → HSDC par μ s C k ε P → Spread μ b ∧ Flat μ k c := by
  sorry
end Parabolic
namespace Parabolic
variable {d k : ℕ} {s M C b N ε : ℝ} {f : ℝ → ℝ}

theorem propagation (hCao : Inputs.Cao31 d k) (hkd : k < d) (hC : 0 < C)
    (hb : 0 < b) (hN : 0 < N) (hf : ∀ ε : ℝ, 0 < ε → 0 < f ε) :
    let s := (k:ℝ)+2
    ∃ K : ℝ, 0 < K ∧ ∀ μ : Measure (Point d), ADR par s C μ → Spread μ b →
      Flat μ k f → Annular par μ (evenHeat s) N → Square par μ s k K  := by
  sorry

theorem projection_square (hh : Inputs.HLYY11i (groupDiff d))
    (hCao : Inputs.Cao31 d k) (hk : k < d) (he : s = (k:ℝ)+2)
    (hC : 0 < C) (hM : 0 < M) (hε : 0 < ε) :
    ∃ K : ℝ, 0 < K ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      (Annular par μ (forwardHeat s) M ∨ Annular par μ (evenHeat s) M) →
      Projection μ ε → Square par μ s k K  := by
  sorry

theorem scalar_square (hh : Inputs.HLYY11i (groupDiff d))
    (hj : Inputs.ProductLimit (par : Diff d)) (hCao : Inputs.Cao31 d k)
    (hk : k < d) (he : s = (k:ℝ)+2) (hC : 0 < C) (hM : 0 < M) :
    ∃ K : ℝ, 0 < K ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      (Annular par μ (forwardHeat s) M ∨ Annular par μ (evenHeat s) M) →
      Annular par μ (scalar s) M → Square par μ s k K  := by
  sorry

theorem low_codimension_square (hh : Inputs.HLYY11i (groupDiff d))
    (hj : Inputs.ProductLimit (par : Diff d)) (hCao : Inputs.Cao31 d k)
    (hk : k < d) (hd : d ≤ k+2) (hC : 0 < C) (hM : 0 < M) (hε : 0 < ε) :
    let s := (k:ℝ)+2
    ∃ N : ℝ, 0 < N ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      HSDC par μ s C k ε M →
      (Annular par μ (forwardHeat s) M ∨ Annular par μ (evenHeat s) M) →
      Square par μ s k N  := by
  sorry

theorem criterion_geometric (hh : Inputs.HLYY11i (groupDiff d))
    (hj : Inputs.ProductLimit (par : Diff d)) (hCao : ∀ k < d, Inputs.Cao31 d k)
    (hd : 0 < d) (hs : 0 < s) (hs' : s < (d:ℝ)+2) (hC : 0 < C) (hM : 0 < M) :
    ∃ N : ℝ, 0 < N ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      Criterion μ s M → Geometric μ s N  := by
  sorry
end Parabolic
namespace Parabolic
variable {d k : ℕ} {s C M : ℝ}

theorem uniform_group_scalar_max {n k : ℕ} {s C M : ℝ} {S : Set (Measure (Point (n+n)))}
    (hc : Inputs.Cao43_44On n k S) (ha : Inputs.AH123On n S)
    (hl : Inputs.HLYY11i (groupDiff n)) (hn : 0 < n) (hk : k < n+n)
    (hs : s = (k:ℝ)+2) (hC : 0 < C) (hM : 0 < M) :
    ∃ P : ℝ, 0 < P ∧ ∀ μ ∈ S, ADR (groupDiff n) s C μ →
      Square (groupDiff n) μ s k M → MaxBound (groupDiff n) μ (scalar s) P := by
  sorry

theorem square_to_heat (hr : Inputs.CaoForwardOn d k (range (lifted (d := d))))
    (hc : Inputs.Cao43_44On d k (range (lifted (d := d))))
    (ha : Inputs.AH123On d (range (lifted (d := d))))
    (hb : Inputs.AH123AntiOn d (range (lifted (d := d))))
    (hk : k < d) (hC : 0 < C) (hM : 0 < M) :
    let s := (k:ℝ)+2
    ∃ N : ℝ, 0 < N ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      Square par μ s k M → Annular par μ (forwardHeat s) N ∧ Annular par μ (evenHeat s) N := by
  sorry

theorem low_codimension (hh : ∀ d, 0 < d → Inputs.HLYY11i (groupDiff d))
    (hj : ∀ d, 0 < d → Inputs.ProductLimit (par : Diff d))
    (hg : ∀ d k, k < d → d ≤ k + 2 → Inputs.Cao31 d k)
    (hr : ∀ d k, k < d → d ≤ k + 2 → Inputs.CaoForwardOn d k (range (lifted (d := d))))
    (hc : ∀ d k, k < d → d ≤ k + 2 → Inputs.Cao43_44On d k (range (lifted (d := d))))
    (ha : ∀ d, 0 < d → Inputs.AH123On d (range (lifted (d := d))))
    (hb : ∀ d, 0 < d → Inputs.AH123AntiOn d (range (lifted (d := d)))) :
    LowCodimTarget := by
  sorry

theorem criterion_operators (hh : Inputs.HLYY11i (groupDiff d))
    (hj : Inputs.ProductLimit (par : Diff d)) (hg : ∀ k < d, Inputs.Cao31 d k)
    (hr : ∀ k < d, Inputs.CaoForwardOn d k (range (lifted (d := d))))
    (hc : ∀ k < d, Inputs.Cao43_44On d k (range (lifted (d := d))))
    (ha : Inputs.AH123On d (range (lifted (d := d))))
    (hb : Inputs.AH123AntiOn d (range (lifted (d := d))))
    (hd : 0 < d) (hs : 0 < s) (hs' : s < (d:ℝ)+2) (hC : 0 < C) (hM : 0 < M) :
    ∃ N : ℝ, 0 < N ∧ ∀ μ : Measure (Point d), ADR par s C μ → Criterion μ s M →
      Geometric μ s N ∧ Annular par μ (forwardHeat s) N ∧ Annular par μ (evenHeat s) N ∧
      Annular par μ (scalar s) N ∧ MaxBound par μ (scalar s) N ∧
      MaxBound par μ (forwardHeat s) N ∧ MaxBound par μ (evenHeat s) N := by
  sorry
end Parabolic
namespace Parabolic
variable {d : ℕ} {s C M : ℝ}

theorem square_to_power {d k : ℕ} {C M : ℝ}
    (hc : Inputs.Cao43_44On d k (range (lifted (d := d))))
    (hk : k < d) (hC : 0 < C) (hM : 0 < M) :
    let s := (k:ℝ)+2
    ∃ W θ : ℝ, 0 < W ∧ 0 < θ ∧ ∀ μ : Measure (Point d),
      ADR par s C μ → Square par μ s k M → Power μ s W θ := by
  sorry

theorem characterization (hh : Inputs.HLYY11i (groupDiff d))
    (hj : Inputs.ProductLimit (par : Diff d)) (hg : ∀ k < d, Inputs.Cao31 d k)
    (hr : ∀ k < d, Inputs.CaoForwardOn d k (range (lifted (d := d))))
    (hc : ∀ k < d, Inputs.Cao43_44On d k (range (lifted (d := d))))
    (ha : Inputs.AH123On d (range (lifted (d := d))))
    (hb : Inputs.AH123AntiOn d (range (lifted (d := d))))
    (hd : 0 < d) (hs : 0 < s) (hs' : s < (d:ℝ)+2) (hC : 0 < C) (hM : 0 < M) :
    ∃ N c θ : ℝ, 0 < N ∧ 0 < c ∧ 0 < θ ∧
      ∀ μ : Measure (Point d), ADR par s C μ → Criterion μ s M →
        Geometric μ s N ∧ Annular par μ (forwardHeat s) N ∧ Annular par μ (evenHeat s) N ∧
        Annular par μ (scalar s) N ∧ Projection μ c ∧ MaxBound par μ (scalar s) N ∧
        MaxBound par μ (forwardHeat s) N ∧ MaxBound par μ (evenHeat s) N ∧ Power μ s N θ := by
  sorry
end Parabolic
namespace Parabolic

/-- Parabolic part of Theorem 3.1 for 0 ≤ k < d, s = k+2, with positive regularity and square bounds. Assume the quantitative testing and maximal estimates at d and the minimizing-plane bounds on lifts. One maximal bound works for OddClass kernels with common bounds through order two. Higher derivative bounds may vary. -/
theorem square_to_odd_three {d k : ℕ} {C M : ℝ} (ha : Inputs.AHPar d)
    (hc : Inputs.CaoBestOn d k (range (lifted (d := d)))) (hu : Inputs.HLYYUniform d)
    (hk : k < d) (hC : 0 < C) (hM : 0 < M) (B : ℕ → ℝ) :
    ∃ L : ℝ, 0 < L ∧ ∀ μ : Measure (Point d), ADR par ((k:ℝ)+2) C μ →
      Square par μ ((k:ℝ)+2) k M →
      ∀ P : ℕ → ℝ, (∀ j : ℕ, j ≤ 2 → P j ≤ B j) →
      ∀ K : Point d → ℝ, OddClass ((k:ℝ)+2) P K → MaxBound par μ K L := by
  sorry

/-- Theorem 1.1 for every integer d > 0 and 0 < s < d+2, assuming the listed literature results in every applicable dimension. Given s-ADR and any alternative in Criterion with positive bounds, all alternatives, the time power estimate and the maximal estimates follow uniformly. -/
theorem main_result (hh : ∀ d, 0 < d → Inputs.HLYY11i (groupDiff d))
    (hj : ∀ d, 0 < d → Inputs.ProductLimit (par : Diff d))
    (hg : ∀ d k, k < d → Inputs.Cao31 d k)
    (hr : ∀ d k, k < d → Inputs.CaoForwardOn d k (range (lifted (d := d))))
    (hc : ∀ d k, k < d → Inputs.Cao43_44On d k (range (lifted (d := d))))
    (ha : ∀ d, 0 < d → Inputs.AH123On d (range (lifted (d := d))))
    (hb : ∀ d, 0 < d → Inputs.AH123AntiOn d (range (lifted (d := d))))
    (hf : ∀ d k, k < d → Inputs.CaoBestOn d k (range (lifted (d := d))))
    (ht : ∀ d, 0 < d → Inputs.AHPar d)
    (hu : ∀ d, 0 < d → Inputs.HLYYUniform d) : MainTarget := by
  sorry

/-- Heisenberg part of Theorem 3.1 for 0 ≤ k < 2n, s = k+2. Given both testing estimates on all group measures, the plane bounds and the quantitative maximal estimate, fixed positive regularity and square bounds give a common maximal estimate for OddClass kernels sharing bounds through order two. Higher derivative bounds may vary. -/
theorem uniform_group_odd_three {n k : ℕ} {C M : ℝ}
    (ha : Inputs.AH123On n univ) (hb : Inputs.AH123AntiOn n univ)
    (hc : Inputs.CaoFits n k) (hu : Inputs.HLYYGroup n)
    (hk : k < n+n) (hC : 0 < C) (hM : 0 < M) (B : ℕ → ℝ) :
    let s := (k:ℝ)+2
    ∃ L : ℝ, 0 < L ∧ ∀ μ : Measure (Point (n+n)), ADR (groupDiff n) s C μ →
      Square (groupDiff n) μ s k M →
      ∀ P : ℕ → ℝ, (∀ j : ℕ, j ≤ 2 → P j ≤ B j) →
      ∀ K : Point (n+n) → ℝ, OddClass s P K → MaxBound (groupDiff n) μ K L := by
  sorry

/-- Theorem 1.1 under the seven indicated families of literature estimates. Heat follows directly from the odd class. -/
theorem direct_main (hh : ∀ d, 0 < d → Inputs.HLYY11i (groupDiff d))
    (hj : ∀ d, 0 < d → Inputs.ProductLimit (par : Diff d))
    (hg : ∀ d k, k < d → Inputs.Cao31 d k)
    (ha : ∀ d, 0 < d → Inputs.AH123On d (range (lifted (d := d))))
    (hf : ∀ d k, k < d → Inputs.CaoBestOn d k (range (lifted (d := d))))
    (ht : ∀ d, 0 < d → Inputs.AHPar d)
    (hu : ∀ d, 0 < d → Inputs.HLYYUniform d) : MainTarget := by
  sorry

/-- Theorem 1.2 for integers 0 ≤ k < d ≤ k+2. The minimizing-plane and lattice inputs are restricted to these pairs. -/
theorem direct_low (hh : ∀ d, 0 < d → Inputs.HLYY11i (groupDiff d))
    (hj : ∀ d, 0 < d → Inputs.ProductLimit (par : Diff d))
    (hg : ∀ d k, k < d → d ≤ k+2 → Inputs.Cao31 d k)
    (ha : ∀ d, 0 < d → Inputs.AH123On d (range (lifted (d := d))))
    (hf : ∀ d k, k < d → d ≤ k+2 → Inputs.CaoBestOn d k (range (lifted (d := d))))
    (ht : ∀ d, 0 < d → Inputs.AHPar d)
    (hu : ∀ d, 0 < d → Inputs.HLYYUniform d) : LowCodimTarget := by
  sorry

/-- Corollary 7.1 in all group dimensions n > 0 and 0 ≤ k < 2n. Only the reverse horizontal implication is taken from Cao’s Theorem 1.1. -/
theorem direct_group (hr : Inputs.CaoReverse)
    (ha : ∀ n, 0 < n → Inputs.AH123On n univ)
    (hb : ∀ n, 0 < n → Inputs.AH123AntiOn n univ)
    (hc : ∀ n k, k < n+n → Inputs.CaoFits n k)
    (hu : ∀ n, 0 < n → Inputs.HLYYGroup n)
    (hj : ∀ n, 0 < n → Inputs.ProductLimit (groupDiff n)) : GroupTarget := by
  sorry
end Parabolic

end
