-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Transfer

@[expose] public section
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Parabolic

variable {d D : ℕ}

/-- Every `linearChart L` is a Borel measurable embedding. -/
theorem measurableEmbedding_linearChart (L : Space d →ₗᵢ[ℝ] Space D) :
    MeasurableEmbedding (linearChart L) :=
  (par_linearChart L).embed

/-- Explicit continuous left inverse to `linearChart L`, given on the spatial
factor by the Hilbert-space adjoint of `L` and leaving time unchanged. -/
def linearChartInv (L : Space d →ₗᵢ[ℝ] Space D) (q : Point D) : Point d :=
  (ContinuousLinearMap.adjoint L.toContinuousLinearMap q.1, q.2)

theorem continuous_linearChartInv (L : Space d →ₗᵢ[ℝ] Space D) :
    Continuous (linearChartInv L) :=
  ((ContinuousLinearMap.adjoint L.toContinuousLinearMap).continuous.comp
    continuous_fst).prodMk continuous_snd

theorem measurable_linearChartInv (L : Space d →ₗᵢ[ℝ] Space D) :
    Measurable (linearChartInv L) :=
  (continuous_linearChartInv L).measurable

@[simp]
theorem linearChartInv_linearChart (L : Space d →ₗᵢ[ℝ] Space D) (p : Point d) :
    linearChartInv L (linearChart L p) = p := by
  refine Prod.ext (ext_inner_right ℝ fun y => ?_) rfl
  dsimp only [linearChartInv, linearChart]
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp [L.inner_map_map]

theorem leftInverse_linearChartInv (L : Space d →ₗᵢ[ℝ] Space D) :
    Function.LeftInverse (linearChartInv L) (linearChart L) :=
  linearChartInv_linearChart L

@[simp]
theorem comp_linearChartInv_linearChart {α : Type*} (L : Space d →ₗᵢ[ℝ] Space D)
    (f : Point d → α) :
    (f ∘ linearChartInv L) ∘ linearChart L = f :=
  funext fun p => congrArg f (linearChartInv_linearChart L p)

/-- Pullback of `eLpNorm` from `μ.map (linearChart L)` to `μ`. -/
theorem eLpNorm_map_linearChart {E : Type*} [TopologicalSpace E] [ContinuousENorm E]
    (L : Space d →ₗᵢ[ℝ] Space D) (μ : Measure (Point d)) (g : Point D → E) (u : ℝ≥0∞) :
    eLpNorm g u (μ.map (linearChart L)) = eLpNorm (g ∘ linearChart L) u μ :=
  (measurableEmbedding_linearChart L).eLpNorm_map_measure

/-- Pullback of `MemLp` from `μ.map (linearChart L)` to `μ`. -/
theorem memLp_map_linearChart_iff {E : Type*} [TopologicalSpace E] [ContinuousENorm E]
    (L : Space d →ₗᵢ[ℝ] Space D) (μ : Measure (Point d)) (g : Point D → E) (u : ℝ≥0∞) :
    MemLp g u (μ.map (linearChart L)) ↔ MemLp (g ∘ linearChart L) u μ :=
  (measurableEmbedding_linearChart L).memLp_map_measure_iff

/-- Exact `eLpNorm` preservation for a test function extended along `linearChartInv L`. -/
theorem eLpNorm_comp_linearChartInv {E : Type*} [TopologicalSpace E] [ContinuousENorm E]
    (L : Space d →ₗᵢ[ℝ] Space D) (μ : Measure (Point d)) (f : Point d → E) (u : ℝ≥0∞) :
    eLpNorm (f ∘ linearChartInv L) u (μ.map (linearChart L)) = eLpNorm f u μ := by
  rw [eLpNorm_map_linearChart, comp_linearChartInv_linearChart]

/-- Exact `MemLp` equivalence for a test function extended along `linearChartInv L`. -/
theorem memLp_comp_linearChartInv_iff {E : Type*} [TopologicalSpace E] [ContinuousENorm E]
    (L : Space d →ₗᵢ[ℝ] Space D) (μ : Measure (Point d)) (f : Point d → E) (u : ℝ≥0∞) :
    MemLp (f ∘ linearChartInv L) u (μ.map (linearChart L)) ↔ MemLp f u μ := by
  rw [memLp_map_linearChart_iff, comp_linearChartInv_linearChart]

/-- Gauge preservation along a difference-compatible `linearChart L`. -/
theorem gauge_linearChart {L : Space d →ₗᵢ[ℝ] Space D} {δ : Diff D}
    (hd : ∀ p q, δ (linearChart L p) (linearChart L q) = linearChart L (par p q))
    (p q : Point d) :
    gauge (δ (linearChart L p) (linearChart L q)) = gauge (par p q) :=
  (linearChart_plane hd).distance p q

/-- Exact preimage of any radial section (including open annuli `Ioo a b` and
lower truncations `Ioi a`) under a difference-compatible `linearChart L`. -/
theorem preimage_linearChart_gauge_mem {L : Space d →ₗᵢ[ℝ] Space D} {δ : Diff D}
    (hd : ∀ p q, δ (linearChart L p) (linearChart L q) = linearChart L (par p q))
    (I : Set ℝ) (p : Point d) :
    linearChart L ⁻¹' {q | gauge (δ (linearChart L p) q) ∈ I} =
      {q | gauge (par p q) ∈ I} := by
  ext q
  change gauge (δ (linearChart L p) (linearChart L q)) ∈ I ↔ gauge (par p q) ∈ I
  rw [gauge_linearChart hd]

section Kernel

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pointwise pullback of `IntegrableOn` on any radial section `I` from
`μ.map (linearChart L)` to `μ`. -/
theorem integrableOn_map_linearChart_iff
    {L : Space d →ₗᵢ[ℝ] Space D} {δ : Diff D}
    (hd : ∀ p q, δ (linearChart L p) (linearChart L q) = linearChart L (par p q))
    (μ : Measure (Point d)) (K : Point D → F) (g : Point D → ℝ)
    (I : Set ℝ) (p : Point d) :
    IntegrableOn (fun q => g q • K (δ (linearChart L p) q))
      {q | gauge (δ (linearChart L p) q) ∈ I} (μ.map (linearChart L)) ↔
    IntegrableOn (fun q => (g ∘ linearChart L) q • (K ∘ linearChart L) (par p q))
      {q | gauge (par p q) ∈ I} μ := by
  rw [(measurableEmbedding_linearChart L).integrableOn_map_iff,
    preimage_linearChart_gauge_mem hd]
  have hfun : (fun q => g q • K (δ (linearChart L p) q)) ∘ linearChart L =
      fun q => (g ∘ linearChart L) q • (K ∘ linearChart L) (par p q) := by
    funext q
    simp [Function.comp_apply, hd]
  rw [hfun]

/-- Pullback of `Converges` on any radial section `I` from
`μ.map (linearChart L)` to `μ`. -/
theorem converges_map_linearChart_iff
    {L : Space d →ₗᵢ[ℝ] Space D} {δ : Diff D}
    (hd : ∀ p q, δ (linearChart L p) (linearChart L q) = linearChart L (par p q))
    (μ : Measure (Point d)) (K : Point D → F) (g : Point D → ℝ) (I : Set ℝ) :
    Converges δ (μ.map (linearChart L)) K g I ↔
      Converges par μ (K ∘ linearChart L) (g ∘ linearChart L) I := by
  unfold Converges
  rw [(measurableEmbedding_linearChart L).ae_map_iff]
  exact Filter.eventually_congr
    (Filter.Eventually.of_forall fun p => integrableOn_map_linearChart_iff hd μ K g I p)

/-- Exact pointwise pullback of `integralOn` on any radial section `I` along
`linearChart L`. -/
theorem integralOn_map_linearChart
    {L : Space d →ₗᵢ[ℝ] Space D} {δ : Diff D}
    (hd : ∀ p q, δ (linearChart L p) (linearChart L q) = linearChart L (par p q))
    (μ : Measure (Point d)) (K : Point D → F) (g : Point D → ℝ)
    (I : Set ℝ) (p : Point d) :
    integralOn δ (μ.map (linearChart L)) K g I (linearChart L p) =
      integralOn par μ (K ∘ linearChart L) (g ∘ linearChart L) I p := by
  unfold integralOn
  rw [(measurableEmbedding_linearChart L).setIntegral_map,
    preimage_linearChart_gauge_mem hd]
  congr 1
  funext q
  simp [Function.comp_apply, hd]

theorem integralOn_map_linearChart_comp
    {L : Space d →ₗᵢ[ℝ] Space D} {δ : Diff D}
    (hd : ∀ p q, δ (linearChart L p) (linearChart L q) = linearChart L (par p q))
    (μ : Measure (Point d)) (K : Point D → F) (g : Point D → ℝ) (I : Set ℝ) :
    integralOn δ (μ.map (linearChart L)) K g I ∘ linearChart L =
      integralOn par μ (K ∘ linearChart L) (g ∘ linearChart L) I :=
  funext fun p => integralOn_map_linearChart hd μ K g I p

/-- Exact pointwise pullback of the lower-truncation supremum `maximal` along
`linearChart L`. -/
theorem maximal_map_linearChart
    {L : Space d →ₗᵢ[ℝ] Space D} {δ : Diff D}
    (hd : ∀ p q, δ (linearChart L p) (linearChart L q) = linearChart L (par p q))
    (μ : Measure (Point d)) (K : Point D → F) (g : Point D → ℝ) (p : Point d) :
    maximal δ (μ.map (linearChart L)) K g (linearChart L p) =
      maximal par μ (K ∘ linearChart L) (g ∘ linearChart L) p := by
  unfold maximal
  simp_rw [integralOn_map_linearChart hd μ K g _ p]

theorem maximal_map_linearChart_comp
    {L : Space d →ₗᵢ[ℝ] Space D} {δ : Diff D}
    (hd : ∀ p q, δ (linearChart L p) (linearChart L q) = linearChart L (par p q))
    (μ : Measure (Point d)) (K : Point D → F) (g : Point D → ℝ) :
    maximal δ (μ.map (linearChart L)) K g ∘ linearChart L =
      maximal par μ (K ∘ linearChart L) (g ∘ linearChart L) :=
  funext fun p => maximal_map_linearChart hd μ K g p

/-- Pointwise `IntegrableOn` pullback for a source test function `f` lifted via
`linearChartInv L`. -/
theorem integrableOn_comp_linearChartInv_iff
    {L : Space d →ₗᵢ[ℝ] Space D} {δ : Diff D}
    (hd : ∀ p q, δ (linearChart L p) (linearChart L q) = linearChart L (par p q))
    (μ : Measure (Point d)) (K : Point D → F) (f : Point d → ℝ)
    (I : Set ℝ) (p : Point d) :
    IntegrableOn (fun q => (f ∘ linearChartInv L) q • K (δ (linearChart L p) q))
      {q | gauge (δ (linearChart L p) q) ∈ I} (μ.map (linearChart L)) ↔
    IntegrableOn (fun q => f q • (K ∘ linearChart L) (par p q))
      {q | gauge (par p q) ∈ I} μ := by
  simpa only [comp_linearChartInv_linearChart] using
    integrableOn_map_linearChart_iff hd μ K (f ∘ linearChartInv L) I p

/-- `Converges` pullback for a source test function `f` lifted via `linearChartInv L`. -/
theorem converges_comp_linearChartInv_iff
    {L : Space d →ₗᵢ[ℝ] Space D} {δ : Diff D}
    (hd : ∀ p q, δ (linearChart L p) (linearChart L q) = linearChart L (par p q))
    (μ : Measure (Point d)) (K : Point D → F) (f : Point d → ℝ) (I : Set ℝ) :
    Converges δ (μ.map (linearChart L)) K (f ∘ linearChartInv L) I ↔
      Converges par μ (K ∘ linearChart L) f I := by
  simpa only [comp_linearChartInv_linearChart] using
    converges_map_linearChart_iff hd μ K (f ∘ linearChartInv L) I

/-- Exact `integralOn` pullback for a source test function `f` lifted via
`linearChartInv L`. -/
theorem integralOn_comp_linearChartInv
    {L : Space d →ₗᵢ[ℝ] Space D} {δ : Diff D}
    (hd : ∀ p q, δ (linearChart L p) (linearChart L q) = linearChart L (par p q))
    (μ : Measure (Point d)) (K : Point D → F) (f : Point d → ℝ)
    (I : Set ℝ) (p : Point d) :
    integralOn δ (μ.map (linearChart L)) K (f ∘ linearChartInv L) I (linearChart L p) =
      integralOn par μ (K ∘ linearChart L) f I p := by
  simpa only [comp_linearChartInv_linearChart] using
    integralOn_map_linearChart hd μ K (f ∘ linearChartInv L) I p

/-- Exact `maximal` pullback for a source test function `f` lifted via
`linearChartInv L`. -/
theorem maximal_comp_linearChartInv
    {L : Space d →ₗᵢ[ℝ] Space D} {δ : Diff D}
    (hd : ∀ p q, δ (linearChart L p) (linearChart L q) = linearChart L (par p q))
    (μ : Measure (Point d)) (K : Point D → F) (f : Point d → ℝ) (p : Point d) :
    maximal δ (μ.map (linearChart L)) K (f ∘ linearChartInv L) (linearChart L p) =
      maximal par μ (K ∘ linearChart L) f p := by
  simpa only [comp_linearChartInv_linearChart] using
    maximal_map_linearChart hd μ K (f ∘ linearChartInv L) p

/-- An annular `L²` bound for `K` on `μ.map (linearChart L)` pulls back with the
same constant to `K ∘ linearChart L` on `(par, μ)`. -/
theorem Annular.of_map_linearChart
    {L : Space d →ₗᵢ[ℝ] Space D} {δ : Diff D} {μ : Measure (Point d)}
    {K : Point D → F} {M : ℝ}
    (h : Annular δ (μ.map (linearChart L)) K M)
    (hd : ∀ p q, δ (linearChart L p) (linearChart L q) = linearChart L (par p q)) :
    Annular par μ (K ∘ linearChart L) M := by
  intro a b ha hab f hf
  let g : Point D → ℝ := f ∘ linearChartInv L
  have hg : MemLp g 2 (μ.map (linearChart L)) :=
    (memLp_comp_linearChartInv_iff L μ f 2).mpr hf
  obtain ⟨hconv, hmem, hbound⟩ := h a b ha hab g hg
  have hint_eq : integralOn δ (μ.map (linearChart L)) K g (Ioo a b) ∘ linearChart L =
      integralOn par μ (K ∘ linearChart L) f (Ioo a b) := by
    simpa only [g, comp_linearChartInv_linearChart] using
      integralOn_map_linearChart_comp hd μ K g (Ioo a b)
  refine ⟨?_, ?_, ?_⟩
  · exact (converges_comp_linearChartInv_iff hd μ K f (Ioo a b)).mp hconv
  · rw [← hint_eq, ← memLp_map_linearChart_iff]
    exact hmem
  · rw [← hint_eq, ← eLpNorm_map_linearChart, ← eLpNorm_comp_linearChartInv L μ f 2]
    exact hbound

/-- Pushforward direction of `Annular` along a difference-compatible `linearChart L`. -/
theorem Annular.map_linearChart
    {L : Space d →ₗᵢ[ℝ] Space D} {δ : Diff D} {μ : Measure (Point d)}
    {K : Point D → F} {M : ℝ}
    (h : Annular par μ (K ∘ linearChart L) M)
    (hd : ∀ p q, δ (linearChart L p) (linearChart L q) = linearChart L (par p q)) :
    Annular δ (μ.map (linearChart L)) K M := by
  intro a b ha hab g hg
  have hg' : MemLp (g ∘ linearChart L) 2 μ :=
    (memLp_map_linearChart_iff L μ g 2).mp hg
  obtain ⟨hconv, hmem, hbound⟩ := h a b ha hab (g ∘ linearChart L) hg'
  have hint_eq := integralOn_map_linearChart_comp hd μ K g (Ioo a b)
  refine ⟨(converges_map_linearChart_iff hd μ K g (Ioo a b)).mpr hconv, ?_, ?_⟩
  · rw [memLp_map_linearChart_iff, hint_eq]
    exact hmem
  · rw [eLpNorm_map_linearChart, hint_eq, eLpNorm_map_linearChart]
    exact hbound

/-- Equivalence of annular `L²` bounds between `(δ, μ.map (linearChart L), K)`
and `(par, μ, K ∘ linearChart L)`. -/
theorem annular_map_linearChart_iff
    {L : Space d →ₗᵢ[ℝ] Space D} {δ : Diff D} {μ : Measure (Point d)}
    {K : Point D → F} {M : ℝ}
    (hd : ∀ p q, δ (linearChart L p) (linearChart L q) = linearChart L (par p q)) :
    Annular δ (μ.map (linearChart L)) K M ↔ Annular par μ (K ∘ linearChart L) M :=
  ⟨fun h => h.of_map_linearChart hd, fun h => h.map_linearChart hd⟩

theorem annular_of_map_linearChart
    {L : Space d →ₗᵢ[ℝ] Space D} {δ : Diff D} {μ : Measure (Point d)}
    {K : Point D → F} {M : ℝ}
    (hd : ∀ p q, δ (linearChart L p) (linearChart L q) = linearChart L (par p q))
    (h : Annular δ (μ.map (linearChart L)) K M) :
    Annular par μ (K ∘ linearChart L) M :=
  h.of_map_linearChart hd

/-- A maximal lower-truncation `L²` bound for `K` on `μ.map (linearChart L)`
pulls back with the same constant to `K ∘ linearChart L` on `(par, μ)`. -/
theorem MaxBound.of_map_linearChart
    {L : Space d →ₗᵢ[ℝ] Space D} {δ : Diff D} {μ : Measure (Point d)}
    {K : Point D → F} {M : ℝ}
    (h : MaxBound δ (μ.map (linearChart L)) K M)
    (hd : ∀ p q, δ (linearChart L p) (linearChart L q) = linearChart L (par p q)) :
    MaxBound par μ (K ∘ linearChart L) M := by
  intro f hf
  let g : Point D → ℝ := f ∘ linearChartInv L
  have hg : MemLp g 2 (μ.map (linearChart L)) :=
    (memLp_comp_linearChartInv_iff L μ f 2).mpr hf
  obtain ⟨hconv, hmem, hbound⟩ := h g hg
  have hmax_eq : maximal δ (μ.map (linearChart L)) K g ∘ linearChart L =
      maximal par μ (K ∘ linearChart L) f := by
    simpa only [g, comp_linearChartInv_linearChart] using
      maximal_map_linearChart_comp hd μ K g
  refine ⟨fun a ha => ?_, ?_, ?_⟩
  · exact (converges_comp_linearChartInv_iff hd μ K f (Ioi a)).mp (hconv a ha)
  · rw [← hmax_eq, ← memLp_map_linearChart_iff]
    exact hmem
  · rw [← hmax_eq, ← eLpNorm_map_linearChart, ← eLpNorm_comp_linearChartInv L μ f 2]
    exact hbound

/-- Pushforward direction of `MaxBound` along a difference-compatible `linearChart L`. -/
theorem MaxBound.map_linearChart
    {L : Space d →ₗᵢ[ℝ] Space D} {δ : Diff D} {μ : Measure (Point d)}
    {K : Point D → F} {M : ℝ}
    (h : MaxBound par μ (K ∘ linearChart L) M)
    (hd : ∀ p q, δ (linearChart L p) (linearChart L q) = linearChart L (par p q)) :
    MaxBound δ (μ.map (linearChart L)) K M := by
  intro g hg
  have hg' : MemLp (g ∘ linearChart L) 2 μ :=
    (memLp_map_linearChart_iff L μ g 2).mp hg
  obtain ⟨hconv, hmem, hbound⟩ := h (g ∘ linearChart L) hg'
  have hmax_eq := maximal_map_linearChart_comp hd μ K g
  refine ⟨fun a ha => (converges_map_linearChart_iff hd μ K g (Ioi a)).mpr (hconv a ha), ?_, ?_⟩
  · rw [memLp_map_linearChart_iff, hmax_eq]
    exact hmem
  · rw [eLpNorm_map_linearChart, hmax_eq, eLpNorm_map_linearChart]
    exact hbound

/-- Equivalence of maximal lower-truncation `L²` bounds between
`(δ, μ.map (linearChart L), K)` and `(par, μ, K ∘ linearChart L)`. -/
theorem maxBound_map_linearChart_iff
    {L : Space d →ₗᵢ[ℝ] Space D} {δ : Diff D} {μ : Measure (Point d)}
    {K : Point D → F} {M : ℝ}
    (hd : ∀ p q, δ (linearChart L p) (linearChart L q) = linearChart L (par p q)) :
    MaxBound δ (μ.map (linearChart L)) K M ↔ MaxBound par μ (K ∘ linearChart L) M :=
  ⟨fun h => h.of_map_linearChart hd, fun h => h.map_linearChart hd⟩

theorem maxBound_of_map_linearChart
    {L : Space d →ₗᵢ[ℝ] Space D} {δ : Diff D} {μ : Measure (Point d)}
    {K : Point D → F} {M : ℝ}
    (hd : ∀ p q, δ (linearChart L p) (linearChart L q) = linearChart L (par p q))
    (h : MaxBound δ (μ.map (linearChart L)) K M) :
    MaxBound par μ (K ∘ linearChart L) M :=
  h.of_map_linearChart hd

/-- Parabolic subtraction commutes with every `linearChart L`. -/
theorem par_linearChart_diff (L : Space d →ₗᵢ[ℝ] Space D) (p q : Point d) :
    par (linearChart L p) (linearChart L q) = linearChart L (par p q) := by
  simp [linearChart, par, map_sub, Prod.mk_sub_mk]

/-- Heisenberg group difference commutes with any isotropic `linearChart L`. -/
theorem group_linearChart_diff {n : ℕ} {L : Space d →ₗᵢ[ℝ] Space (n + n)}
    (hL : Isotropic (groupDiff n) L) (p q : Point d) :
    groupDiff n (linearChart L p) (linearChart L q) = linearChart L (par p q) := by
  have he := hL p.1 q.1
  simp only [groupDiff] at he
  apply Prod.ext
  · simp [linearChart, par, groupDiff]
  · simp only [linearChart, groupDiff, par, Prod.snd_sub]
    linarith

theorem Annular.of_map_par_linearChart
    {L : Space d →ₗᵢ[ℝ] Space D} {μ : Measure (Point d)} {K : Point D → F} {M : ℝ}
    (h : Annular par (μ.map (linearChart L)) K M) :
    Annular par μ (K ∘ linearChart L) M :=
  h.of_map_linearChart (par_linearChart_diff L)

theorem MaxBound.of_map_par_linearChart
    {L : Space d →ₗᵢ[ℝ] Space D} {μ : Measure (Point d)} {K : Point D → F} {M : ℝ}
    (h : MaxBound par (μ.map (linearChart L)) K M) :
    MaxBound par μ (K ∘ linearChart L) M :=
  h.of_map_linearChart (par_linearChart_diff L)

theorem Annular.of_map_group_linearChart
    {n : ℕ} {L : Space d →ₗᵢ[ℝ] Space (n + n)} {μ : Measure (Point d)}
    {K : Point (n + n) → F} {M : ℝ}
    (h : Annular (groupDiff n) (μ.map (linearChart L)) K M)
    (hL : Isotropic (groupDiff n) L) :
    Annular par μ (K ∘ linearChart L) M :=
  h.of_map_linearChart (group_linearChart_diff hL)

theorem MaxBound.of_map_group_linearChart
    {n : ℕ} {L : Space d →ₗᵢ[ℝ] Space (n + n)} {μ : Measure (Point d)}
    {K : Point (n + n) → F} {M : ℝ}
    (h : MaxBound (groupDiff n) (μ.map (linearChart L)) K M)
    (hL : Isotropic (groupDiff n) L) :
    MaxBound par μ (K ∘ linearChart L) M :=
  h.of_map_linearChart (group_linearChart_diff hL)

end Kernel

@[simp]
theorem scalar_comp_linearChart (L : Space d →ₗᵢ[ℝ] Space D) (s : ℝ) :
    (scalar s : Point D → ℝ) ∘ linearChart L = scalar s := by
  funext p
  simp [scalar, gauge, linearChart, L.norm_map]

theorem Annular.scalar_of_map_linearChart
    {L : Space d →ₗᵢ[ℝ] Space D} {δ : Diff D} {μ : Measure (Point d)} {s M : ℝ}
    (h : Annular δ (μ.map (linearChart L)) (scalar s) M)
    (hd : ∀ p q, δ (linearChart L p) (linearChart L q) = linearChart L (par p q)) :
    Annular par μ (scalar s) M := by
  simpa only [scalar_comp_linearChart] using h.of_map_linearChart hd

theorem MaxBound.scalar_of_map_linearChart
    {L : Space d →ₗᵢ[ℝ] Space D} {δ : Diff D} {μ : Measure (Point d)} {s M : ℝ}
    (h : MaxBound δ (μ.map (linearChart L)) (scalar s) M)
    (hd : ∀ p q, δ (linearChart L p) (linearChart L q) = linearChart L (par p q)) :
    MaxBound par μ (scalar s) M := by
  simpa only [scalar_comp_linearChart] using h.of_map_linearChart hd

section TargetIsometry

variable {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Post-composing by a linear isometry preserves `eLpNorm`. -/
theorem eLpNorm_linearIsometry_comp (Φ : F →ₗᵢ[ℝ] G) (φ : Point d → F)
    (u : ℝ≥0∞) (μ : Measure (Point d)) :
    eLpNorm (Φ ∘ φ) u μ = eLpNorm φ u μ := by
  by_cases h : AEStronglyMeasurable φ μ
  · exact eLpNorm_congr_norm_ae (Φ.continuous.comp_aestronglyMeasurable h) h
      (Filter.Eventually.of_forall fun x => Φ.norm_map (φ x))
  · have h' : ¬ AEStronglyMeasurable (Φ ∘ φ) μ := by
      change ¬ AEStronglyMeasurable (fun x => Φ (φ x)) μ
      rwa [Φ.isometry.isEmbedding.aestronglyMeasurable_comp_iff]
    rw [eLpNorm_of_not_aestronglyMeasurable h', eLpNorm_of_not_aestronglyMeasurable h]

/-- Post-composing by a linear isometry preserves `MemLp`. -/
theorem memLp_linearIsometry_comp_iff (Φ : F →ₗᵢ[ℝ] G) (φ : Point d → F)
    (u : ℝ≥0∞) (μ : Measure (Point d)) :
    MemLp (Φ ∘ φ) u μ ↔ MemLp φ u μ :=
  Φ.lipschitzWith.memLp_comp_iff_of_antilipschitz Φ.antilipschitzWith Φ.map_zero

/-- Post-composing a kernel by a linear isometry preserves `Converges`. -/
theorem converges_linearIsometry_comp_iff (Φ : F →ₗᵢ[ℝ] G) (δ : Diff d)
    (μ : Measure (Point d)) (K : Point d → F) (f : Point d → ℝ) (I : Set ℝ) :
    Converges δ μ (Φ ∘ K) f I ↔ Converges δ μ K f I := by
  unfold Converges
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun p => ?_)
  have hfun : (fun q => f q • (Φ ∘ K) (δ p q)) = Φ ∘ fun q => f q • K (δ p q) := by
    funext q
    exact (Φ.map_smul (f q) (K (δ p q))).symm
  rw [IntegrableOn, hfun,
    LipschitzWith.integrable_comp_iff_of_antilipschitz Φ.lipschitzWith
      Φ.antilipschitzWith Φ.map_zero]
  rfl

variable [CompleteSpace F] [CompleteSpace G]

/-- Post-composing a kernel by a linear isometry commutes with `integralOn`. -/
theorem integralOn_linearIsometry_comp (Φ : F →ₗᵢ[ℝ] G) (δ : Diff d)
    (μ : Measure (Point d)) (K : Point d → F) (f : Point d → ℝ)
    (I : Set ℝ) (p : Point d) :
    integralOn δ μ (Φ ∘ K) f I p = Φ (integralOn δ μ K f I p) := by
  unfold integralOn
  simp_rw [Function.comp_apply, ← Φ.map_smul]
  exact Φ.integral_comp_comm _

/-- Post-composing a kernel by a linear isometry leaves `maximal` unchanged. -/
theorem maximal_linearIsometry_comp (Φ : F →ₗᵢ[ℝ] G) (δ : Diff d)
    (μ : Measure (Point d)) (K : Point d → F) (f : Point d → ℝ) (p : Point d) :
    maximal δ μ (Φ ∘ K) f p = maximal δ μ K f p := by
  unfold maximal
  simp_rw [integralOn_linearIsometry_comp Φ, Φ.norm_map]

/-- Post-composing a kernel by a linear isometry preserves `Annular`. -/
theorem annular_linearIsometry_comp_iff (Φ : F →ₗᵢ[ℝ] G) {δ : Diff d}
    {μ : Measure (Point d)} {K : Point d → F} {M : ℝ} :
    Annular δ μ (Φ ∘ K) M ↔ Annular δ μ K M := by
  refine ⟨fun h a b ha hab f hf => ?_, fun h a b ha hab f hf => ?_⟩
  · obtain ⟨hc, hm, hn⟩ := h a b ha hab f hf
    have heq : integralOn δ μ (Φ ∘ K) f (Ioo a b) = Φ ∘ integralOn δ μ K f (Ioo a b) :=
      funext fun p => integralOn_linearIsometry_comp Φ δ μ K f (Ioo a b) p
    rw [heq, memLp_linearIsometry_comp_iff] at hm
    rw [heq, eLpNorm_linearIsometry_comp] at hn
    exact ⟨(converges_linearIsometry_comp_iff Φ δ μ K f (Ioo a b)).mp hc, hm, hn⟩
  · obtain ⟨hc, hm, hn⟩ := h a b ha hab f hf
    have heq : integralOn δ μ (Φ ∘ K) f (Ioo a b) = Φ ∘ integralOn δ μ K f (Ioo a b) :=
      funext fun p => integralOn_linearIsometry_comp Φ δ μ K f (Ioo a b) p
    refine ⟨(converges_linearIsometry_comp_iff Φ δ μ K f (Ioo a b)).mpr hc, ?_, ?_⟩
    · rw [heq, memLp_linearIsometry_comp_iff]
      exact hm
    · rw [heq, eLpNorm_linearIsometry_comp]
      exact hn

/-- Post-composing a kernel by a linear isometry preserves `MaxBound`. -/
theorem maxBound_linearIsometry_comp_iff (Φ : F →ₗᵢ[ℝ] G) {δ : Diff d}
    {μ : Measure (Point d)} {K : Point d → F} {M : ℝ} :
    MaxBound δ μ (Φ ∘ K) M ↔ MaxBound δ μ K M := by
  have hmax (f : Point d → ℝ) : maximal δ μ (Φ ∘ K) f = maximal δ μ K f :=
    funext fun p => maximal_linearIsometry_comp Φ δ μ K f p
  refine ⟨fun h f hf => ?_, fun h f hf => ?_⟩
  · obtain ⟨hc, hm, hn⟩ := h f hf
    rw [hmax f] at hm hn
    exact ⟨fun a ha => (converges_linearIsometry_comp_iff Φ δ μ K f (Ioi a)).mp (hc a ha), hm, hn⟩
  · obtain ⟨hc, hm, hn⟩ := h f hf
    rw [← hmax f] at hm hn
    exact ⟨fun a ha => (converges_linearIsometry_comp_iff Φ δ μ K f (Ioi a)).mpr (hc a ha), hm, hn⟩

end TargetIsometry

@[simp]
theorem heat_comp_linearChart (L : Space d →ₗᵢ[ℝ] Space D) (s : ℝ) :
    (heat s : Point D → ℝ) ∘ linearChart L = heat s := by
  funext p
  simp [heat, linearChart, L.norm_map]

@[simp]
theorem evenHeat_comp_linearChart (L : Space d →ₗᵢ[ℝ] Space D) (s : ℝ) :
    (evenHeat s : Point D → Space D) ∘ linearChart L = L ∘ evenHeat s := by
  funext p
  change heat s (linearChart L p) • L p.1 = L (heat s p • p.1)
  rw [← Function.comp_apply (f := heat s), heat_comp_linearChart, map_smul]

@[simp]
theorem forwardHeat_comp_linearChart (L : Space d →ₗᵢ[ℝ] Space D) (s : ℝ) :
    (forwardHeat s : Point D → Space D) ∘ linearChart L = L ∘ forwardHeat s := by
  funext p
  dsimp only [Function.comp_apply, forwardHeat]
  have h2 : (linearChart L p).2 = p.2 := rfl
  rw [h2, ← Function.comp_apply (f := evenHeat s), evenHeat_comp_linearChart]
  split_ifs <;> simp

theorem Annular.evenHeat_of_map_linearChart
    {L : Space d →ₗᵢ[ℝ] Space D} {δ : Diff D} {μ : Measure (Point d)} {s M : ℝ}
    (h : Annular δ (μ.map (linearChart L)) (evenHeat s) M)
    (hd : ∀ p q, δ (linearChart L p) (linearChart L q) = linearChart L (par p q)) :
    Annular par μ (evenHeat s) M := by
  have hpull := h.of_map_linearChart hd
  rw [evenHeat_comp_linearChart] at hpull
  exact (annular_linearIsometry_comp_iff L).mp hpull

theorem MaxBound.evenHeat_of_map_linearChart
    {L : Space d →ₗᵢ[ℝ] Space D} {δ : Diff D} {μ : Measure (Point d)} {s M : ℝ}
    (h : MaxBound δ (μ.map (linearChart L)) (evenHeat s) M)
    (hd : ∀ p q, δ (linearChart L p) (linearChart L q) = linearChart L (par p q)) :
    MaxBound par μ (evenHeat s) M := by
  have hpull := h.of_map_linearChart hd
  rw [evenHeat_comp_linearChart] at hpull
  exact (maxBound_linearIsometry_comp_iff L).mp hpull

theorem Annular.forwardHeat_of_map_linearChart
    {L : Space d →ₗᵢ[ℝ] Space D} {δ : Diff D} {μ : Measure (Point d)} {s M : ℝ}
    (h : Annular δ (μ.map (linearChart L)) (forwardHeat s) M)
    (hd : ∀ p q, δ (linearChart L p) (linearChart L q) = linearChart L (par p q)) :
    Annular par μ (forwardHeat s) M := by
  have hpull := h.of_map_linearChart hd
  rw [forwardHeat_comp_linearChart] at hpull
  exact (annular_linearIsometry_comp_iff L).mp hpull

theorem MaxBound.forwardHeat_of_map_linearChart
    {L : Space d →ₗᵢ[ℝ] Space D} {δ : Diff D} {μ : Measure (Point d)} {s M : ℝ}
    (h : MaxBound δ (μ.map (linearChart L)) (forwardHeat s) M)
    (hd : ∀ p q, δ (linearChart L p) (linearChart L q) = linearChart L (par p q)) :
    MaxBound par μ (forwardHeat s) M := by
  have hpull := h.of_map_linearChart hd
  rw [forwardHeat_comp_linearChart] at hpull
  exact (maxBound_linearIsometry_comp_iff L).mp hpull

end Parabolic
