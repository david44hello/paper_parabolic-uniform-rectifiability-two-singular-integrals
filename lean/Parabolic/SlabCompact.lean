-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.GlobalCompactness

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d k : ℕ} {s C η t : ℝ} {μ ν : Measure (Point d)}

/-- A failure of spread on a ball of radius R gives a slab on a ball of
radius t after normalizing at R/t. Its time thickness shrinks like 1/t². -/
theorem SeparatedProducts.slab_of_not_spread (hsep : SeparatedProducts μ s C k η)
    (hμ : ADR par s C μ) (ht : 0 < t) (hbad : ¬ Spread μ (1 / t^4)) :
    ∃ ρ : Measure (Point d), ADR par s C ρ ∧ 0 ∈ ρ.support ∧ Below par ρ t ∧
      SeparatedProducts ρ s C k η ∧
      ∀ z ∈ ρ.support ∩ ball par 0 t, |z.2| ≤ (1 / t)^2 := by
  unfold Spread at hbad
  push Not at hbad
  obtain ⟨p,hp,R,hR,hd,hthin⟩ := hbad
  have hr : 0 < R / t := div_pos hR ht
  refine ⟨normalizeMeasure par s μ p (R / t),hμ.normalize par_homogeneous p hr,
    par_homogeneous.zero_mem_support_normalizeMeasure hr s hp,?_,hsep.normalize p hr,?_⟩
  · rwa [par_homogeneous.below_normalizeMeasure_iff hr, div_mul_cancel₀ R ht.ne']
  rintro z ⟨hz,hzt⟩
  rw [par_homogeneous.support_normalizeMeasure par_invertibleTranslations hr] at hz
  obtain ⟨q,hq,rfl⟩ := hz
  have hmem : q ∈ normalizeMap par p (R / t) ⁻¹'
      ball par (normalizeMap par p (R / t) p) t := by
    rw [par_homogeneous.normalizeMap_center]
    exact hzt
  rw [par_homogeneous.preimage_ball_normalizeMap hr, div_mul_cancel₀ R ht.ne'] at hmem
  have hcenter : p ∈ μ.support ∩ ball par p R :=
    ⟨hp,by simpa [ball, par, gauge] using hR⟩
  have h := hthin p hcenter q ⟨hq,hmem⟩
  change |(R / t)⁻¹ ^ 2 * (q.2 - p.2)| ≤ (1 / t)^2
  rw [abs_mul, abs_of_nonneg (sq_nonneg _), abs_sub_comm]
  refine (mul_le_mul_of_nonneg_left h.le (sq_nonneg _)).trans ?_
  exact le_of_eq (by field_simp)

/-- Slabs on growing balls pass to the entire support of the weak limit. -/
theorem weakOn_support_time_zero_of_slabs {ρ : ℕ → Measure (Point d)}
    (hρ : ∀ j, ADR par s C (ρ j)) (hν : ν.Regular) (hw : Inputs.WeakOn ρ ν univ)
    {R ε : ℕ → ℝ} (hR : Tendsto R atTop atTop) (hε : Tendsto ε atTop (𝓝 0))
    (hslab : ∀ j, ∀ z ∈ (ρ j).support ∩ ball par 0 (R j), |z.2| ≤ ε j) :
    ∀ z ∈ ν.support, z.2 = 0 := by
  intro z hz
  obtain ⟨x,hx,ht⟩ := weakOn_support_approx_global hρ hν hw z hz
  have hc : Continuous (fun q : Point d => gauge (par 0 q)) :=
    continuous_gauge.comp (continuous_const.sub continuous_id)
  have hrad : Tendsto (fun j => gauge (par 0 (x j))) atTop (𝓝 (gauge (par 0 z))) :=
    (hc.tendsto z).comp ht
  have hsnd : Tendsto (fun j => (x j).2) atTop (𝓝 z.2) := (continuous_snd.tendsto z).comp ht
  apply abs_nonpos_iff.mp
  apply le_of_tendsto_of_tendsto hsnd.abs hε
  filter_upwards [hrad.eventually_lt_const (lt_add_one _),
    hR.eventually (eventually_ge_atTop (gauge (par 0 z) + 1))] with j hj hj'
  exact hslab j (x j) ⟨hx j,hj.trans_le hj'⟩

/-- If there is no common spread constant, a separated global limit of the
same ADR class is supported on the time-zero slice. -/
theorem exists_time_slice_of_not_uniform_spread (hs : 0 < s) (C : ℝ) (k : ℕ) (η : ℝ)
    (hfail : ¬ ∃ b : ℝ, 0 < b ∧ ∀ μ : Measure (Point d),
      ADR par s C μ → SeparatedProducts μ s C k η → Spread μ b) :
    ∃ ν : Measure (Point d), ADR par s C ν ∧ 0 ∈ ν.support ∧
      (∀ R : ℝ, Below par ν R) ∧ SeparatedProducts ν s C k η ∧
      ∀ z ∈ ν.support, z.2 = 0 := by
  let T := fun j : ℕ => (j : ℝ) + 1
  have hT (j) : 0 < T j := by unfold T; positivity
  have ht : Tendsto T atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
  have hε : Tendsto (fun j => (1 / T j)^2) atTop (𝓝 0) := by
    have hu : Tendsto (fun j => 1 / T j) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using hu.pow 2
  have hbad (j : ℕ) : ∃ μ : Measure (Point d), ADR par s C μ ∧
      SeparatedProducts μ s C k η ∧ ¬ Spread μ (1 / (T j)^4) := by
    by_contra! hall
    exact hfail ⟨1 / (T j)^4,one_div_pos.mpr (pow_pos (hT j) 4),hall⟩
  choose μ hμ hsep hthin using hbad
  choose ρ hρ hz hd hgap hslab using fun j =>
    (hsep j).slab_of_not_spread (hμ j) (hT j) (hthin j)
  have hdiam (R : ℝ) : ∀ᶠ j in atTop, Below par (ρ j) R := by
    filter_upwards [ht.eventually (eventually_ge_atTop R)] with j hj
    exact (hd j).mono hj
  obtain ⟨ν,φ,hφ,hw,hν,hzero,hbelow,_,_,_,hpass⟩ :=
    global_normalized_subsequence hs hρ hz hdiam
  refine ⟨ν,hν,hzero,hbelow,hpass k η hgap,?_⟩
  exact weakOn_support_time_zero_of_slabs (ρ := ρ ∘ φ) (fun j => hρ (φ j)) hν.regular hw
    (ht.comp hφ.tendsto_atTop) (hε.comp hφ.tendsto_atTop) (fun j => hslab (φ j))

/-- Section 4.1(c). Excluding separated measures on the time-zero slice
forces a uniform time spread on every admissible support ball. -/
theorem spread_of_no_slice (hs : 0 < s) (C : ℝ) (k : ℕ) (η : ℝ)
    (hno : ¬ ∃ ν : Measure (Point d), ADR par s C ν ∧ 0 ∈ ν.support ∧
      (∀ R : ℝ, Below par ν R) ∧ SeparatedProducts ν s C k η ∧
      ∀ z ∈ ν.support, z.2 = 0) :
    ∃ b : ℝ, 0 < b ∧ ∀ μ : Measure (Point d),
      ADR par s C μ → SeparatedProducts μ s C k η → Spread μ b := by
  by_contra hfail
  exact hno (exists_time_slice_of_not_uniform_spread hs C k η hfail)

end Parabolic
