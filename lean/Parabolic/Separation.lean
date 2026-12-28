-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.ProductInvariance
public import Parabolic.PackScale
public import Parabolic.PackingExclusion
public import Parabolic.WeakDiscrepancy

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic
variable {d k m : ℕ} {δ : Diff d} {s C r t ε M η : ℝ}
  {μ ν σ : Measure (Point d)}

/-- HSDC is invariant under changes of scale and center, with the same
competitor constant, threshold and packing bound. -/
theorem HSDC.normalize (h : HSDC δ μ s C k ε M) (hδ : Homogeneous δ)
    (hzero : ∀ x, δ x 0 = x) (hneg : ∀ x, δ 0 x = -x)
    (p : Point d) (hr : 0 < r) :
    HSDC δ (normalizeMeasure δ s μ p r) s C k ε M := by
  unfold HSDC at *
  apply h.normalize_of_homogeneous hδ (hδ.invertibleTranslations hzero hneg) p hr
  intro x t ht
  rw [productError_normalize_at hδ hzero hneg hr ht, productError_normalize_at hδ hzero hneg hr ht]

theorem normalizeMeasure_comp (hδ : Homogeneous δ) (p x : Point d)
    (hr : 0 < r) (ht : 0 < t) (μ : Measure (Point d)) (s : ℝ) :
    normalizeMeasure δ s (normalizeMeasure δ s μ p r) (normalizeMap δ p r x) t =
      normalizeMeasure δ s μ x (r*t) := by
  have he : normalizeMap δ (normalizeMap δ p r x) t ∘ normalizeMap δ p r =
      normalizeMap δ x (r*t) := by
    funext q
    simp only [Function.comp_apply,normalizeMap,hδ.dilate,hδ.translate]
    simp only [scale, smul_smul,mul_inv_rev,mul_pow,mul_assoc]
  have hm := (hδ.continuous_normalizeMap (normalizeMap δ p r x) t).measurable
  unfold normalizeMeasure
  rw [Measure.map_smul _ hm.aemeasurable,Measure.map_map hm (hδ.continuous_normalizeMap p r).measurable,
    he,smul_smul,← ENNReal.ofReal_mul (by positivity), Real.mul_rpow hr.le ht.le,mul_comm (t ^ (-s))]

/-- Uniform separation from every fixed admissible product on a larger ball,
at every scale below the diameter. -/
def SeparatedProducts (μ : Measure (Point d)) (s C : ℝ) (k : ℕ) (η : ℝ) : Prop :=
  ∀ x ∈ μ.support, ∀ r : ℝ, 0 < r → Below par μ r →
    ∀ (m : ℕ) (σ : Measure (Point d)), ADR par s C σ → LocalProduct par m (ball par 0 4) σ →
      m = k+1 ∨ m = k+2 →
      ENNReal.ofReal η ≤ discrepancy par (normalizeMeasure par s μ x r) σ (ball par 0 4)

theorem separated_of_hsdc (hs : 0 < s) (hC : 0 < C) (hε : 0 < ε) (M : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ {d k : ℕ} {μ : Measure (Point d)}, ADR par s C μ →
      HSDC par μ s C k ε M → SeparatedProducts μ s C k η := by
  obtain ⟨η,hη,hgap⟩ := hsdc_discrepancy_gap hs hC hε M
  refine ⟨η,hη,?_⟩
  intro d k μ hμ hh x hx r hr hd m σ hσ hp hm
  obtain ⟨ha,hz,hb⟩ := hμ.normalize_at par_homogeneous hx hr hd
  exact hgap ha hz hb (hh.normalize par_homogeneous (fun _ => sub_zero _) (fun _ => zero_sub _)
    x hr) hσ hp hm

theorem SeparatedProducts.normalize (h : SeparatedProducts μ s C k η)
    (p : Point d) (hr : 0 < r) :
    SeparatedProducts (normalizeMeasure par s μ p r) s C k η := by
  intro z hz t ht hb m σ hσ hprod hm
  rw [par_homogeneous.support_normalizeMeasure par_invertibleTranslations hr] at hz
  obtain ⟨x,hx,rfl⟩ := hz
  rw [normalizeMeasure_comp par_homogeneous p x hr ht]
  exact h x hx _ (mul_pos hr ht)
    ((par_homogeneous.below_normalizeMeasure_iff hr s μ p t).mp hb) m σ hσ hprod hm

theorem discrepancy_triangle (δ : Diff d) (μ ν σ : Measure (Point d)) (U : Set (Point d)) :
    discrepancy δ μ σ U ≤ discrepancy δ μ ν U + discrepancy δ ν σ U := by
  unfold discrepancy
  refine iSup_le fun f => iSup_le fun hs => iSup_le fun hl => ?_
  have he := abs_sub_le (∫ x, f x ∂μ) (∫ x, f x ∂ν) (∫ x, f x ∂σ)
  refine (ENNReal.ofReal_le_ofReal he).trans ?_
  rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact add_le_add (le_iSup_of_le f (le_iSup_of_le hs (le_iSup_of_le hl le_rfl)))
    (le_iSup_of_le f (le_iSup_of_le hs (le_iSup_of_le hl le_rfl)))

theorem discrepancy_lower_limit {ρ : ℕ → Measure (Point d)}
    (hs : 0 < s) (hC : 0 < C) (hρ : ∀ i, ADR par s C (ρ i))
    (hz : ∀ i, 0 ∈ (ρ i).support) (hν : ν.Regular)
    (hw : Inputs.WeakOn ρ ν (ball par 0 5))
    (hgap : ∀ᶠ i in atTop, ENNReal.ofReal η ≤ discrepancy par (ρ i) σ (ball par 0 4)) :
    ENNReal.ofReal η ≤ discrepancy par ν σ (ball par 0 4) := by
  obtain ⟨A,_,h⟩ := par_homogeneous.upper_growth (d := d) hs.le hC
  have hm (i : ℕ) : ρ i (closedBall par 0 4) ≤ ENNReal.ofReal (A * (5:ℝ)^s) :=
    (measure_mono (show closedBall par (0 : Point d) 4 ⊆ ball par 0 5 from
      fun _ hx => lt_of_le_of_lt hx (by norm_num : (4:ℝ) < 5))).trans
      (h _ (hρ i) _ (hz i) _ (by norm_num))
  have ht := hw.tendsto_discrepancy (fun i => (hρ i).regular) hν hm
  have hb := ht.add (tendsto_const_nhds (x := discrepancy par ν σ (ball par 0 4)))
  rw [zero_add] at hb
  apply ge_of_tendsto hb
  filter_upwards [hgap] with i hi
  exact hi.trans (discrepancy_triangle par (ρ i) ν σ _)

end Parabolic
