-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.LimitObstruction
public import Parabolic.ProductScale
public import Parabolic.DiscScale
public import Parabolic.Normalize
public import Parabolic.AnnularScale
public import Parabolic.Symmetrize
public import Parabolic.GroupTriangle
public import Parabolic.Triangle
public import Parabolic.Exclusion

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic
variable {d : ℕ} {δ : Diff d} {s C M r : ℝ} {k m : ℕ}

/-- Every competing measure is still admissible after normalization.
The estimate also covers an empty family of competitors. -/
theorem productError_normalize_le (hδ : Homogeneous δ)
    (hzero : ∀ p, δ p 0 = p) (hneg : ∀ p, δ 0 p = -p)
    (hr : 0 < r) (s C : ℝ) (m : ℕ) (μ : Measure (Point d)) (p : Point d) :
    productError δ (normalizeMeasure δ s μ p r) s C m 0 1 ≤
      productError δ μ s C m p r := by
  unfold productError
  simp only [mul_one, Real.one_rpow, ENNReal.ofReal_one, one_mul]
  refine le_iInf fun σ => le_iInf fun hσ => le_iInf fun h => ?_
  refine iInf_le_of_le (normalizeMeasure δ s σ p r) <|
    iInf_le_of_le (hσ.normalize hδ p hr) <|
    iInf_le_of_le (h.rescale hδ hzero hneg hr s) ?_
  exact discrepancy_scale hδ hr s p μ σ

/-- The strict diameter condition is used only in the normalization.
Both possible excessive spatial dimensions are excluded uniformly. -/
theorem Homogeneous.gap_of_scalar (hδ : Homogeneous δ)
    (hzero : ∀ p, δ p 0 = p) (hneg : ∀ p, δ 0 p = -p)
    (tri : ∀ x y z, gauge (δ x z) ≤ gauge (δ x y) + gauge (δ y z))
    (hsym : ∀ x y, gauge (δ x y) = gauge (δ y x))
    (hchart : ∀ m : ℕ, ∀ L : Space m →ₗᵢ[ℝ] Space d, Isotropic δ L → PlaneMap δ (linearChart L))
    (hj : Inputs.ProductLimit δ) (k : ℕ) (hC : 0 < C) (hM : 0 < M) :
    let s := (k:ℝ) + 2
    ∃ ε : ℝ, 0 < ε ∧ ∀ μ : Measure (Point d), ADR δ s C μ →
      Annular δ μ (scalar s) M → ProductGap δ μ s C k ε := by
  intro s
  have hs : 0 < s := by unfold s; positivity
  have h0 (p : Point d) : gauge (δ 0 p) = gauge p := by rw [hneg, gauge_neg]
  obtain ⟨a,ha,h₁⟩ := uniform_unit_gap hδ h0 hzero tri hsym (hchart (k+1)) hj
    (Nat.lt_succ_self k) hs (by unfold s; push_cast; linarith)
    (by unfold s; push_cast; linarith) hC hM
  obtain ⟨b,hb,h₂⟩ := uniform_unit_gap hδ h0 hzero tri hsym (hchart (k+2)) hj
    (show k < k+2 by omega) hs (by unfold s; push_cast; linarith)
    (by unfold s; push_cast; linarith) hC hM
  refine ⟨min a b, lt_min ha hb, ?_⟩
  intro μ hμ hQ p hp r hr hD
  obtain ⟨hν,hz,hd⟩ := hμ.normalize_at hδ hp hr hD
  let he := hδ.normalizeHomeomorph (hδ.invertibleTranslations hzero hneg) p hr
  have hq := hQ.rescale_scalar hδ hr p he.measurableEmbedding
  apply le_min
  · exact (ENNReal.ofReal_le_ofReal (min_le_left a b)).trans <|
      (h₁ _ hν hz hd hq).trans (productError_normalize_le hδ hzero hneg hr s C _ μ p)
  · exact (ENNReal.ofReal_le_ofReal (min_le_right a b)).trans <|
      (h₂ _ hν hz hd hq).trans (productError_normalize_le hδ hzero hneg hr s C _ μ p)

theorem Homogeneous.hsdc_of_scalar (hδ : Homogeneous δ)
    (hzero : ∀ p, δ p 0 = p) (hneg : ∀ p, δ 0 p = -p)
    (tri : ∀ x y z, gauge (δ x z) ≤ gauge (δ x y) + gauge (δ y z))
    (hsym : ∀ x y, gauge (δ x y) = gauge (δ y x))
    (hchart : ∀ m : ℕ, ∀ L : Space m →ₗᵢ[ℝ] Space d, Isotropic δ L → PlaneMap δ (linearChart L))
    (hj : Inputs.ProductLimit δ) (k : ℕ) (hC : 0 < C) (hM : 0 < M) :
    let s := (k:ℝ) + 2
    ∃ ε G : ℝ, 0 < ε ∧ 0 < G ∧ ∀ μ : Measure (Point d), ADR δ s C μ →
      Annular δ μ (scalar s) M → HSDC δ μ s C k ε G := by
  intro s
  obtain ⟨ε,hε,hgap⟩ := hδ.gap_of_scalar hzero hneg tri hsym hchart hj k hC hM
  obtain ⟨G,hG,hpack⟩ := hδ.hsdc_of_gap (s := s) (by unfold s; linarith [Nat.cast_nonneg (α := ℝ) k]) hC
  exact ⟨ε,G,hε,hG,fun μ hμ hQ => hpack μ hμ k ε (hgap μ hμ hQ)⟩


theorem par_hsdc_of_scalar (hj : Inputs.ProductLimit (par : Diff d))
    (k : ℕ) (hC : 0 < C) (hM : 0 < M) :
    let s := (k:ℝ)+2
    ∃ ε G : ℝ, 0 < ε ∧ 0 < G ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      Annular par μ (scalar s) M → HSDC par μ s C k ε G :=
  par_homogeneous.hsdc_of_scalar (fun x => sub_zero x) (fun x => zero_sub x)
    par_triangle gauge_par_comm (fun _ L _ => par_linearChart L) hj k hC hM

variable {n : ℕ}

theorem groupDiff_comm_neg (x y : Point (n+n)) :
    groupDiff n x y = -groupDiff n y x := by
  apply Prod.ext
  · simp [groupDiff]
  · simp only [groupDiff, Prod.snd_neg]
    linarith [rotate_skew x.1 y.1]

theorem gauge_groupDiff_comm (x y : Point (n+n)) :
    gauge (groupDiff n x y) = gauge (groupDiff n y x) := by
  rw [groupDiff_comm_neg x y, gauge_neg]

theorem group_hsdc_of_scalar (hj : Inputs.ProductLimit (groupDiff n))
    (k : ℕ) (hC : 0 < C) (hM : 0 < M) :
    let s := (k:ℝ)+2
    ∃ ε G : ℝ, 0 < ε ∧ 0 < G ∧ ∀ μ : Measure (Point (n+n)), ADR (groupDiff n) s C μ →
      Annular (groupDiff n) μ (scalar s) M → HSDC (groupDiff n) μ s C k ε G := by
  refine (group_homogeneous n).hsdc_of_scalar ?_ ?_ (group_triangle n)
    gauge_groupDiff_comm (fun _ _ hi => group_linearChart hi) hj k hC hM
  · intro x
    have hz : rotate (0 : Space (n+n)) = 0 := by simpa using rotate_smul (n := n) 0 0
    apply Prod.ext <;> simp [groupDiff, hz]
  · intro x
    apply Prod.ext <;> simp [groupDiff]

/-- Corollary 7.1, from annular bounds to the geometric estimate.
For k ≥ n only the horizontal transform is needed. -/
theorem group_reverse (hc : Inputs.CaoReverse) (hj : Inputs.ProductLimit (groupDiff n))
    (hn : 0 < n) (hk : k < n+n) (μ : Measure (Point (n+n))) (C : ℝ) :
    let δ := groupDiff n
    let s := (k:ℝ)+2
    ADR δ s C μ → Bounded δ μ (horizontal s) →
    (k < n → Bounded δ μ (scalar s)) → StrongLemma δ μ s k := by
  intro δ s hμ hK hQ
  refine hc n k hn hk μ C hμ hK ?_
  intro hkn
  obtain ⟨M,hM,hq⟩ := hQ hkn
  obtain ⟨ε,G,hε,hG,h⟩ := group_hsdc_of_scalar hj k hμ.positive hM
  exact ⟨ε,G,hε,hG,h μ hμ hq⟩

end Parabolic
