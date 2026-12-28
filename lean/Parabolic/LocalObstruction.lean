-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.CenterProduct
public import Parabolic.LocalNormalize
public import Parabolic.Gap
public import Parabolic.ScalarSpread

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d j : ℕ} {δ : Diff d} {μ : Measure (Point d)} {s C M R : ℝ} {p : Point d}

/-- Local growth at every support center in a neighborhood of p.
Taking the smaller of the neighborhood and scale radii suffices. -/
def PatchGrowth (δ : Diff d) (μ : Measure (Point d)) (s C : ℝ) (p : Point d) (R : ℝ) : Prop :=
  ∀ x ∈ μ.support ∩ ball δ p R, ∀ t : ℝ, 0 < t → t < R →
    ENNReal.ofReal (t ^ s / C) ≤ μ (ball δ x t) ∧
    μ (ball δ x t) ≤ ENNReal.ofReal (C * t ^ s)

/-- Translate and dilate both the kernel and the product identity.
No global growth condition is used. -/
theorem no_patch_product (hδ : Homogeneous δ) (hzero : ∀ p, δ p 0 = p)
    (hneg : ∀ p, δ 0 p = -p)
    (tri : ∀ x y z, gauge (δ x z) ≤ gauge (δ x y) + gauge (δ y z))
    (hchart : ∀ L : Space j →ₗᵢ[ℝ] Space d, Isotropic δ L → PlaneMap δ (linearChart L))
    (hc : ∀ {ν : Measure (Point d)}, 0 ∈ ν.support → LocalProduct δ j (ball δ 0 1) ν →
      ∃ (L : Space j →ₗᵢ[ℝ] Space d) (γ : Measure ℝ), Isotropic δ L ∧ γ.Regular ∧
        ν.restrict (ball δ 0 1) = (productModel δ 0 L γ).restrict (ball δ 0 1))
    (hs : 0 < s) (hj : (j:ℝ) ≤ s) (hs' : s < (j:ℝ)+2)
    (hC : 0 < C) (hM : 0 < M) (hR : 0 < R)
    (hp : p ∈ μ.support) (hg : PatchGrowth δ μ s C p R) (hQ : Annular δ μ (scalar s) M) :
    ¬ LocalProduct δ j (ball δ p R) μ := by
  intro hl
  have hi := hδ.invertibleTranslations hzero hneg
  have hz := hδ.zero_mem_support_normalizeMeasure hR s hp
  have hl' : LocalProduct δ j (ball δ p (1*R)) μ := by simpa only [one_mul] using hl
  obtain ⟨L,γ,hL,hγ,he⟩ := hc hz (hl'.rescale hδ hzero hneg hR s)
  exact no_normalized_product (hchart L hL) hδ hzero tri hs hj hs' hC hM
    (hQ.rescale_scalar hδ hR p (hδ.normalizeHomeomorph hi p hR).measurableEmbedding)
    hz he (hδ.local_growth_normalize hi hC hR hg)

/-- Single-time alternative of Lemma 4.2 under the same local growth
bounds as in the product obstruction. -/
theorem no_patch_slice (hs : 0 < s) (hC : 0 < C) (hM : 0 < M) (hR : 0 < R)
    (hp : p ∈ μ.support) (hg : PatchGrowth par μ s C p R) (hQ : Annular par μ (scalar s) M)
    (t : ℝ) : ¬ ∀ q ∈ μ.support ∩ ball par p R, q.2 = t := by
  intro ht
  have hsub : μ.support ∩ ball par p (R/2) ⊆ μ.support ∩ ball par p R :=
    fun q hq => ⟨hq.1,(show gauge (par p q) < R/2 from hq.2).trans (half_lt_self hR)⟩
  refine no_single_slice hs hC hM hQ hp (half_pos hR) ?_ fun q hq => ht q (hsub hq)
  intro q hq r hr hr'
  obtain ⟨h₁,h₂⟩ := hg q (hsub hq) r hr (hr'.trans_lt (half_lt_self hR))
  have hfin := (h₂.trans_lt ENNReal.ofReal_lt_top).ne
  refine ⟨hfin,?_,?_⟩
  · simpa only [measureReal_def,ENNReal.toReal_ofReal (by positivity : 0 ≤ r ^ s / C)] using
      ENNReal.toReal_mono hfin h₁
  · simpa only [measureReal_def,ENNReal.toReal_ofReal (by positivity : 0 ≤ C * r ^ s)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h₂


/-- Lemma 4.2 for a translated vertical product on a parabolic patch.
The scalar estimate is required for the original measure. -/
theorem no_patch_product_par (hs : 0 < s) (hj : (j:ℝ) ≤ s) (hs' : s < (j:ℝ)+2)
    (hC : 0 < C) (hM : 0 < M) (hR : 0 < R)
    (hp : p ∈ μ.support) (hg : PatchGrowth par μ s C p R) (hQ : Annular par μ (scalar s) M) :
    ¬ LocalProduct par j (ball par p R) μ :=
  no_patch_product par_homogeneous (fun p => sub_zero p) (fun p => zero_sub p)
    par_triangle (fun L _ => par_linearChart L) (fun hz hl => center_product_par hz hl)
    hs hj hs' hC hM hR hp hg hQ

/-- Lemma 4.2 on a Heisenberg patch. The product plane is isotropic
before left translation. The growth bounds are needed only in the patch. -/
theorem no_patch_product_group {n : ℕ} {μ : Measure (Point (n+n))} {p : Point (n+n)}
    (hs : 0 < s) (hj : (j:ℝ) ≤ s) (hs' : s < (j:ℝ)+2)
    (hC : 0 < C) (hM : 0 < M) (hR : 0 < R)
    (hp : p ∈ μ.support) (hg : PatchGrowth (groupDiff n) μ s C p R)
    (hQ : Annular (groupDiff n) μ (scalar s) M) :
    ¬ LocalProduct (groupDiff n) j (ball (groupDiff n) p R) μ := by
  have hzero : ∀ x : Point (n+n), groupDiff n x 0 = x := by
    intro x
    have hrot : rotate (0 : Space (n+n)) = 0 := by simpa using rotate_smul 0 (0 : Space (n+n))
    simp [groupDiff,hrot]
  have hneg : ∀ x : Point (n+n), groupDiff n 0 x = -x := by
    intro x
    apply Prod.ext <;> simp [groupDiff]
  exact no_patch_product (group_homogeneous n) hzero hneg (group_triangle n)
    (fun _ hi => group_linearChart hi) (fun hz hl => center_product_groupDiff hz hl)
    hs hj hs' hC hM hR hp hg hQ

end Parabolic
