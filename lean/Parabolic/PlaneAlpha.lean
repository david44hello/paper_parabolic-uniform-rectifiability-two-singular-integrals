-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.DetectionBase

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d k : ℕ} {μ : Measure (Point d)} {x : Point d}
  {s r L h ε η G : ℝ}

/-- Infimum of the nonnegative errors of the plane comparisons at
center x, radius r and aperture L. -/
def alphaError (μ : Measure (Point d)) (k : ℕ) (s : ℝ) (x : Point d) (r L : ℝ) : ℝ≥0∞ :=
  ⨅ ε : ℝ, ⨅ (_ : 0 ≤ ε), ⨅ (_ : PlaneComparison μ k s x r L ε), ENNReal.ofReal ε

theorem PlaneComparison.alphaError_le (hc : PlaneComparison μ k s x r L ε) (hε : 0 ≤ ε) :
    alphaError μ k s x r L ≤ ENNReal.ofReal ε := by
  unfold alphaError
  exact iInf_le_of_le ε (iInf_le_of_le hε (iInf_le _ hc))

theorem exists_planeComparison_of_alphaError_lt (hε : 0 < ε)
    (ha : alphaError μ k s x r L < ENNReal.ofReal ε) :
    ∃ η : ℝ, 0 ≤ η ∧ η < ε ∧ PlaneComparison μ k s x r L η := by
  unfold alphaError at ha
  obtain ⟨η, ha⟩ := iInf_lt_iff.mp ha
  obtain ⟨hη, ha⟩ := iInf_lt_iff.mp ha
  obtain ⟨hc, ha⟩ := iInf_lt_iff.mp ha
  exact ⟨η, hη, (ENNReal.ofReal_lt_ofReal_iff hε).mp ha, hc⟩

/-- The same plane works after increasing the radius and reducing the
aperture, since the new test region fits in the original one. -/
theorem PlaneComparison.reparametrize (hc : PlaneComparison μ k s x r (2 * L * h) η)
    (hh : 1 ≤ h) (hL : 0 < L) (hr : 0 < r) (hs : 0 < s) (hη : 0 ≤ η) (he : η ≤ ε) :
    PlaneComparison μ k s x (h * r) L ε := by
  obtain ⟨a, U, c, hc, hfit⟩ := hc
  refine ⟨a, U, c, hc, ?_⟩
  intro f hf hk hsub B hB hlip
  have hh' := zero_lt_one.trans_le hh
  have hrad : h * r * L ≤ r * (2 * L * h) := by
    linarith only [show 0 < h * r * L by positivity]
  have hsub' : tsupport f ⊆ ball par x (r * (2 * L * h)) := fun p hp =>
    (show gauge (par x p) < h * r * L from hsub hp).trans_le hrad
  have hpow : r ^ (s + 1) ≤ (h * r) ^ (s + 1) :=
    Real.rpow_le_rpow hr.le (le_mul_of_one_le_left hr.le hh) (by positivity)
  exact (hfit f hf hk hsub' B hB hlip).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul hpow he hη (by positivity)) hB)

/-- Failure of comparison at the enlarged radius forces a lower bound
for the alpha number at the original radius. -/
theorem alphaError_reparametrize (hh : 1 ≤ h) (hL : 0 < L) (hr : 0 < r)
    (hε : 0 < ε) (hs : 0 < s) (hbad : ¬ PlaneComparison μ k s x (h * r) L ε) :
    ENNReal.ofReal ε ≤ alphaError μ k s x r (2 * L * h) := by
  by_contra! hlt
  obtain ⟨η, hη, he, hc⟩ := exists_planeComparison_of_alphaError_lt hε hlt
  exact hbad (hc.reparametrize hh hL hr hs hη he.le)

private theorem alpha_plane_exists (hk : k ≤ d) : Nonempty (Space k →ₗᵢ[ℝ] Space d) := by
  obtain ⟨V, _, hV⟩ := exists_le_submodule_finrank_eq hk ⊥ (by simp)
  rw [← hV]
  exact ⟨V.subtypeₗᵢ.comp (stdOrthonormalBasis ℝ V).repr.symm.toLinearIsometry⟩

/-- A vertical boundary point gives a bound independent of the ambient
dimension, including when the spatial factor is zero-dimensional. -/
private theorem alpha_test_size {t B : ℝ} (ht : 0 < t) (hB : 0 ≤ B)
    {f : Point d → ℝ} (hsupp : tsupport f ⊆ ball par x t)
    (hlip : ∀ p q, |f p - f q| ≤ B * gauge (par p q)) {p : Point d} (hp : p ∈ ball par x t) :
    |f p| ≤ 2 * t * B := by
  let z : Point d := (x.1, x.2 + t ^ 2 / 4)
  have hz : gauge (par x z) = t := by
    apply (pow_left_inj₀ (gauge_nonneg _) ht.le (by decide : 4 ≠ 0)).mp
    rw [gauge_fourth]
    simp only [par, z, Prod.fst_sub, Prod.snd_sub, sub_self, norm_zero]
    ring
  have hzero : f z = 0 := by
    by_contra hne
    exact (show gauge (par x z) < t from hsupp (subset_tsupport _ hne)).ne hz
  have hpx := (hlip x p).trans
    (mul_le_mul_of_nonneg_left (show gauge (par x p) < t from hp).le hB)
  have hx := hlip x z
  rw [hz, hzero, sub_zero] at hx
  rw [abs_sub_comm] at hpx
  have htri := abs_sub_le (f p) (f x) 0
  rw [sub_zero, sub_zero] at htri
  linarith only [hx, hpx, htri]

/-- A zero coefficient on any k-plane gives an explicit comparison using
just the mass bound at the test radius. -/
theorem planeComparison_zero_density (hk : k ≤ d) (hG : 0 ≤ G)
    (hr : 0 < r) (hL : 0 < L)
    (hmass : μ (ball par x (r * L)) ≤ ENNReal.ofReal (G * (r * L) ^ s)) :
    PlaneComparison μ k s x r L (2 * G * L ^ (s + 1)) := by
  obtain ⟨U⟩ := alpha_plane_exists hk
  refine ⟨x.1, U, 0, le_rfl, ?_⟩
  intro f _ _ hsupp B hB hlip
  have hzero : ∀ p ∉ ball par x (r * L), f p = 0 :=
    fun _ hp => Function.notMem_support.mp fun h => hp (hsupp (subset_tsupport _ h))
  rw [zero_mul, sub_zero, ← setIntegral_eq_integral_of_forall_compl_eq_zero hzero,
    ← Real.norm_eq_abs]
  calc
    _ ≤ 2 * (r * L) * B * μ.real (ball par x (r * L)) :=
      norm_setIntegral_le_of_norm_le_const (hmass.trans_lt ENNReal.ofReal_lt_top)
        (fun _ hp => by
          rw [Real.norm_eq_abs]
          exact alpha_test_size (mul_pos hr hL) hB hsupp hlip hp)
    _ ≤ 2 * (r * L) * B * (G * (r * L) ^ s) :=
      mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (by positivity) hmass)
        (by positivity)
    _ = _ := by
      rw [Real.mul_rpow hr.le hL.le, Real.rpow_add_one hr.ne', Real.rpow_add_one hL.ne']
      ring

/-- Growth controls the alpha error simultaneously at every center and
positive scale. No lower growth or support assumption is needed. -/
theorem alphaError_le_growth (hk : k ≤ d) (hG : 0 ≤ G)
    (hgrowth : ∀ p t, 0 < t → μ (ball par p t) ≤ ENNReal.ofReal (G * t ^ s))
    (x : Point d) (hr : 0 < r) (hL : 0 < L) :
    alphaError μ k s x r L ≤ ENNReal.ofReal (2 * G * L ^ (s + 1)) :=
  (planeComparison_zero_density hk hG hr hL (hgrowth x _ (mul_pos hr hL))).alphaError_le
    (by positivity)

theorem alphaError_lt_top (hk : k ≤ d) (hG : 0 ≤ G)
    (hgrowth : ∀ p t, 0 < t → μ (ball par p t) ≤ ENNReal.ofReal (G * t ^ s))
    (x : Point d) (hr : 0 < r) (hL : 0 < L) :
    alphaError μ k s x r L < ∞ :=
  (alphaError_le_growth hk hG hgrowth x hr hL).trans_lt ENNReal.ofReal_lt_top

theorem alphaError_uniform (hk : k ≤ d) (s : ℝ) (hG : 0 < G) (hL : 0 < L) :
    ∃ A : ℝ, 0 < A ∧ ∀ μ : Measure (Point d),
      (∀ p t, 0 < t → μ (ball par p t) ≤ ENNReal.ofReal (G * t ^ s)) →
      ∀ x : Point d, ∀ r : ℝ, 0 < r → alphaError μ k s x r L ≤ ENNReal.ofReal A :=
  ⟨2 * G * L ^ (s + 1), by positivity,
    fun _ hg x _ hr => alphaError_le_growth hk hG.le hg x hr hL⟩

end Parabolic
