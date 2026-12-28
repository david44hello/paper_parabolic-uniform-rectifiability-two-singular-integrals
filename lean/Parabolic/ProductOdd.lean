-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddSharp

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

namespace ProductOdd

open Parabolic.Odd

variable {d m : ℕ} {s C A G R : ℝ} {L : Space m →ₗᵢ[ℝ] Space d}
  {γ : Measure ℝ} {p x : Point d} {K : Point d → ℝ}

private theorem product_chart (L : Space m →ₗᵢ[ℝ] Space d) (γ : Measure ℝ) :
    productModel par 0 L γ = ((volume : Measure (Space m)).prod γ).map
      (fun z : Point m => (L z.1, z.2)) := by
  simp only [productModel, par, neg_zero, sub_zero]

private theorem ae_range (L : Space m →ₗᵢ[ℝ] Space d) (γ : Measure ℝ) :
    ∀ᵐ p ∂productModel par 0 L γ, p.1 ∈ LinearMap.range L.toLinearMap := by
  rw [product_chart]
  have hc : IsClosed {p : Point d | p.1 ∈ LinearMap.range L.toLinearMap} :=
    (LinearMap.range L.toLinearMap).isClosed_of_finiteDimensional.preimage continuous_fst
  have hm : Measurable (fun z : Point m => (L z.1, z.2)) := by fun_prop
  exact (ae_map_iff hm.aemeasurable hc.measurableSet).mpr
    (Eventually.of_forall fun z => ⟨z.1, rfl⟩)

/-- Reflection through the spatial coordinate of a point on the plane
preserves the product, with no symmetry assumption on the time measure. -/
private theorem reflect_map (γ : Measure ℝ) [SFinite γ]
    (hp : p.1 ∈ LinearMap.range L.toLinearMap) :
    (productModel par 0 L γ).map (fun q => (p.1 + p.1 - q.1, q.2)) =
      productModel par 0 L γ := by
  obtain ⟨v, hv⟩ := hp
  change L v = p.1 at hv
  let e := fun z : Point m => (L z.1, z.2)
  let S := Prod.map (fun w : Space m => v + v - w) (id : ℝ → ℝ)
  let F := fun q : Point d => (p.1 + p.1 - q.1, q.2)
  have he : Measurable e := by unfold e; fun_prop
  have hF : Measurable F := by unfold F; fun_prop
  have hw : Measurable (fun w : Space m => v + v - w) := by fun_prop
  have hS : Measurable S := hw.prodMap measurable_id
  have hvol : ((volume : Measure (Space m)).prod γ).map S = volume.prod γ := by
    unfold S
    rw [← Measure.map_prod_map _ _ hw measurable_id, Measure.map_sub_left_eq_self, Measure.map_id]
  have hcomm : F ∘ e = e ∘ S := by
    funext z
    simp [F, S, e, map_add, map_sub, hv]
  rw [product_chart]
  change (((volume : Measure (Space m)).prod γ).map e).map F = _
  rw [Measure.map_map hF he, hcomm, ← Measure.map_map he hS, hvol]

private theorem ball_meas (p : Point d) (R : ℝ) : MeasurableSet (ball par p R) :=
  measurableSet_Iio.preimage (measurable_gauge.comp
    (measurable_const.sub measurable_id))

/-- The centered part of a testing row cancels on each spatial fiber. -/
private theorem centered_zero (γ : Measure ℝ) [SFinite γ]
    (hp : p.1 ∈ LinearMap.range L.toLinearMap) (hK : Measurable K)
    (ho : spatialOdd K) (R : ℝ) :
    (∫ q in ball par p R, K (par p q) ∂productModel par 0 L γ) = 0 := by
  let μ := productModel par 0 L γ
  let F := fun q : Point d => (p.1 + p.1 - q.1, q.2)
  let f := (ball par p R).indicator (fun q => K (par p q))
  have hf : Measurable f := (hK.comp (measurable_const.sub measurable_id)).indicator
    (ball_meas p R)
  have hF : Measurable F := by unfold F; fun_prop
  have hneg (q : Point d) : f (F q) = -f q := by
    have he : par p (F q) = (-(p.1 - q.1), p.2 - q.2) := by
      apply Prod.ext
      · change p.1 - (p.1 + p.1 - q.1) = -(p.1 - q.1)
        abel
      · rfl
    have heq : F q ∈ ball par p R ↔ q ∈ ball par p R := by
      change gauge (par p (F q)) < R ↔ gauge (par p q) < R
      rw [he]
      simp only [gauge, par, Prod.fst_sub, Prod.snd_sub, norm_neg]
    unfold f
    by_cases hq : q ∈ ball par p R
    · rw [indicator_of_mem (heq.mpr hq), indicator_of_mem hq, he, ho]
      rfl
    · rw [indicator_of_notMem (mt heq.mp hq), indicator_of_notMem hq, neg_zero]
  have hmap : μ.map F = μ := reflect_map γ hp
  have h := integral_map (μ := μ) hF.aemeasurable (hf.aestronglyMeasurable (μ := μ.map F))
  rw [hmap] at h
  simp_rw [hneg, integral_neg] at h
  rw [← integral_indicator (ball_meas p R)]
  change (∫ q, f q ∂μ) = 0
  linarith

private theorem kernel_size (hK : Inputs.StandardKernel par s A K)
    (u : Point d) (hu : 0 < gauge u) : ‖K u‖ ≤ A * gauge u ^ (-s) := by
  have h := hK.2 u 0 u (by simpa [par] using hu)
    (by simp only [par, sub_zero, sub_self, gauge_zero]; positivity)
  simpa only [par, sub_zero] using h.1

/-- Remove the centered ball of radius R. The remaining part of the double
is separated from the singularity by at least R. -/
private theorem row_bound (hγ : γ.Regular) (hs : 0 < s) (hA : 0 < A) (hG : 0 < G)
    (hμ : ADR par s C (productModel par 0 L γ))
    (hc : Continuous K) (ho : spatialOdd K) (hK : Inputs.StandardKernel par s A K)
    (hR : 0 < R)
    (hmass : productModel par 0 L γ (ball par x (2 * R)) ≤ ENNReal.ofReal (G * (2 * R) ^ s))
    (hp : p ∈ ball par x R) (hpL : p.1 ∈ LinearMap.range L.toLinearMap) :
    |∫ q in ball par x (2 * R), K (par p q) ∂productModel par 0 L γ| ≤
      A * G * (2 : ℝ) ^ s := by
  let μ := productModel par 0 L γ
  have : μ.Regular := hμ.regular
  let U := ball par x (2 * R)
  let S := ball par p R
  have hsub : S ⊆ U := by
    intro q hq
    refine (par_triangle x p q).trans_lt ?_
    linarith [show gauge (par x p) < R from hp, show gauge (par p q) < R from hq]
  have hi : IntegrableOn (fun q => K (par p q)) U μ := by
    have ht : Continuous (fun q => K (par p q)) :=
      hc.comp (continuous_const.sub continuous_id)
    exact (ht.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      (ball_subset_metric_closedBall x (by positivity : 0 ≤ 2 * R))
  have he := setIntegral_sdiff (ball_meas p R) hi hsub
  have hz : (∫ q in S, K (par p q) ∂μ) = 0 := centered_zero γ hpL hK.1 ho R
  rw [hz, sub_zero] at he
  have hdiff : μ (U \ S) ≤ ENNReal.ofReal (G * (2 * R) ^ s) :=
    (measure_mono sdiff_subset).trans hmass
  have hreal : μ.real (U \ S) ≤ G * (2 * R) ^ s := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdiff
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  have hpt (q : Point d) (hq : q ∈ U \ S) : ‖K (par p q)‖ ≤ A * R ^ (-s) := by
    have hr : R ≤ gauge (par p q) := le_of_not_gt hq.2
    exact (kernel_size hK _ (hR.trans_le hr)).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hR hr (neg_nonpos.mpr hs.le)) hA.le)
  change |∫ q in U, K (par p q) ∂μ| ≤ _
  rw [← he, ← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const (hdiff.trans_lt ENNReal.ofReal_lt_top) hpt).trans ?_
  calc
    _ ≤ A * R ^ (-s) * (G * (2 * R) ^ s) := mul_le_mul_of_nonneg_left hreal (by positivity)
    _ = A * G * (2 : ℝ) ^ s * (R ^ (-s) * R ^ s) := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR.le]
      ring
    _ = _ := by rw [← Real.rpow_add hR, neg_add_cancel, Real.rpow_zero, mul_one]

private theorem product_testing (ha : Inputs.AHPar d) (hγ : γ.Regular) (hs : 0 < s)
    (hμ : ADR par s C (productModel par 0 L γ)) (hA : 0 < A) :
    ∃ M : ℝ, 0 < M ∧ ∀ K : Point d → ℝ, Continuous K → HasCompactSupport K →
      (∀ᶠ z in 𝓝 0, K z = 0) → spatialOdd K →
      ((∀ z, K (-z) = K z) ∨ (∀ z, K (-z) = -K z)) →
      Inputs.StandardKernel par s A K → OpBound par (productModel par 0 L γ) K M := by
  obtain ⟨G, hG, hg⟩ := (par_homogeneous (d := d)).upper_growth hs.le hμ.positive
  obtain ⟨M, hM, ht⟩ := par_testing ha hμ.positive hs hA
    (by positivity : 0 < A * G * (2 : ℝ) ^ s)
  refine ⟨M, hM, ?_⟩
  intro K hc hcomp hz ho hpar hK
  refine ht _ hμ K hc hcomp hz hpar hK ?_
  intro x hx R hR
  have hU := hg _ hμ x hx (2 * R) (by positivity)
  have hS := (hg _ hμ x hx R hR).trans_lt ENNReal.ofReal_lt_top
  refine (le_abs_self _).trans ?_
  rw [← Real.norm_eq_abs]
  refine norm_setIntegral_le_of_norm_le_const_ae' hS ?_
  filter_upwards [ae_range L γ] with p hpL
  intro hp
  rw [Real.norm_eq_abs, abs_abs]
  exact row_bound hγ hs hA hG hμ hc ho hK hR hU hp hpL

private theorem sum_spatialOdd (s : ℝ) {I : Finset ℤ} {H : ℤ → Point d → ℝ}
    (ho : ∀ i ∈ I, spatialOdd (H i)) : spatialOdd (blockSum s I H) := by
  intro x t
  rw [blockSum, blockSum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [dilated, scale, smul_neg]
  rw [ho i hi, mul_neg]

/-- Apply the two parities of the testing theorem to the same spatial
product. The operator constant is independent of the interval. -/
private theorem product_blocks (ha : Inputs.AHPar d) (hγ : γ.Regular) (hs : 0 < s)
    (hμ : ADR par s C (productModel par 0 L γ)) (hA : 0 < A) :
    ∃ M : ℝ, 0 < M ∧ ∀ (I : Finset ℤ) (H : ℤ → Point d → ℝ),
      (∀ i ∈ I, SmoothBlock A (H i) ∧ spatialOdd (H i) ∧
        ∀ z, gauge z ≤ 1 / 2 ∨ 2 ≤ gauge z → H i z = 0) →
      OpBound par (productModel par 0 L γ) (blockSum s I H) M := by
  obtain ⟨B, hB, hblock⟩ := blockSum_estimates d hs hA
  obtain ⟨M, hM, hop⟩ := product_testing ha hγ hs hμ hB
  refine ⟨M + M, add_pos hM hM, ?_⟩
  intro I H hH
  have test (F : ℤ → Point d → ℝ)
      (hf : ∀ i ∈ I, SmoothBlock A (F i) ∧ spatialOdd (F i) ∧
        ∀ z, gauge z ≤ 1 / 4 ∨ 4 ≤ gauge z → F i z = 0)
      (hpar : (∀ z, blockSum s I F (-z) = blockSum s I F z) ∨
        (∀ z, blockSum s I F (-z) = -blockSum s I F z)) :
      OpBound par (productModel par 0 L γ) (blockSum s I F) M := by
    obtain ⟨hc, hcomp, hz, hstd, _⟩ :=
      hblock I F (fun i hi => ⟨(hf i hi).1, (hf i hi).2.2⟩)
    exact hop _ hc hcomp hz (sum_spatialOdd s (fun i hi => (hf i hi).2.1)) hpar hstd
  have hzero (i : ℤ) (hi : i ∈ I) (z : Point d)
      (hz : gauge z ≤ 1 / 4 ∨ 4 ≤ gauge z) : H i z = 0 ∧ H i (-z) = 0 := by
    have hw : gauge z ≤ 1 / 2 ∨ 2 ≤ gauge z :=
      hz.imp (fun h => by linarith) (fun h => by linarith)
    exact ⟨(hH i hi).2.2 _ hw, (hH i hi).2.2 _ (by rwa [gauge_neg])⟩
  have hn (r : ℝ) (z : Point d) : scale r (-z) = -scale r z := by simp [scale]
  rw [← blockSum_anti_add_symm]
  refine OpBound.add (test _ ?_ (Or.inr ?_)) (test _ ?_ (Or.inl ?_)) hM.le hM.le
  · intro i hi
    refine ⟨(hH i hi).1.anti, (hH i hi).2.1.anti, ?_⟩
    intro z hz
    obtain ⟨hz₁, hz₂⟩ := hzero i hi z hz
    rw [anti, hz₁, hz₂, sub_zero, zero_div]
  · intro z
    simp only [blockSum, dilated, hn, anti_neg, mul_neg, Finset.sum_neg_distrib]
  · intro i hi
    refine ⟨(hH i hi).1.symm, (hH i hi).2.1.symm, ?_⟩
    intro z hz
    obtain ⟨hz₁, hz₂⟩ := hzero i hi z hz
    rw [Odd.symm, hz₁, hz₂, add_zero, zero_div]
  · intro z
    simp only [blockSum, dilated, hn, symm_neg]

private theorem product_annular (ha : Inputs.AHPar d) (hγ : γ.Regular) (hs : 0 < s)
    (hμ : ADR par s C (productModel par 0 L γ)) (B : ℕ → ℝ) :
    ∃ N : ℝ, 0 < N ∧ ∀ K : Point d → ℝ, OddClass s B K →
      Annular par (productModel par 0 L γ) K N := by
  obtain ⟨A, hA, hraw⟩ := raw_bounds d s B
  obtain ⟨P, _, hop⟩ := product_blocks ha hγ hs hμ hA
  obtain ⟨D, hD, hstd⟩ := standardKernel d s B
  obtain ⟨N, hN, hsharp⟩ := (par_homogeneous (d := d)).annular_of_dyadic
    gauge_par_comm hs hμ.positive D P
  refine ⟨N, hN, ?_⟩
  intro K hK
  have hk := hstd K hK
  have hsize (z : Point d) (hz : z ≠ 0) : |K z| ≤ D * gauge z ^ (-s) := by
    rw [← Real.norm_eq_abs]
    exact kernel_size hk z ((gauge_nonneg z).lt_of_ne (Ne.symm (mt (gauge_eq_zero_iff z).mp hz)))
  apply hsharp _ hμ K hk.1 hsize (rawLower K) (rawLower_cut hs hD hk)
  intro a b hab
  rw [← blockSum_raw s K hab.le]
  exact hop _ _ (fun i _ => hraw K hK _ (dyadic_pos i))

end ProductOdd

/-- Spatially odd kernels on a product of plane volume and a time measure.
The maximal estimate follows from the two parabolic testing inputs. -/
theorem odd_on_product {d m : ℕ} {C s : ℝ} (ha : Inputs.AHPar d)
    (hu : Inputs.HLYYUniform d) (L : Space m →ₗᵢ[ℝ] Space d) (γ : Measure ℝ)
    (hγ : γ.Regular) (hs : 0 < s) (hμ : ADR par s C (productModel par 0 L γ))
    (B : ℕ → ℝ) (K : Point d → ℝ) (hK : OddClass s B K) :
    ∃ N : ℝ, 0 < N ∧ MaxBound par (productModel par 0 L γ) K N := by
  obtain ⟨M, hM, hann⟩ := ProductOdd.product_annular ha hγ hs hμ B
  obtain ⟨N, hN, hmax⟩ := Odd.odd_max_of_annular hu hμ.positive hs B hM
  exact ⟨N, hN, hmax _ hμ K hK (hann K hK)⟩

end Parabolic
