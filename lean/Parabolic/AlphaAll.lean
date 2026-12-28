-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.AlphaDyadic
public import Parabolic.DisjointMass

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d k : ℕ} {s C M R : ℝ}

/-- Shrink the outer radius only when it already covers the support.
In that case three halves of the diameter still covers the support. -/
private theorem alpha_interior_radius {μ : Measure (Point d)} {p : Point d}
    (hd : Below par μ 0) (hp : p ∈ μ.support) (hR : 0 < R) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ R ∧ Below par μ (ρ / 2) ∧
      μ.restrict (ball par p R) = μ.restrict (ball par p ρ) := by
  by_cases hb : Below par μ (R / 2)
  · exact ⟨R, hR, le_rfl, hb, rfl⟩
  rcases diameter_cases hd with hall | ⟨D, hD, hlt, hub⟩
  · exact (hb (hall _)).elim
  have hle : D ≤ R / 2 := le_of_not_gt fun h => hb (hlt _ h)
  have hfull (r : ℝ) (hr : D < r) : μ.restrict (ball par p r) = μ := by
    apply Measure.restrict_eq_self_of_ae_mem
    filter_upwards [Measure.support_mem_ae (μ := μ)] with q hq
    exact (hub p hp q hq).trans_lt hr
  refine ⟨3 * D / 2, by positivity, by linarith, hlt _ (by linarith), ?_⟩
  rw [hfull R (by linarith), hfull (3 * D / 2) (by linarith)]

/-- The exponent k+2 costs no more than the squared dyadic ratios. -/
private theorem alpha_dyadic_power_sum {I : Finset ℤ} (hs : s = (k : ℝ) + 2)
    (hR : 0 < R) (hI : ∀ i ∈ I, dyadicRadius i ≤ R) :
    (∑ i ∈ I, dyadicRadius i ^ s) ≤ 4 / 3 * R ^ s := by
  calc
    _ ≤ ∑ i ∈ I, (dyadicRadius i / R) ^ 2 * R ^ s := by
      refine Finset.sum_le_sum fun i hi => ?_
      have hp := div_pos (dyadic_pos i) hR
      rw [← div_le_iff₀ (Real.rpow_pos_of_pos hR s), ← Real.div_rpow (dyadic_pos i).le hR.le,
        hs, Real.rpow_add hp, Real.rpow_natCast, Real.rpow_two]
      exact mul_le_of_le_one_left (sq_nonneg _)
        (pow_le_one₀ hp.le ((div_le_one hR).mpr (hI i hi)))
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (dyadic_ratio_sq_sum hI) (Real.rpow_nonneg hR.le _)

/-- The dyadic alpha estimate at every outer radius. Scales larger than
the interior testing radius are charged to their own scale volumes. -/
theorem alpha_all (hc : Inputs.CaoBestOn d k (range (lifted (d := d))))
    (hk : k < d) (hs : s = (k : ℝ) + 2) (hC : 0 < C) (hM : 0 < M) :
    ∃ D : ℝ, 0 < D ∧
      ∀ μ : Measure (Point d), ADR par s C μ → Square par μ s k M →
      ∀ p ∈ μ.support, ∀ R : ℝ, 0 < R →
      ∀ I : Finset ℤ, (∀ i ∈ I, dyadicRadius i ≤ R) →
        (∑ i ∈ I, ∫⁻ q in ball par p R, (alphaError μ k s q (dyadicRadius i) 100) ^ 2 ∂μ) ≤
          ENNReal.ofReal (D * R ^ s) := by
  obtain ⟨A, hA, hbound⟩ := alpha_dyadic_all hc hk hs hC hM
  have hs' : 0 < s := by rw [hs]; positivity
  obtain ⟨G, hG, hg⟩ := par_upper_growth_all_centers d hs' hC
  obtain ⟨T, hT, ht⟩ := alphaError_uniform hk.le s hG (by norm_num : (0 : ℝ) < 100)
  refine ⟨A + T ^ 2 * G * (4 / 3), by positivity, ?_⟩
  intro μ hμ hsq p hp R hR I hI
  obtain ⟨ρ, hρ, hρR, hd, heq⟩ := alpha_interior_radius hμ.diameter hp hR
  simp_rw [heq]
  let f := fun i => ∫⁻ q in ball par p ρ, (alphaError μ k s q (dyadicRadius i) 100) ^ 2 ∂μ
  let fine := fun i => dyadicRadius i ≤ ρ
  let J := I.filter fun i => ¬fine i
  have hfine : (∑ i ∈ I.filter fine, f i) ≤ ENNReal.ofReal (A * R ^ s) := by
    refine (hbound μ hμ hsq p hp ρ hρ hd _ (fun i hi => (Finset.mem_filter.mp hi).2)).trans ?_
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hρ.le hρR hs'.le) hA.le)
  have hsingle (i : ℤ) (hi : i ∈ J) : f i ≤ ENNReal.ofReal (T ^ 2 * G * dyadicRadius i ^ s) := by
    have hri : ρ ≤ dyadicRadius i := le_of_not_ge (Finset.mem_filter.mp hi).2
    calc
      _ ≤ ∫⁻ _q in ball par p ρ, (ENNReal.ofReal T) ^ 2 ∂μ :=
        lintegral_mono fun q => pow_le_pow_left₀ zero_le (ht μ (hg μ hμ) q _ (dyadic_pos i)) 2
      _ ≤ (ENNReal.ofReal T) ^ 2 * ENNReal.ofReal (G * dyadicRadius i ^ s) := by
        rw [setLIntegral_const]
        exact mul_le_mul_of_nonneg_left ((hg μ hμ p ρ hρ).trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hρ.le hri hs'.le) hG.le))) zero_le
      _ = _ := by
        rw [← ENNReal.ofReal_pow hT.le, ← ENNReal.ofReal_mul (sq_nonneg _), mul_assoc]
  have hcoarse : (∑ i ∈ J, f i) ≤ ENNReal.ofReal (T ^ 2 * G * (4 / 3) * R ^ s) := by
    refine (Finset.sum_le_sum hsingle).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => by have := dyadic_pos i; positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [← Finset.mul_sum, mul_assoc (T ^ 2 * G)]
    exact mul_le_mul_of_nonneg_left
      (alpha_dyadic_power_sum hs hR (fun i hi => hI i (Finset.mem_filter.mp hi).1)) (by positivity)
  change (∑ i ∈ I, f i) ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not I fine, add_mul,
    ENNReal.ofReal_add (by positivity) (by positivity)]
  exact add_le_add hfine hcoarse

/-- The unrestricted estimate for the full series of dyadic radii up to R. -/
theorem alpha_all_tsum (hc : Inputs.CaoBestOn d k (range (lifted (d := d))))
    (hk : k < d) (hs : s = (k : ℝ) + 2) (hC : 0 < C) (hM : 0 < M) :
    ∃ D : ℝ, 0 < D ∧
      ∀ μ : Measure (Point d), ADR par s C μ → Square par μ s k M →
      ∀ p ∈ μ.support, ∀ R : ℝ, 0 < R →
        (∑' i : {j : ℤ // dyadicRadius j ≤ R},
          ∫⁻ q in ball par p R, (alphaError μ k s q (dyadicRadius i.1) 100) ^ 2 ∂μ) ≤
          ENNReal.ofReal (D * R ^ s) := by
  obtain ⟨D, hD, hbound⟩ := alpha_all hc hk hs hC hM
  refine ⟨D, hD, ?_⟩
  intro μ hμ hsq p hp R hR
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun I => ?_
  have h := hbound μ hμ hsq p hp R hR (I.image Subtype.val) (by
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
    exact j.property)
  rw [Finset.sum_image Subtype.val_injective.injOn] at h
  exact h

end Parabolic
