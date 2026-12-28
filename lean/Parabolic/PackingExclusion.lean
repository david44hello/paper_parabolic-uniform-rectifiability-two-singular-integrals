-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Simplex

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d k m : ℕ} {δ : Diff d} {ρ σ : Measure (Point d)}
  {s C ε M h r : ℝ} {x : Point d}

theorem LocalProduct.mono {S T : Set (Point d)} (hp : LocalProduct δ m T σ)
    (hsub : S ⊆ T) : LocalProduct δ m S σ := by
  obtain ⟨g, L, γ, hi, hr, hn, he⟩ := hp
  exact ⟨g, L, γ, hi, hr, hn, Measure.restrict_congr_mono hsub he⟩

theorem discrepancy_mono {S T : Set (Point d)} (hsub : S ⊆ T) :
    discrepancy δ ρ σ S ≤ discrepancy δ ρ σ T := by
  unfold discrepancy
  refine iSup_le fun f => iSup_le fun hf => ?_
  exact le_iSup_of_le f (le_iSup_of_le (hf.trans hsub) le_rfl)

/-- A single competitor on the fourfold ball is admissible at all the
smaller centers and scales, with one normalization factor for r ≥ h. -/
theorem productError_le_large_discrepancy (hs : 0 < s) (hσ : ADR par s C σ)
    (hp : LocalProduct par m (ball par 0 4) σ)
    (hx : x ∈ ball par 0 1) (hh : 0 < h) (hr : h ≤ r) (hr1 : r ≤ 1) :
    productError par ρ s C m x r ≤
      ENNReal.ofReal (h ^ (-s - 1)) * discrepancy par ρ σ (ball par 0 4) := by
  have hsub : ball par x (3 * r) ⊆ ball par 0 4 := by
    intro y hy
    exact (par_triangle 0 x y).trans_lt (by
      linarith [show gauge (par 0 x) < 1 from hx, show gauge (par x y) < 3 * r from hy])
  unfold productError
  refine iInf_le_of_le σ (iInf_le_of_le hσ (iInf_le_of_le (hp.mono hsub) ?_))
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_nonpos hh hr (by linarith))) (discrepancy_mono hsub)

theorem eventually_productError_lt {μ : ℕ → Measure (Point d)}
    (hs : 0 < s) (hε : 0 < ε) (hh : 0 < h) (hσ : ADR par s C σ)
    (hp : LocalProduct par m (ball par 0 4) σ)
    (ht : Tendsto (fun i => discrepancy par (μ i) σ (ball par 0 4)) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, ∀ x ∈ ball par 0 1, ∀ r ∈ Icc h 1,
      productError par (μ i) s C m x r < ENNReal.ofReal ε := by
  have ht' := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (h ^ (-s - 1))) ht
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at ht'
  filter_upwards [ht'.eventually_lt_const (ENNReal.ofReal_pos.mpr hε)] with i hi
  intro x hx r hr
  exact (productError_le_large_discrepancy hs hσ hp hx hh hr.1 hr.2).trans_lt hi

/-- Every prescribed finite packing bound is exceeded by a sufficiently
long truncated interval of logarithmic scales. -/
theorem exists_large_truncated_radius_integral (hC : 0 < C) (M : ℝ) :
    ∃ h : ℝ, 0 < h ∧ ENNReal.ofReal M < ENNReal.ofReal (1 / C) *
      ∫⁻ r in Ioo h 1, (ENNReal.ofReal r)⁻¹ := by
  let J := fun n : ℕ => Ioo (1 / (n + 1 : ℝ)) 1
  have hdir : Directed (· ⊆ ·) J := by
    intro i j
    rcases le_total (1 / (i + 1 : ℝ)) (1 / (j + 1 : ℝ)) with h | h
    · exact ⟨i, Subset.rfl, Ioo_subset_Ioo h le_rfl⟩
    · exact ⟨j, Ioo_subset_Ioo h le_rfl, Subset.rfl⟩
  have hcov : (⋃ n, J n) = Ioo (0 : ℝ) 1 := by
    apply Subset.antisymm
    · exact iUnion_subset fun n => Ioo_subset_Ioo (by positivity) le_rfl
    · intro t ht
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt ht.1
      exact mem_iUnion.mpr ⟨n, hn, ht.2⟩
  have htop : ENNReal.ofReal (1 / C) * (∫⁻ r in ⋃ n, J n, (ENNReal.ofReal r)⁻¹) = ∞ := by
    rw [hcov, lintegral_inv_radius_eq_top zero_lt_one,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
  rw [setLIntegral_iUnion_of_directed _ hdir, ENNReal.mul_iSup] at htop
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp ((ENNReal.ofReal_lt_top (r := M)).trans_eq htop.symm)
  exact ⟨1 / (n + 1 : ℝ), by positivity, hn⟩

/-- On a scale interval where one permitted product dimension works at
every center, HSDC pays for the entire interval times the unit ball mass. -/
theorem HSDC.truncated_bound (hpack : HSDC par ρ s C k ε M)
    (hρ : ADR par s C ρ) (hz : 0 ∈ ρ.support) (hd : Below par ρ 1)
    (hm : m = k + 1 ∨ m = k + 2) (hh : 0 < h)
    (hsmall : ∀ x ∈ ball par 0 1, ∀ r ∈ Ioo h 1,
      productError par ρ s C m x r < ENNReal.ofReal ε) :
    ENNReal.ofReal (1 / C) * (∫⁻ r in Ioo h 1, (ENNReal.ofReal r)⁻¹) ≤ ENNReal.ofReal M := by
  have hmass := (hρ.bounds 0 hz 1 zero_lt_one hd).1
  rw [Real.one_rpow] at hmass
  have hbound := hpack 0 hz 1 zero_lt_one
  rw [Real.one_rpow, mul_one] at hbound
  rw [mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left hmass zero_le) (le_trans ?_ hbound)
  rw [← setLIntegral_const]
  refine setLIntegral_mono' (measurable_ball _ _) fun x hx => ?_
  refine le_trans ?_ (lintegral_mono_set (Ioo_subset_Ioo hh.le le_rfl))
  refine setLIntegral_mono' measurableSet_Ioo fun r hr => ?_
  have he := hsmall x hx r hr
  have hmin : min (productError par ρ s C (k + 1) x r)
      (productError par ρ s C (k + 2) x r) < ENNReal.ofReal ε := by
    rcases hm with rfl | rfl
    · exact (min_le_left _ _).trans_lt he
    · exact (min_le_right _ _).trans_lt he
  simp [hmin]

/-- Quantitative exclusion. The gap depends only on the packing and growth
constants, independently of the measure, the competitor and the dimensions. -/
theorem hsdc_discrepancy_gap (hs : 0 < s) (hC : 0 < C) (hε : 0 < ε) (M : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ {d k m : ℕ} {ρ σ : Measure (Point d)},
      ADR par s C ρ → 0 ∈ ρ.support → Below par ρ 1 → HSDC par ρ s C k ε M →
      ADR par s C σ → LocalProduct par m (ball par 0 4) σ →
      m = k + 1 ∨ m = k + 2 →
      ENNReal.ofReal η ≤ discrepancy par ρ σ (ball par 0 4) := by
  obtain ⟨h, hh, hlarge⟩ := exists_large_truncated_radius_integral hC M
  have hpow : 0 < h ^ (-s - 1) := by positivity
  refine ⟨ε / h ^ (-s - 1), by positivity, ?_⟩
  intro d k m ρ σ hρ hz hd hpack hσ hp hm
  rw [ENNReal.ofReal_div_of_pos hpow,
    ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hpow).ne' ENNReal.ofReal_ne_top, mul_comm]
  by_contra! hlt
  refine hlarge.not_ge (hpack.truncated_bound hρ hz hd hm hh ?_)
  intro x hx r hr
  exact (productError_le_large_discrepancy hs hσ hp hx hh hr.1.le hr.2.le).trans_lt hlt

/-- A sequence satisfying HSDC with uniform constants cannot approach a
single admissible product on the fourfold ball in discrepancy. -/
theorem hsdc_packing_exclusion {μ : ℕ → Measure (Point d)}
    (hs : 0 < s) (hC : 0 < C) (hε : 0 < ε)
    (hμ : ∀ i, ADR par s C (μ i)) (hz : ∀ i, 0 ∈ (μ i).support)
    (hd : ∀ i, Below par (μ i) 1) (hpack : ∀ i, HSDC par (μ i) s C k ε M)
    (hσ : ADR par s C σ) (hp : LocalProduct par m (ball par 0 4) σ)
    (hm : m = k + 1 ∨ m = k + 2)
    (ht : Tendsto (fun i => discrepancy par (μ i) σ (ball par 0 4)) atTop (𝓝 0)) :
    False := by
  obtain ⟨η, hη, hgap⟩ := hsdc_discrepancy_gap hs hC hε M
  obtain ⟨i, hi⟩ := (ht.eventually_lt_const (ENNReal.ofReal_pos.mpr hη)).exists
  exact hi.not_ge (hgap (hμ i) (hz i) (hd i) (hpack i) hσ hp hm)

end Parabolic
