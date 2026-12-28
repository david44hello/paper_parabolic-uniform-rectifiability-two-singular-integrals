-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Schur

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d : ℕ} {δ : Diff d} {μ : Measure (Point d)} {K J : Point d → ℝ}
  {M N s C a b : ℝ}

theorem OpBound.zero : OpBound δ μ 0 M := by
  intro f _
  simp

theorem OpBound.mono (h : OpBound δ μ K M) (hle : M ≤ N) : OpBound δ μ K N := by
  intro f hf
  obtain ⟨hc,hm,hb⟩ := h f hf
  exact ⟨hc,hm,hb.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hle) _)⟩

theorem OpBound.add (hK : OpBound δ μ K M) (hJ : OpBound δ μ J N)
    (hM : 0 ≤ M) (hN : 0 ≤ N) : OpBound δ μ (K + J) (M + N) := by
  intro f hf
  obtain ⟨hc,hm,hb⟩ := hK f hf
  obtain ⟨hc',hm',hb'⟩ := hJ f hf
  have he : ((fun p => ∫ q, K (δ p q) * f q ∂μ) +
      (fun p => ∫ q, J (δ p q) * f q ∂μ)) =ᵐ[μ]
      (fun p => ∫ q, (K + J) (δ p q) * f q ∂μ) := by
    filter_upwards [hc,hc'] with p hp hp'
    simp only [Pi.add_apply, add_mul]
    exact (integral_add hp hp').symm
  refine ⟨?_,(hm.add hm').ae_eq he,?_⟩
  · filter_upwards [hc,hc'] with p hp hp'
    simp only [Pi.add_apply, add_mul]
    exact hp.add hp'
  · rw [← eLpNorm_congr_ae he, ENNReal.ofReal_add hM hN, add_mul]
    exact (eLpNorm_add_le (by norm_num)).trans (add_le_add hb hb')

/-- Open annulus, including neither endpoint. -/
def sharpCut (K : Point d → ℝ) (a b : ℝ) (z : Point d) : ℝ :=
  if gauge z ∈ Ioo a b then K z else 0

theorem measurable_sharpCut (hK : Measurable K) (a b : ℝ) :
    Measurable (sharpCut K a b) :=
  Measurable.ite (measurableSet_Ioo.preimage measurable_gauge) hK measurable_const

theorem sharpCut_section (δ : Diff d) (K : Point d → ℝ) (a b : ℝ) (f : Point d → ℝ)
    (p : Point d) :
    (fun q => sharpCut K a b (δ p q) * f q) =
      {q | gauge (δ p q) ∈ Ioo a b}.indicator (fun q => f q • K (δ p q)) := by
  funext q
  simp only [sharpCut, Set.indicator, mem_ofPred_eq, smul_eq_mul]
  split <;> simp [mul_comm]

theorem annular_iff_opBound_sharpCut (hδ : Measurable (Function.uncurry δ)) :
    Annular δ μ K M ↔ ∀ a b : ℝ, 0 < a → a < b → OpBound δ μ (sharpCut K a b) M := by
  unfold Annular OpBound Converges integralOn
  simp_rw [sharpCut_section, integrable_indicator_iff
    (measurableSet_gauge_mem hδ measurableSet_Ioo _),
    integral_indicator (measurableSet_gauge_mem hδ measurableSet_Ioo _)]

/-- The approximation can be selected separately on each annulus. A single
constant works for every ADR measure and every kernel with these data. -/
theorem Homogeneous.annular_of_approx (hδ : Homogeneous δ)
    (hsym : ∀ x y, gauge (δ x y) = gauge (δ y x))
    (hs : 0 < s) (hC : 0 < C) (L B M : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ μ : Measure (Point d), ADR δ s C μ →
      ∀ K : Point d → ℝ, Measurable K →
      (∀ a b : ℝ, 0 < a → a < b → ∃ J : Point d → ℝ,
        Measurable J ∧ OpBound δ μ J M ∧ ∀ z,
        |sharpCut K a b z - J z| ≤
          (if gauge z ≤ L * a then B * a ^ (-s) else 0) +
          (if gauge z ≤ L * b then B * b ^ (-s) else 0)) →
      Annular δ μ K A := by
  obtain ⟨E,hE,hschur⟩ := hδ.schur_two_scales hsym hs hC L B
  refine ⟨E + max M 0,add_pos_of_pos_of_nonneg hE (le_max_right _ _),?_⟩
  intro μ hμ K hK happ
  rw [annular_iff_opBound_sharpCut hδ.continuous.measurable]
  intro a b ha hab
  obtain ⟨J,hJ,hop,herr⟩ := happ a b ha hab
  have hdiff : OpBound δ μ (sharpCut K a b - J) E := by
    let H : Point d × Point d → ℝ := (sharpCut K a b - J) ∘ Function.uncurry δ
    have hm : Measurable H :=
      ((measurable_sharpCut hK a b).sub hJ).comp hδ.continuous.measurable
    exact hschur μ hμ a b ha (ha.trans hab) H hm (fun x _ y _ => herr (δ x y))
  have h := hdiff.add (hop.mono (le_max_left M 0)) hE.le (le_max_right _ _)
  rwa [sub_add_cancel] at h

/-- Family version of the comparison with a uniformly bounded untruncated operator. -/
theorem Homogeneous.annular_of_opBound (hδ : Homogeneous δ)
    (hsym : ∀ x y, gauge (δ x y) = gauge (δ y x))
    (hs : 0 < s) (hC : 0 < C) (L B M : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ μ : Measure (Point d), ADR δ s C μ →
      ∀ K : Point d → ℝ, Measurable K → ∀ J : ℝ → ℝ → Point d → ℝ,
      (∀ a b, 0 < a → a < b → Measurable (J a b)) →
      (∀ a b, 0 < a → a < b → ∀ z,
        |(if gauge z ∈ Ioo a b then K z else 0) - J a b z| ≤
          (if gauge z ≤ L * a then B * a ^ (-s) else 0) +
          (if gauge z ≤ L * b then B * b ^ (-s) else 0)) →
      (∀ a b, 0 < a → a < b → OpBound δ μ (J a b) M) →
      Annular δ μ K A := by
  obtain ⟨A,hA,hbound⟩ := hδ.annular_of_approx hsym hs hC L B M
  refine ⟨A,hA,?_⟩
  intro μ hμ K hK J hJ herr hop
  exact hbound μ hμ K hK fun a b ha hab =>
    ⟨J a b,hJ a b ha hab,hop a b ha hab,herr a b ha hab⟩

/-- Round both endpoints up to dyadic radii. They can round to the same radius. -/
theorem exists_dyadic_endpoints (ha : 0 < a) (hab : a < b) :
    ∃ i j : ℤ, i ≤ j ∧ a ≤ dyadicRadius j ∧ dyadicRadius j < 2 * a ∧
      b ≤ dyadicRadius i ∧ dyadicRadius i < 2 * b := by
  have ht : (1 : ℝ) < 2 := by norm_num
  obtain ⟨m,hm,ha'⟩ := exists_mem_Ioc_zpow ha ht
  obtain ⟨n,hn,hb'⟩ := exists_mem_Ioc_zpow (ha.trans hab) ht
  have hmn : m < n + 1 := (zpow_lt_zpow_iff_right₀ ht).mp (hm.trans (hab.trans_le hb'))
  refine ⟨-(n+1),-(m+1),by omega,?_⟩
  simp only [dyadicRadius, neg_neg]
  refine ⟨ha',?_,hb',?_⟩
  · rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm]
    exact mul_lt_mul_of_pos_left hm zero_lt_two
  · rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm]
    exact mul_lt_mul_of_pos_left hn zero_lt_two

/-- Only the size and matching properties of a smooth lower cutoff are needed. -/
structure LowerCut (s B r : ℝ) (K J : Point d → ℝ) : Prop where
  measurable : Measurable J
  vanish : ∀ z, gauge z ≤ r → J z = 0
  agree : ∀ z, 2 * r ≤ gauge z → J z = K z
  transition : ∀ z, r < gauge z → gauge z < 2 * r → |J z| ≤ B * r ^ (-s)

variable {B r t : ℝ}

/-- A sharp lower cut may include or exclude its boundary. This handles both
ends of the open annulus, without an assumption on the measure of spheres. -/
theorem LowerCut.endpoint_error (hJ : LowerCut s B r K J) (hs : 0 < s)
    (hK : ∀ z, z ≠ 0 → |K z| ≤ B * gauge z ^ (-s))
    (ht : 0 < t) (htr : t ≤ r) (hrt : r < 2 * t)
    (z : Point d) {P : Prop} [Decidable P] (hp : P → t ≤ gauge z) (hq : t < gauge z → P) :
    |(if P then K z else 0) - J z| ≤
      (if gauge z ≤ 4 * t then 2 * |B| * t ^ (-s) else 0) := by
  by_cases hfar : 2 * r ≤ gauge z
  · rw [ite_eq_left (hq (by linarith)), hJ.agree z hfar, sub_self, abs_zero]
    split <;> positivity
  have hnear := lt_of_not_ge hfar
  rw [ite_eq_left (show gauge z ≤ 4 * t by linarith)]
  have hsize {u v : ℝ} (hu : t ≤ u) (hv : |v| ≤ B * u ^ (-s)) :
      |v| ≤ |B| * t ^ (-s) :=
    hv.trans (mul_le_mul (le_abs_self _)
      (Real.rpow_le_rpow_of_nonpos ht hu (neg_nonpos.mpr hs.le))
      (Real.rpow_nonneg (ht.le.trans hu) _) (abs_nonneg _))
  have h₁ : |if P then K z else 0| ≤ |B| * t ^ (-s) := by
    split
    · rename_i h
      have hz : z ≠ 0 := by
        intro he
        have hpos := ht.trans_le (hp h)
        rw [he, gauge_zero] at hpos
        exact lt_irrefl _ hpos
      exact hsize (hp h) (hK z hz)
    · rw [abs_zero]
      positivity
  have h₂ : |J z| ≤ |B| * t ^ (-s) := by
    rcases le_or_gt (gauge z) r with h | h
    · rw [hJ.vanish z h, abs_zero]
      positivity
    · exact hsize htr (hJ.transition z h hnear)
  rw [mul_assoc, two_mul]
  exact (abs_sub _ _).trans (add_le_add h₁ h₂)

theorem sharpCut_eq_sub (K : Point d → ℝ) (hab : a < b) (z : Point d) :
    sharpCut K a b z = (if a < gauge z then K z else 0) -
      (if b ≤ gauge z then K z else 0) := by
  by_cases h : b ≤ gauge z
  · simp [sharpCut, hab.trans_le h, h, not_lt.mpr h]
  · simp [sharpCut, h, lt_of_not_ge h]

/-- The pointwise two-scale estimate used in the Schur comparison. -/
theorem sharpCut_sub_lowerCuts {u v : ℝ} {F G : Point d → ℝ}
    (hs : 0 < s) (hK : ∀ z, z ≠ 0 → |K z| ≤ B * gauge z ^ (-s))
    (ha : 0 < a) (hab : a < b)
    (hau : a ≤ u) (hua : u < 2 * a) (hbv : b ≤ v) (hvb : v < 2 * b)
    (hF : LowerCut s B u K F) (hG : LowerCut s B v K G) (z : Point d) :
    |sharpCut K a b z - (F - G) z| ≤
      (if gauge z ≤ 4 * a then 2 * |B| * a ^ (-s) else 0) +
      (if gauge z ≤ 4 * b then 2 * |B| * b ^ (-s) else 0) := by
  have hl := hF.endpoint_error hs hK ha hau hua z (P := a < gauge z)
    (fun h => h.le) id
  have hu := hG.endpoint_error hs hK (ha.trans hab) hbv hvb z (P := b ≤ gauge z)
    id (fun h => h.le)
  calc
    _ = |((if a < gauge z then K z else 0) - F z) -
        ((if b ≤ gauge z then K z else 0) - G z)| := by
      rw [sharpCut_eq_sub K hab, Pi.sub_apply]
      congr 1
      abel
    _ ≤ _ := (abs_sub _ _).trans (add_le_add hl hu)

/-- Sharp annular bounds follow from uniform bounds for the differences of
dyadic lower cuts. The same constant works across all measures and families. -/
theorem Homogeneous.annular_of_dyadic (hδ : Homogeneous δ)
    (hsym : ∀ x y, gauge (δ x y) = gauge (δ y x))
    (hs : 0 < s) (hC : 0 < C) (B M : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ μ : Measure (Point d), ADR δ s C μ →
      ∀ K : Point d → ℝ, Measurable K →
      (∀ z, z ≠ 0 → |K z| ≤ B * gauge z ^ (-s)) →
      ∀ J : ℤ → Point d → ℝ, (∀ i, LowerCut s B (dyadicRadius i) K (J i)) →
      (∀ i j, i < j → OpBound δ μ (J j - J i) M) → Annular δ μ K A := by
  obtain ⟨A,hA,hbound⟩ := hδ.annular_of_approx hsym hs hC 4 (2 * |B|) M
  refine ⟨A,hA,?_⟩
  intro μ hμ K hm hK J hJ hop
  apply hbound μ hμ K hm
  intro a b ha hab
  obtain ⟨i,j,hij,haj,hja,hbi,hib⟩ := exists_dyadic_endpoints ha hab
  refine ⟨J j - J i,(hJ j).measurable.sub (hJ i).measurable,?_,
    sharpCut_sub_lowerCuts hs hK ha hab haj hja hbi hib (hJ j) (hJ i)⟩
  rcases hij.eq_or_lt with he | hlt
  · rw [he, sub_self]
    exact OpBound.zero
  · exact hop i j hlt

end Parabolic
