-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Sharp
public import Parabolic.WBP

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d : ℕ} {δ : Diff d} {μ : Measure (Point d)}
  {K : ℤ → Point d → ℝ} {s C B L A G R : ℝ} {x : Point d} {i j h : ℤ}

/-- The Section 3 test on retained scales. Each increment acts on the
whole measure, and the outer integral is over a support ball. -/
def RetainedTest (δ : Diff d) (μ : Measure (Point d)) (K : ℤ → Point d → ℝ)
    (s L A : ℝ) : Prop :=
  ∀ x ∈ μ.support, ∀ R : ℝ, 0 < R → Below δ μ (R/2) →
    ∀ I : Finset ℤ, (∀ k ∈ I, dyadicRadius k ≤ R/4 ∧ Below δ μ (L * dyadicRadius k)) →
      (∫ p in ball δ x R, |∑ k ∈ I, ∫ q, (K (k+1) - K k) (δ p q) ∂μ| ∂μ) ≤ A * R^s

namespace Retained

theorem radius_pos (i : ℤ) : 0 < dyadicRadius i := by
  unfold dyadicRadius
  positivity

theorem radius_anti : Antitone dyadicRadius := by
  intro i j hij
  exact zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) (neg_le_neg hij)

/-- Round once, then clamp to [i,j]. Both the empty fine block and the
empty coarse block are allowed. -/
theorem split_index (hL : 1000 ≤ L) (hR : 0 < R) (hbelow : Below δ μ (R/2))
    (hij : i ≤ j) :
    ∃ h : ℤ, i ≤ h ∧ h ≤ j ∧ (h = i ∨ R/(4*L) ≤ dyadicRadius h) ∧
      ∀ k ∈ Finset.Ico h j, dyadicRadius k ≤ R/4 ∧ Below δ μ (L * dyadicRadius k) := by
  have hl : 0 < L := by linarith
  have ha : 0 < R/(4*L) := by positivity
  obtain ⟨_,m,_,hm,hm',_,_⟩ := exists_dyadic_endpoints ha (lt_add_one _)
  let h := min j (max i m)
  have hh : i ≤ h := le_min hij (le_max_left _ _)
  refine ⟨h,hh,min_le_left _ _,?_,?_⟩
  · rcases le_total m i with he | he
    · left
      simp [h,max_eq_left he,min_eq_right hij]
    · right
      exact hm.trans (radius_anti (by simp [h,max_eq_right he]))
  intro k hk
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hk
  have hmk : m ≤ k := by unfold h at h₁; omega
  have hk' := (radius_anti hmk).trans hm'.le
  have hkL : L * dyadicRadius k ≤ R/2 := by
    refine (mul_le_mul_of_nonneg_left hk' hl.le).trans (le_of_eq ?_)
    field_simp
    norm_num
  refine ⟨?_,?_⟩
  · have ht := mul_le_mul_of_nonneg_right (show 2 ≤ L by linarith) (radius_pos k).le
    linarith
  · obtain ⟨p,hp,q,hq,hpq⟩ := hbelow
    exact ⟨p,hp,q,hq,hkL.trans_lt hpq⟩

theorem telescope (F : ℤ → ℝ) (hij : i ≤ j) :
    ∑ k ∈ Finset.Ico i j, (F (k+1) - F k) = F j - F i := by
  induction j, hij using Int.leInduction with
  | base => simp
  | succ j hj ih =>
    have he : Finset.Ico i (j+1) = insert j (Finset.Ico i j) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [he, Finset.sum_insert (by simp), ih]
    ring

theorem ball_meas (hδ : Homogeneous δ) (x : Point d) (R : ℝ) :
    MeasurableSet (ball δ x R) :=
  measurableSet_Iio.preimage (measurable_gauge.comp
    (hδ.continuous.measurable.comp measurable_prodMk_left))

/-- Uniform integrability on any two finite balls for endpoint differences. -/
theorem local_integrable (hδ : Homogeneous δ) (hm : ∀ k, Measurable (K k))
    (hb : ∀ k z, |K k z| ≤ B * dyadicRadius k ^ (-s))
    {S T : Set (Point d)} (hS : μ S < ⊤) (hT : μ T < ⊤) (i j : ℤ) :
    (∀ p, IntegrableOn (fun q => (K j - K i) (δ p q)) T μ) ∧
      IntegrableOn (fun p => |∫ q in T, (K j - K i) (δ p q) ∂μ|) S μ := by
  refine hδ.local_test_integrable ((hm j).sub (hm i))
    (D := B * dyadicRadius j ^ (-s) + B * dyadicRadius i ^ (-s)) ?_ hS hT
  intro z
  exact (abs_sub _ _).trans (add_le_add (hb j z) (hb i z))

/-- Fine increments are supported in the double of the testing ball for
each testing point, so telescoping there gives full-measure integrals. -/
theorem fine_eq (hδ : Homogeneous δ)
    (tri : ∀ x p q, gauge (δ x q) ≤ gauge (δ x p) + gauge (δ p q))
    (hm : ∀ k, Measurable (K k))
    (hb : ∀ k z, |K k z| ≤ B * dyadicRadius k ^ (-s))
    (hz : ∀ k z, 2 * dyadicRadius k ≤ gauge z → (K (k+1) - K k) z = 0)
    (hT : μ (ball δ x (2*R)) < ⊤) (hhj : h ≤ j)
    (hsmall : ∀ k ∈ Finset.Ico h j, dyadicRadius k ≤ R/4)
    {p : Point d} (hp : p ∈ ball δ x R) :
    (∫ q in ball δ x (2*R), (K j - K h) (δ p q) ∂μ) =
      ∑ k ∈ Finset.Ico h j, ∫ q, (K (k+1) - K k) (δ p q) ∂μ := by
  let F := fun k q => (K (k+1) - K k) (δ p q)
  have hi (k : ℤ) : IntegrableOn (F k) (ball δ x (2*R)) μ :=
    (local_integrable hδ hm hb hT hT k (k+1)).1 p
  have he : (fun q => (K j - K h) (δ p q)) =
      fun q => ∑ k ∈ Finset.Ico h j, F k q := by
    funext q
    exact (telescope (fun k => K k (δ p q)) hhj).symm
  rw [he, integral_finsetSum _ (fun k _ => hi k)]
  refine Finset.sum_congr rfl fun k hk => ?_
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro q hq
  apply hz
  change gauge (δ x p) < R at hp
  have hq' : 2*R ≤ gauge (δ x q) := le_of_not_gt hq
  linarith [tri x p q,hsmall k hk,radius_pos k]

/-- On an interior testing radius, the half-ball lower bound absorbs R^s. -/
theorem radius_le_mass (hμ : ADR δ s C μ) (hx : x ∈ μ.support)
    (hR : 0 < R) (hbelow : Below δ μ (R/2)) (hS : μ (ball δ x R) < ⊤) :
    R^s ≤ (2:ℝ)^s * C * μ.real (ball δ x R) := by
  have hC := hμ.positive
  have hl := (hμ.bounds x hx _ (half_pos hR) hbelow).1
  have hsub : ball δ x (R/2) ⊆ ball δ x R :=
    fun _ h => lt_trans h (half_lt_self hR)
  have h := ENNReal.toReal_mono hS.ne (hl.trans (measure_mono hsub))
  rw [ENNReal.toReal_ofReal (by positivity), Real.div_rpow hR.le (by norm_num)] at h
  change R^s / (2:ℝ)^s / C ≤ μ.real (ball δ x R) at h
  rw [div_div, div_le_iff₀ (by positivity), mul_comm (μ.real _)] at h
  exact h

/-- The coarse contribution is controlled by just the two endpoint sizes. -/
theorem coarse_bound (hs : 0 < s) (hG : 0 < G) (hL : 0 < L)
    (hb : ∀ k z, |K k z| ≤ B * dyadicRadius k ^ (-s))
    (hR : 0 < R) (hT : μ (ball δ x (2*R)) < ⊤)
    (hmass : μ.real (ball δ x (2*R)) ≤ G * (2*R)^s)
    (hih : i ≤ h) (hl : h = i ∨ R/(4*L) ≤ dyadicRadius h) (p : Point d) :
    |∫ q in ball δ x (2*R), (K h - K i) (δ p q) ∂μ| ≤
      2 * |B| * G * (8*L)^s := by
  rcases hl with rfl | hl
  · simp only [sub_self, Pi.zero_apply, integral_zero, abs_zero]
    positivity
  have hh := radius_pos h
  have hpow := Real.rpow_le_rpow_of_nonpos hh (radius_anti hih) (neg_nonpos.mpr hs.le)
  have hsize (z : Point d) : |(K h - K i) z| ≤ 2 * |B| * dyadicRadius h ^ (-s) := by
    rw [Pi.sub_apply]
    refine (abs_sub _ _).trans ((add_le_add (hb h z) (hb i z)).trans ?_)
    rw [two_mul, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity))
      (mul_le_mul (le_abs_self B) hpow (Real.rpow_nonneg (radius_pos i).le _) (abs_nonneg _))
  have hratio : 2*R / dyadicRadius h ≤ 8*L := by
    rw [div_le_iff₀ hh]
    rw [div_le_iff₀ (by positivity)] at hl
    linarith
  rw [← Real.norm_eq_abs]
  refine (norm_setIntegral_le_of_norm_le_const hT (fun q _ => hsize (δ p q))).trans ?_
  calc
    _ ≤ 2 * |B| * dyadicRadius h ^ (-s) * (G * (2*R)^s) :=
      mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = 2 * |B| * G * (2*R / dyadicRadius h)^s := by
      rw [Real.div_rpow (by positivity) hh.le, Real.rpow_neg hh.le, div_eq_mul_inv]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hratio hs.le)
      (by positivity)

/-- Combine the full-measure fine test with the coarse endpoint estimate. -/
theorem interior (hδ : Homogeneous δ)
    (tri : ∀ x p q, gauge (δ x q) ≤ gauge (δ x p) + gauge (δ p q))
    (hs : 0 < s) (hμ : ADR δ s C μ) (hG : 0 < G)
    (hg : ∀ x ∈ μ.support, ∀ R : ℝ, 0 < R →
      μ (ball δ x R) ≤ ENNReal.ofReal (G * R^s))
    (hm : ∀ k, Measurable (K k))
    (hb : ∀ k z, |K k z| ≤ B * dyadicRadius k ^ (-s))
    (hz : ∀ k z, 2 * dyadicRadius k ≤ gauge z → (K (k+1) - K k) z = 0)
    (hL : 1000 ≤ L) (hA : 0 < A) (ht : RetainedTest δ μ K s L A)
    (hij : i ≤ j) (hx : x ∈ μ.support) (hR : 0 < R) (hbelow : Below δ μ (R/2)) :
    (∫ p in ball δ x R, |∫ q in ball δ x (2*R), (K j - K i) (δ p q) ∂μ| ∂μ) ≤
      (A*((2:ℝ)^s*C) + 2 * |B| * G * (8*L)^s) * μ.real (ball δ x R) := by
  let S := ball δ x R
  let T := ball δ x (2*R)
  let W := 2 * |B| * G * (8*L)^s
  let F := fun (k l : ℤ) p => ∫ q in T, (K l - K k) (δ p q) ∂μ
  have hS : μ S < ⊤ := (hg x hx R hR).trans_lt ENNReal.ofReal_lt_top
  have hT : μ T < ⊤ := (hg x hx (2*R) (by positivity)).trans_lt ENNReal.ofReal_lt_top
  have hmass : μ.real T ≤ G * (2*R)^s := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hg x hx (2*R) (by positivity))
    rwa [ENNReal.toReal_ofReal (by positivity)] at h
  obtain ⟨h,hih,hhj,hl,hfine⟩ := split_index hL hR hbelow hij
  have hi := local_integrable hδ hm hb hS hT
  have hpoint (p : Point d) : |F i j p| ≤ |F h j p| + W := by
    have he : F i j p = F h j p + F i h p := by
      unfold F
      rw [← integral_add ((hi h j).1 p) ((hi i h).1 p)]
      exact integral_congr_ae (Eventually.of_forall fun q => by simp [sub_add_sub_cancel])
    rw [he]
    exact (abs_add_le _ _).trans (add_le_add le_rfl
      (coarse_bound hs hG (by linarith : 0 < L) hb hR hT hmass hih hl p))
  have hsmall : (∫ p in S, |F h j p| ∂μ) ≤ A * R^s := by
    refine le_trans (le_of_eq ?_) (ht x hx R hR hbelow (Finset.Ico h j) hfine)
    refine setIntegral_congr_fun (ball_meas hδ x R) ?_
    intro p hp
    exact congrArg abs (fine_eq hδ tri hm hb hz hT hhj (fun k hk => (hfine k hk).1) hp)
  have hw : IntegrableOn (fun _ => W) S μ := integrableOn_const hS.ne
  calc
    _ ≤ ∫ p in S, (|F h j p| + W) ∂μ :=
      integral_mono (hi i j).2 ((hi h j).2.add hw) hpoint
    _ = (∫ p in S, |F h j p| ∂μ) + μ.real S * W := by
      rw [integral_add (hi h j).2 hw, setIntegral_const, smul_eq_mul]
    _ ≤ A * ((2:ℝ)^s * C * μ.real S) + μ.real S * W :=
      add_le_add (hsmall.trans (mul_le_mul_of_nonneg_left
        (radius_le_mass hμ hx hR hbelow hS) hA.le)) le_rfl
    _ = _ := by unfold S W; ring

/-- At finite diameter a ball failing the half-radius condition has full
measure, as does its double. Replace it by the radius 3D/2. -/
theorem of_interior {F : Point d → ℝ} {W : ℝ} (hd : Below δ μ 0)
    (ht : ∀ x ∈ μ.support, ∀ R : ℝ, 0 < R → Below δ μ (R/2) →
      (∫ p in ball δ x R, |∫ q in ball δ x (2*R), F (δ p q) ∂μ| ∂μ) ≤
        W * μ.real (ball δ x R)) :
    DoubledBallTest δ μ F W := by
  intro x hx R hR
  by_cases hbelow : Below δ μ (R/2)
  · exact ht x hx R hR hbelow
  rcases diameter_cases hd with hall | ⟨D,hD,hlt,hbound⟩
  · exact (hbelow (hall _)).elim
  have hle : D ≤ R/2 := le_of_not_gt fun h => hbelow (hlt _ h)
  have hfull (r : ℝ) (hr : D < r) : μ.restrict (ball δ x r) = μ := by
    apply Measure.restrict_eq_self_of_ae_mem
    filter_upwards [Measure.support_mem_ae (μ := μ)] with y hy
    exact (hbound x hx y hy).trans_lt hr
  have hmass (r : ℝ) (hr : D < r) : μ.real (ball δ x r) = μ.real univ := by
    rw [← measureReal_restrict_apply_univ, hfull r hr]
  have hu := ht x hx (3*D/2) (by positivity) (hlt _ (by linarith))
  rw [hfull (3*D/2) (by linarith), hfull (2*(3*D/2)) (by linarith),
    hmass (3*D/2) (by linarith)] at hu
  rw [hfull R (by linarith), hfull (2*R) (by linarith), hmass R (by linarith)]
  exact hu

end Retained

/-- Section 3 reduction, uniform over the measures and the kernel families.
The constant depends on the growth data, the aperture and the two size constants. -/
theorem Homogeneous.uniform_doubledBallTest_of_retained (hδ : Homogeneous δ)
    (tri : ∀ x p q, gauge (δ x q) ≤ gauge (δ x p) + gauge (δ p q))
    (hs : 0 < s) (hC : 0 < C) (B : ℝ) (hL : 1000 ≤ L) (hA : 0 < A) :
    ∃ W : ℝ, 0 < W ∧ ∀ μ : Measure (Point d), ADR δ s C μ →
      ∀ K : ℤ → Point d → ℝ, (∀ k, Measurable (K k)) →
      (∀ k z, |K k z| ≤ B * dyadicRadius k ^ (-s)) →
      (∀ k z, 2 * dyadicRadius k ≤ gauge z → (K (k+1) - K k) z = 0) →
      RetainedTest δ μ K s L A →
      ∀ i j : ℤ, i < j → DoubledBallTest δ μ (K j - K i) W := by
  obtain ⟨G,hG,hgrowth⟩ := hδ.upper_growth hs.le hC
  have hl : 0 < L := by linarith
  refine ⟨A * ((2:ℝ)^s * C) + 2 * |B| * G * (8*L)^s, by positivity, ?_⟩
  intro μ hμ K hm hb hz ht i j hij
  refine Retained.of_interior hμ.diameter ?_
  intro x hx R hR hd
  exact Retained.interior hδ tri hs hμ hG (hgrowth μ hμ) hm hb hz hL hA ht hij.le hx hR hd

/-- A retained test on the full-measure increments suffices for every pair
of dyadic endpoints in the doubled-ball test. -/
theorem Homogeneous.doubledBallTest_of_retained (hδ : Homogeneous δ)
    (tri : ∀ x p q, gauge (δ x q) ≤ gauge (δ x p) + gauge (δ p q))
    (hs : 0 < s) (hμ : ADR δ s C μ)
    (hm : ∀ k, Measurable (K k))
    (hb : ∀ k z, |K k z| ≤ B * dyadicRadius k ^ (-s))
    (hz : ∀ k z, 2 * dyadicRadius k ≤ gauge z → (K (k+1) - K k) z = 0)
    (hL : 1000 ≤ L) (hA : 0 < A) (ht : RetainedTest δ μ K s L A) :
    ∃ W : ℝ, 0 < W ∧ ∀ i j : ℤ, i < j → DoubledBallTest δ μ (K j - K i) W := by
  obtain ⟨W,hW,h⟩ := hδ.uniform_doubledBallTest_of_retained tri hs hμ.positive B hL hA
  exact ⟨W,hW,h μ hμ K hm hb hz ht⟩

end Parabolic
