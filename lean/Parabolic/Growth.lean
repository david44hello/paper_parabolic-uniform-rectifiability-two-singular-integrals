-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Group
public import Parabolic.Maximal

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic
variable {d : ℕ} {δ : Diff d}

/-- The joint continuity, translation and dilation laws needed to normalize support balls. -/
structure Homogeneous (δ : Diff d) : Prop where
  continuous : Continuous (Function.uncurry δ)
  diag : ∀ p, δ p p = 0
  translate : ∀ p q x, δ (δ p x) (δ q x) = δ p q
  dilate : ∀ r p q, δ (scale r p) (scale r q) = scale r (δ p q)

theorem par_homogeneous : Homogeneous (par : Diff d) where
  continuous := continuous_uncurry_par
  diag := fun p => sub_self p
  translate := by intro p q x; simp [par]
  dilate := by intro r p q; ext <;> simp [scale, par, smul_sub, mul_sub]

theorem rotate_smul {n : ℕ} (r : ℝ) (z : Space (n+n)) :
    rotate (r • z) = r • rotate z := by
  ext i
  refine Fin.addCases ?_ ?_ i <;> intro j <;>
    simp only [rotate_left, rotate_right, PiLp.smul_apply, smul_neg]

theorem group_homogeneous (n : ℕ) : Homogeneous (groupDiff n) where
  continuous := continuous_uncurry_groupDiff n
  diag := by intro p; simp [groupDiff, rotate_orthogonal]
  translate := by
    intro p q x
    simpa only [neg_neg] using left_translate_difference (-x) p q
  dilate := by
    intro r p q
    apply Prod.ext
    · simp [scale, groupDiff, smul_sub]
    · simp only [scale, groupDiff, rotate_smul, real_inner_smul_left, real_inner_smul_right]
      ring

theorem gauge_scale {r : ℝ} (hr : 0 < r) (p : Point d) :
    gauge (scale r p) = r * gauge p := by
  have hz (z : Point d) : 0 ≤ gauge z := Real.sqrt_nonneg _
  apply (pow_left_inj₀ (hz _) (mul_nonneg hr.le (hz _)) (by decide : 4 ≠ 0)).mp
  rw [gauge_fourth, mul_pow, gauge_fourth]
  simp only [scale, norm_smul, Real.norm_of_nonneg hr.le]
  ring

theorem unit_box {p : Point d} (hp : gauge p ≤ 1) :
    p ∈ Metric.closedBall (0 : Point d) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  refine ⟨(spatial_le_gauge _).trans hp, ?_⟩
  have h := pow_le_pow_left₀ (show 0 ≤ gauge p from Real.sqrt_nonneg _) hp 4
  rw [gauge_fourth] at h
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sq_abs]
  nlinarith [show 0 ≤ ‖p.1‖^4 by positivity]

private theorem cover_aux {X : Type} [TopologicalSpace X] {K : Set X} (hc : IsCompact K)
    {V : Set (X × X)} (ho : IsOpen V) (hdiag : ∀ x, (x,x) ∈ V) :
    ∃ (I : Finset X) (U : X → Set X),
      (∀ p ∈ K, ∃ i ∈ I, p ∈ U i) ∧ (∀ i, U i ×ˢ U i ⊆ V) := by
  have hex (p : X) : ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ U ×ˢ U ⊆ V := by
    obtain ⟨A,B,hA,hpa,hB,hpb,h⟩ := mem_nhds_prod_iff'.mp (ho.mem_nhds (hdiag p))
    exact ⟨A ∩ B,hA.inter hB,⟨hpa,hpb⟩,fun _ hz => h ⟨hz.1.1,hz.2.2⟩⟩
  choose U hU hu hpair using hex
  obtain ⟨I,hI⟩ := hc.elim_finite_subcover U hU (fun p _ => mem_iUnion.mpr ⟨p,hu p⟩)
  refine ⟨I,U,?_,hpair⟩
  intro p hp
  obtain ⟨i,hi,hpi⟩ := mem_iUnion₂.mp (hI hp)
  exact ⟨i,hi,hpi⟩

/-- One finite cover works for every rescaled support in the fixed geometry. -/
theorem Homogeneous.cover (hδ : Homogeneous δ) :
    ∃ (I : Finset (Point d)) (U : Point d → Set (Point d)),
      (∀ p, gauge p ≤ 1 → ∃ i ∈ I, p ∈ U i) ∧
      ∀ i, ∀ p ∈ U i, ∀ q ∈ U i, gauge (δ p q) < 1/2 := by
  let V := (gauge ∘ Function.uncurry δ) ⁻¹' Iio (1/2 : ℝ)
  have ho : IsOpen V := (isOpen_Iio (a := (1/2 : ℝ))).preimage
    ((continuous_gauge (d := d)).comp hδ.continuous)
  have hdiag (p : Point d) : (p,p) ∈ V := by
    change gauge (δ p p) < 1/2
    rw [hδ.diag]
    simp [gauge]
  have hc : IsCompact (Metric.closedBall (0 : Point d) 1) := isCompact_closedBall _ _
  obtain ⟨I,U,hI,hpair⟩ := cover_aux hc ho hdiag
  refine ⟨I,U,fun p hp => hI p (unit_box hp),?_⟩
  intro i p hp q hq
  change (p,q) ∈ V
  exact hpair i ⟨hp,hq⟩

theorem diameter_cases {μ : Measure (Point d)} (hpos : Below δ μ 0) :
    (∀ r : ℝ, Below δ μ r) ∨
    (∃ D : ℝ, 0 < D ∧ (∀ r : ℝ, r < D → Below δ μ r) ∧
      ∀ p ∈ μ.support, ∀ q ∈ μ.support, gauge (δ p q) ≤ D) := by
  classical
  by_cases hu : ∀ r : ℝ, Below δ μ r
  · exact Or.inl hu
  right
  obtain ⟨R,hR⟩ := not_forall.mp hu
  let S := {r : ℝ | ∃ p ∈ μ.support, ∃ q ∈ μ.support, gauge (δ p q) = r}
  have hb : BddAbove S := by
    refine ⟨R, ?_⟩
    rintro _ ⟨p,hp,q,hq,rfl⟩
    exact le_of_not_gt fun h => hR ⟨p,hp,q,hq,h⟩
  obtain ⟨x,hx,y,hy,hxy⟩ := hpos
  have hm : gauge (δ x y) ∈ S := ⟨x,hx,y,hy,rfl⟩
  refine ⟨sSup S,hxy.trans_le (le_csSup hb hm),?_,
    fun p hp q hq => le_csSup hb ⟨p,hp,q,hq,rfl⟩⟩
  intro r hr
  obtain ⟨a,⟨p,hp,q,hq,rfl⟩,ha⟩ := exists_lt_of_lt_csSup ⟨_,hm⟩ hr
  exact ⟨p,hp,q,hq,ha⟩

/-- For finite diameter, the ball bounds strictly below the diameter give a
uniform bound on the mass of the entire support. -/
theorem Homogeneous.total_bound (hδ : Homogeneous δ) {s C : ℝ} (hs : 0 ≤ s) (hC : 0 < C) :
    ∃ G : ℝ, 0 < G ∧ ∀ μ : Measure (Point d), ADR δ s C μ →
      ∀ D : ℝ, 0 < D → Below δ μ (D/2) →
      (∀ p ∈ μ.support, ∀ q ∈ μ.support, gauge (δ p q) ≤ D) →
      μ univ ≤ ENNReal.ofReal (G * D ^ s) := by
  classical
  obtain ⟨I,U,hcover,hpair⟩ := hδ.cover
  refine ⟨(I.card : ℝ)*C + 1,by positivity,?_⟩
  intro μ hμ D hD hbelow hub
  obtain ⟨x,hx,_⟩ := hμ.diameter
  let N := fun p => scale D⁻¹ (δ p x)
  let B := fun i => μ.support ∩ (N ⁻¹' U i)
  have hmass : μ univ ≤ μ (⋃ i ∈ I, B i) := by
    apply measure_mono_ae
    filter_upwards [Measure.support_mem_ae (μ := μ)] with p hp
    intro _
    have hN : gauge (N p) ≤ 1 := by
      rw [show N p = scale D⁻¹ (δ p x) from rfl, gauge_scale (by positivity)]
      exact (inv_mul_le_iff₀ hD).mpr (by simpa using hub p hp x hx)
    obtain ⟨i,hi,hpi⟩ := hcover _ hN
    exact mem_iUnion₂.mpr ⟨i,hi,hp,hpi⟩
  have hball (i : Point d) : μ (B i) ≤ ENNReal.ofReal (C * D ^ s) := by
    rcases (B i).eq_empty_or_nonempty with he | ⟨p,hp⟩
    · simp [he]
    have hsub : B i ⊆ ball δ p (D/2) := by
      intro q hq
      have h := hpair i (N p) hp.2 (N q) hq.2
      unfold N at h
      rw [hδ.dilate, hδ.translate, gauge_scale (by positivity), inv_mul_lt_iff₀ hD] at h
      change gauge (δ p q) < D/2
      linarith
    refine (measure_mono hsub).trans ((hμ.bounds p hp.1 _ (by positivity) hbelow).2.trans ?_)
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (by linarith : D/2 ≤ D) hs) hC.le)
  refine hmass.trans ((measure_biUnion_finset_le I B).trans ?_)
  calc
    _ ≤ ∑ _i ∈ I, ENNReal.ofReal (C * D ^ s) := Finset.sum_le_sum fun i _ => hball i
    _ = ENNReal.ofReal ((I.card : ℝ) * (C * D ^ s)) := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg I.card),
        ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (((I.card : ℝ)*C + 1) * D ^ s) := by
      rw [← mul_assoc]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right zero_le_one) (Real.rpow_nonneg hD.le _))


/-- Uniform upper growth at all support centers, including radii beyond the diameter. -/
theorem Homogeneous.upper_growth (hδ : Homogeneous δ) {s C : ℝ} (hs : 0 ≤ s) (hC : 0 < C) :
    ∃ A : ℝ, 0 < A ∧ ∀ μ : Measure (Point d), ADR δ s C μ →
      ∀ p ∈ μ.support, ∀ R : ℝ, 0 < R → μ (ball δ p R) ≤ ENNReal.ofReal (A * R^s) := by
  obtain ⟨G,hG,hbound⟩ := hδ.total_bound hs hC
  refine ⟨max C G,lt_max_of_lt_left hC,?_⟩
  intro μ hμ p hp R hR
  by_cases hb : Below δ μ R
  · exact (hμ.bounds p hp R hR hb).2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hR.le _)))
  rcases diameter_cases hμ.diameter with hall|⟨D,hD,hbelow,hupper⟩
  · exact (hb (hall R)).elim
  have hDR : D ≤ R := le_of_not_gt fun h => hb (hbelow R h)
  refine (measure_mono (subset_univ _)).trans
    ((hbound μ hμ D hD (hbelow _ (by linarith)) hupper).trans ?_)
  exact ENNReal.ofReal_le_ofReal (mul_le_mul (le_max_right _ _)
    (Real.rpow_le_rpow hD.le hDR hs) (Real.rpow_nonneg hD.le _) (le_max_of_le_left hC.le))

theorem Homogeneous.unit_nhds (hδ : Homogeneous δ) : ball δ 0 1 ∈ 𝓝 (0 : Point d) := by
  have h : Continuous (fun p : Point d => gauge (δ 0 p)) :=
    continuous_gauge.comp (hδ.continuous.comp (continuous_const.prodMk continuous_id))
  apply (isOpen_Iio.preimage h).mem_nhds
  change gauge (δ 0 0) < 1
  rw [hδ.diag]
  simp [gauge]

end Parabolic
