-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Geometry
public import Parabolic.Dust.GeometricMeasureTheory.Covering.FourCornerDust

@[expose] public section
open MeasureTheory Set GeometricMeasureTheory
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {k d : ℕ}

abbrev CornerSource (k : ℕ) := Space 2 × (Fin (k + 1) → ℝ)

def cornerDomain (k : ℕ) : Set (CornerSource k) :=
  fourCornerDust ×ˢ Icc 0 1

theorem isCompact_cornerDomain (k : ℕ) : IsCompact (cornerDomain k) :=
  isCompact_fourCornerDust.prod isCompact_Icc

/-- The first two coordinates carry the dust and the next block carries the cube. -/
def cornerIndex (hd : k + 3 ≤ d) : Fin (2 + (k + 1)) ↪ Fin d :=
  Fin.castLEEmb (by omega)

/-- Place the product in the initial spatial coordinates, with zero padding and time. -/
def cornerPoint (_hd : k + 3 ≤ d) (x : CornerSource k) : Point d :=
  (WithLp.toLp 2 fun i =>
    if h : i.val < 2 + (k + 1) then
      Fin.append (fun j => x.1 j) x.2 ⟨i.val, h⟩
    else 0, 0)

@[simp] theorem cornerPoint_time (hd : k + 3 ≤ d) (x : CornerSource k) :
    (cornerPoint hd x).2 = 0 := rfl

theorem cornerPoint_coord (hd : k + 3 ≤ d) (x : CornerSource k) (i : Fin (2 + (k + 1))) :
    (cornerPoint hd x).1 (cornerIndex hd i) = Fin.append (fun j => x.1 j) x.2 i := by
  change (if h : i.val < 2 + (k + 1) then
    Fin.append (fun j => x.1 j) x.2 ⟨i.val, h⟩ else 0) = _
  rw [dite_eq_left i.isLt]

@[simp] theorem cornerPoint_dust (hd : k + 3 ≤ d) (x : CornerSource k) (i : Fin 2) :
    (cornerPoint hd x).1 (cornerIndex hd (i.castAdd (k + 1))) = x.1 i := by
  rw [cornerPoint_coord, Fin.append_left]

@[simp] theorem cornerPoint_cube (hd : k + 3 ≤ d) (x : CornerSource k) (i : Fin (k + 1)) :
    (cornerPoint hd x).1 (cornerIndex hd (i.natAdd 2)) = x.2 i := by
  rw [cornerPoint_coord, Fin.append_right]

theorem cornerPoint_pad (hd : k + 3 ≤ d) (x : CornerSource k) (i : Fin d)
    (hi : k + 3 ≤ i.val) : (cornerPoint hd x).1 i = 0 := by
  simp [cornerPoint, show ¬ i.val < 2 + (k + 1) by omega]

theorem gauge_cornerPoint (hd : k + 3 ≤ d) (x y : CornerSource k) :
    gauge (par (cornerPoint hd x) (cornerPoint hd y)) =
      dist (cornerPoint hd x) (cornerPoint hd y) := by
  simp [par, dist_eq_norm, cornerPoint]

theorem cornerPoint_dist_sq (hd : k + 3 ≤ d) (x y : CornerSource k) :
    dist (cornerPoint hd x) (cornerPoint hd y) ^ 2 =
      dist x.1 y.1 ^ 2 + ∑ i, dist (x.2 i) (y.2 i) ^ 2 := by
  let f := fun i => dist ((cornerPoint hd x).1 i) ((cornerPoint hd y).1 i) ^ 2
  have h : (∑ i, f (cornerIndex hd i)) = ∑ i, f i := by
    apply Fintype.sum_of_injective (cornerIndex hd) (cornerIndex hd).injective _ f _ (fun _ => rfl)
    intro i hi
    have hge : k + 3 ≤ i.val := by
      by_contra! hlt
      exact hi ⟨⟨i.val, by omega⟩, rfl⟩
    simp [f, cornerPoint_pad hd _ i hge]
  rw [Prod.dist_eq, cornerPoint_time, cornerPoint_time, dist_self,
    max_eq_left dist_nonneg, PiLp.dist_sq_eq_of_L2, ← h, Fin.sum_univ_add,
    PiLp.dist_sq_eq_of_L2 x.1 y.1]
  simp only [f, cornerPoint_dust, cornerPoint_cube]

theorem dist_le_cornerPoint_dist (hd : k + 3 ≤ d) (x y : CornerSource k) :
    dist x y ≤ dist (cornerPoint hd x) (cornerPoint hd y) := by
  rw [Prod.dist_eq, max_le_iff, dist_pi_le_iff dist_nonneg]
  constructor
  · rw [← sq_le_sq₀ dist_nonneg dist_nonneg, cornerPoint_dist_sq]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  · intro i
    rw [← sq_le_sq₀ dist_nonneg dist_nonneg, cornerPoint_dist_sq]
    exact le_add_of_nonneg_of_le (sq_nonneg _) (Finset.single_le_sum
      (f := fun j => dist (x.2 j) (y.2 j) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))

theorem cornerPoint_dist_le (hd : k + 3 ≤ d) (x y : CornerSource k) :
    dist (cornerPoint hd x) (cornerPoint hd y) ≤ Real.sqrt (k + 2) * dist x y := by
  have ha : dist x.1 y.1 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_left _ _
  have hb : dist x.2 y.2 ≤ dist x y := by rw [Prod.dist_eq]; exact le_max_right _ _
  rw [← sq_le_sq₀ dist_nonneg (by positivity), cornerPoint_dist_sq,
    mul_pow, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ dist x y ^ 2 + ∑ _i : Fin (k + 1), dist x y ^ 2 := by
      apply add_le_add (pow_le_pow_left₀ dist_nonneg ha 2)
      exact Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ dist_nonneg ((dist_le_pi_dist x.2 y.2 i).trans hb) 2
    _ = _ := by simp [Finset.sum_const]; ring

theorem continuous_cornerPoint (hd : k + 3 ≤ d) : Continuous (cornerPoint hd) :=
  (LipschitzWith.of_dist_le_mul (K := ⟨Real.sqrt (k + 2), Real.sqrt_nonneg _⟩)
    (cornerPoint_dist_le hd)).continuous

theorem cornerPoint_injective (hd : k + 3 ≤ d) : Function.Injective (cornerPoint hd) := by
  intro x y h
  exact dist_le_zero.mp ((dist_le_cornerPoint_dist hd x y).trans (by rw [h, dist_self]))

theorem cornerDomain_dist_le {x y : CornerSource k}
    (hx : x ∈ cornerDomain k) (hy : y ∈ cornerDomain k) : dist x y ≤ 4 := by
  rw [Prod.dist_eq, max_le_iff, dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 4)]
  constructor
  · have h := (Metric.edist_le_ediam_of_mem hx.1 hy.1).trans ediam_fourCornerDust_le
    rwa [edist_dist, ENNReal.ofReal_le_ofReal_iff (by norm_num : (0 : ℝ) ≤ 4)] at h
  · intro i
    rw [Real.dist_eq, abs_le]
    have hxi : x.2 i ∈ Icc (0 : ℝ) 1 := ⟨hx.2.1 i, hx.2.2 i⟩
    have hyi : y.2 i ∈ Icc (0 : ℝ) 1 := ⟨hy.2.1 i, hy.2.2 i⟩
    constructor <;> linarith [hxi.1, hxi.2, hyi.1, hyi.2]

def cornerCubeMeasure (k : ℕ) : Measure (Fin (k + 1) → ℝ) :=
  volume.restrict (Icc 0 1)

instance (k : ℕ) : IsProbabilityMeasure (cornerCubeMeasure k) :=
  ⟨by simp [cornerCubeMeasure, Real.volume_Icc_pi]⟩

theorem cornerCubeMeasure_ball_le (x : Fin (k + 1) → ℝ) {r : ℝ} (hr : 0 < r) :
    cornerCubeMeasure k (Metric.ball x r) ≤ ENNReal.ofReal ((2 * r) ^ (k + 1)) := by
  apply (Measure.restrict_le_self (μ := volume) (Metric.ball x r)).trans
  rw [Real.volume_pi_ball x hr, Fintype.card_fin]

/-- At a boundary point take a box of side r shifted into the unit cube. -/
theorem le_cornerCubeMeasure_ball {x : Fin (k + 1) → ℝ} (hx : x ∈ Icc 0 1)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ENNReal.ofReal (r ^ (k + 1)) ≤ cornerCubeMeasure k (Metric.ball x r) := by
  let a : Fin (k + 1) → ℝ := fun i => max 0 (x i - r)
  let b : Fin (k + 1) → ℝ := fun i => a i + r
  have ha (i) : a i ≤ x i := max_le (hx.1 i) (sub_le_self _ hr.le)
  have hb (i) : b i ≤ 1 := by
    have h : a i ≤ 1 - r :=
      max_le (sub_nonneg.mpr hr1) (sub_le_sub (show x i ≤ 1 from hx.2 i) le_rfl)
    unfold b
    linarith
  rw [cornerCubeMeasure, Measure.restrict_apply measurableSet_ball]
  calc
    _ = volume (univ.pi fun i => Ioo (a i) (b i)) := by
      rw [Real.volume_pi_Ioo]
      simp [b, ENNReal.ofReal_pow hr.le]
    _ ≤ _ := by
      apply measure_mono
      intro y hy
      have hyi (i) : y i ∈ Ioo (a i) (b i) := hy i (mem_univ i)
      refine ⟨?_, fun i => (le_max_left _ _).trans (hyi i).1.le,
        fun i => (hyi i).2.le.trans (hb i)⟩
      rw [Metric.mem_ball, dist_pi_lt_iff hr]
      intro i
      rw [Real.dist_eq, abs_lt]
      have h₁ : x i - r < y i := (le_max_right _ _).trans_lt (hyi i).1
      have h₂ : y i < a i + r := (hyi i).2
      constructor <;> linarith [ha i]

def cornerProduct (k : ℕ) : Measure (CornerSource k) :=
  fourCornerDustMeasure.prod (cornerCubeMeasure k)

instance (k : ℕ) : IsProbabilityMeasure (cornerProduct k) := by
  unfold cornerProduct
  infer_instance

def cornerMeasure (hd : k + 3 ≤ d) : Measure (Point d) :=
  (cornerProduct k).map (cornerPoint hd)

instance (hd : k + 3 ≤ d) : IsProbabilityMeasure (cornerMeasure hd) :=
  (Measure.isProbabilityMeasure_map_iff (continuous_cornerPoint hd).aemeasurable).2 inferInstance

theorem cornerProduct_ball (x : CornerSource k) (r : ℝ) :
    cornerProduct k (Metric.ball x r) =
      fourCornerDustMeasure (Metric.ball x.1 r) * cornerCubeMeasure k (Metric.ball x.2 r) := by
  rw [cornerProduct, ← Measure.prod_prod, ball_prod_same]

theorem cornerProduct_ball_le (x : CornerSource k) {r : ℝ} (hr : 0 < r) :
    cornerProduct k (Metric.ball x r) ≤ ENNReal.ofReal (4 * 2 ^ (k + 1) * r ^ (k + 2)) := by
  rw [cornerProduct_ball]
  calc
    _ ≤ (4 * ENNReal.ofReal r) * ENNReal.ofReal ((2 * r) ^ (k + 1)) := by
      gcongr
      · exact fourCornerDustMeasure_ball_le _ hr
      · exact cornerCubeMeasure_ball_le _ hr
    _ = ENNReal.ofReal ((4 * r) * (2 * r) ^ (k + 1)) := by
      rw [ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * r),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4), ENNReal.ofReal_ofNat]
    _ = _ := by rw [mul_pow, pow_succ r (k + 1)]; congr 1; ring

theorem le_cornerProduct_ball {x : CornerSource k} (hx : x ∈ cornerDomain k)
    {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    ENNReal.ofReal (r ^ (k + 2) / 16) ≤ cornerProduct k (Metric.ball x r) := by
  rw [cornerProduct_ball, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 16),
    ENNReal.ofReal_ofNat, ENNReal.div_le_iff (by norm_num) (by norm_num),
    pow_succ' r (k + 1), ENNReal.ofReal_mul hr.le]
  calc
    _ ≤ (16 * fourCornerDustMeasure (Metric.ball x.1 r)) *
        cornerCubeMeasure k (Metric.ball x.2 r) := by
      gcongr
      · exact ofReal_le_fourCornerDustMeasure_ball hx.1 hr (by linarith)
      · exact le_cornerCubeMeasure_ball hx.2 hr hr1
    _ = _ := by ring

theorem ae_cornerDomain (k : ℕ) : ∀ᵐ x ∂cornerProduct k, x ∈ cornerDomain k := by
  apply (Measure.ae_prod_mem_iff_ae_ae_mem (isCompact_cornerDomain k).measurableSet).2
  have hdust : ∀ᵐ x ∂fourCornerDustMeasure, x ∈ fourCornerDust := fourCornerDustMeasure_compl
  filter_upwards [hdust] with x hx
  exact (ae_restrict_mem measurableSet_Icc).mono fun _ hy => ⟨hx, hy⟩

theorem support_cornerMeasure (hd : k + 3 ≤ d) :
    (cornerMeasure hd).support = cornerPoint hd '' cornerDomain k := by
  have hc := (isCompact_cornerDomain k).image (continuous_cornerPoint hd)
  have hm := (continuous_cornerPoint hd).aemeasurable (μ := cornerProduct k)
  apply Subset.antisymm
  · apply Measure.support_subset_of_isClosed hc.isClosed
    apply (ae_map_iff hm hc.measurableSet).2
    exact (ae_cornerDomain k).mono fun x hx => mem_image_of_mem _ hx
  · rintro _ ⟨x, hx, rfl⟩
    apply (Measure.mem_support_iff_forall _).2
    intro U hU
    have hp := (continuous_cornerPoint hd).continuousAt.preimage_mem_nhds hU
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hp
    have ht : 0 < min r 1 := lt_min hr zero_lt_one
    refine lt_of_lt_of_le ?_ (Measure.le_map_apply hm U)
    refine lt_of_lt_of_le ?_ (measure_mono ((Metric.ball_subset_ball (min_le_left r 1)).trans hsub))
    exact (ENNReal.ofReal_pos.mpr (by positivity)).trans_le
      (le_cornerProduct_ball hx ht (min_le_right _ _))

theorem isCompact_support_cornerMeasure (hd : k + 3 ≤ d) :
    IsCompact (cornerMeasure hd).support := by
  rw [support_cornerMeasure]
  exact (isCompact_cornerDomain k).image (continuous_cornerPoint hd)

theorem cornerPoint_mem_support (hd : k + 3 ≤ d) {x : CornerSource k} (hx : x ∈ cornerDomain k) :
    cornerPoint hd x ∈ (cornerMeasure hd).support := by
  rw [support_cornerMeasure]
  exact mem_image_of_mem _ hx

theorem cornerMeasure_time_zero (hd : k + 3 ≤ d) {p : Point d}
    (hp : p ∈ (cornerMeasure hd).support) : p.2 = 0 := by
  rw [support_cornerMeasure] at hp
  obtain ⟨x, _, rfl⟩ := hp
  rfl

/-- Coordinate criterion for checking that a proposed vertex belongs to the support. -/
theorem mem_support_cornerMeasure_iff (hd : k + 3 ≤ d) (p : Point d) :
    p ∈ (cornerMeasure hd).support ↔
      p.2 = 0 ∧
      (∀ i : Fin 2, p.1 (cornerIndex hd (i.castAdd (k + 1))) ∈ symmetricCantorSet (1 / 4)) ∧
      (∀ i : Fin (k + 1), p.1 (cornerIndex hd (i.natAdd 2)) ∈ Icc (0 : ℝ) 1) ∧
      (∀ i : Fin d, k + 3 ≤ i.val → p.1 i = 0) := by
  rw [support_cornerMeasure]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨rfl, ?_, ?_, cornerPoint_pad hd x⟩
    · simp only [cornerPoint_dust, Fin.forall_fin_two]
      exact hx.1
    · intro i
      rw [cornerPoint_cube]
      exact ⟨hx.2.1 i, hx.2.2 i⟩
  · rintro ⟨ht, ha, hb, hz⟩
    let a : Space 2 := WithLp.toLp 2 fun i => p.1 (cornerIndex hd (i.castAdd (k + 1)))
    let b : Fin (k + 1) → ℝ := fun i => p.1 (cornerIndex hd (i.natAdd 2))
    have hx : (a, b) ∈ cornerDomain k :=
      ⟨⟨ha 0, ha 1⟩, fun i => (hb i).1, fun i => (hb i).2⟩
    refine ⟨(a, b), hx, Prod.ext ?_ ht.symm⟩
    have h (i : Fin (2 + (k + 1))) :
        (cornerPoint hd (a, b)).1 (cornerIndex hd i) = p.1 (cornerIndex hd i) := by
      induction i using Fin.addCases
      · rw [cornerPoint_dust]
      · rw [cornerPoint_cube]
    ext i
    by_cases hi : k + 3 ≤ i.val
    · rw [cornerPoint_pad hd _ _ hi, hz i hi]
    · exact h ⟨i.val, by omega⟩

theorem below_cornerMeasure_zero (hd : k + 3 ≤ d) : Below par (cornerMeasure hd) 0 := by
  obtain ⟨a, ha, b, hb, hab⟩ := fourCornerDust_nontrivial
  have hz : (0 : Fin (k + 1) → ℝ) ∈ Icc 0 1 := ⟨le_rfl, fun _ => zero_le_one⟩
  refine ⟨_, cornerPoint_mem_support hd (x := (a, 0)) ⟨ha, hz⟩,
    _, cornerPoint_mem_support hd (x := (b, 0)) ⟨hb, hz⟩, ?_⟩
  rw [gauge_cornerPoint]
  exact dist_pos.mpr fun h => hab (congrArg Prod.fst (cornerPoint_injective hd h))

/-- This also bounds the distortion from the product metric. -/
def cornerRadiusBound (k : ℕ) : ℝ := Real.sqrt (k + 2) * 4

theorem cornerRadiusBound_pos (k : ℕ) : 0 < cornerRadiusBound k := by
  unfold cornerRadiusBound
  positivity

theorem below_cornerMeasure_lt (hd : k + 3 ≤ d) {r : ℝ} (hr : Below par (cornerMeasure hd) r) :
    r < cornerRadiusBound k := by
  obtain ⟨p, hp, q, hq, h⟩ := hr
  rw [support_cornerMeasure] at hp hq
  obtain ⟨x, hx, rfl⟩ := hp
  obtain ⟨y, hy, rfl⟩ := hq
  rw [gauge_cornerPoint] at h
  exact h.trans_le ((cornerPoint_dist_le hd x y).trans
    (mul_le_mul_of_nonneg_left (cornerDomain_dist_le hx hy) (Real.sqrt_nonneg _)))

theorem cornerMeasure_ball (hd : k + 3 ≤ d) (x : CornerSource k) (r : ℝ) :
    cornerMeasure hd (ball par (cornerPoint hd x) r) =
      cornerProduct k (cornerPoint hd ⁻¹' Metric.ball (cornerPoint hd x) r) := by
  have hm : MeasurableSet (ball par (cornerPoint hd x) r) := by
    unfold ball par gauge
    exact measurableSet_lt (by fun_prop) measurable_const
  rw [cornerMeasure, Measure.map_apply (continuous_cornerPoint hd).measurable hm]
  congr 1
  ext y
  change gauge (par (cornerPoint hd x) (cornerPoint hd y)) < r ↔
    dist (cornerPoint hd y) (cornerPoint hd x) < r
  rw [gauge_cornerPoint, dist_comm]

theorem cornerMeasure_ball_le (hd : k + 3 ≤ d) (x : CornerSource k) {r : ℝ} (hr : 0 < r) :
    cornerMeasure hd (ball par (cornerPoint hd x) r) ≤
      ENNReal.ofReal (4 * 2 ^ (k + 1) * r ^ (k + 2)) := by
  rw [cornerMeasure_ball]
  refine le_trans (measure_mono ?_) (cornerProduct_ball_le x hr)
  intro y hy
  exact (dist_le_cornerPoint_dist hd y x).trans_lt hy

theorem le_cornerMeasure_ball (hd : k + 3 ≤ d) {x : CornerSource k} (hx : x ∈ cornerDomain k)
    {r : ℝ} (hr : 0 < r) (hR : r ≤ cornerRadiusBound k) :
    ENNReal.ofReal (r ^ (k + 2) / (16 * cornerRadiusBound k ^ (k + 2))) ≤
      cornerMeasure hd (ball par (cornerPoint hd x) r) := by
  have hL := cornerRadiusBound_pos k
  have ht := div_pos hr hL
  have ht1 := (div_le_one hL).2 hR
  have heq : r ^ (k + 2) / (16 * cornerRadiusBound k ^ (k + 2)) =
      (r / cornerRadiusBound k) ^ (k + 2) / 16 := by
    rw [div_pow]
    field_simp
  rw [cornerMeasure_ball, heq]
  refine (le_cornerProduct_ball hx ht ht1).trans (measure_mono ?_)
  intro y hy
  have hs : Real.sqrt (k + 2) ≤ cornerRadiusBound k := by
    unfold cornerRadiusBound
    linarith [Real.sqrt_nonneg (k + 2)]
  apply (cornerPoint_dist_le hd y x).trans_lt
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right hs dist_nonneg)
  rw [mul_comm]
  exact (lt_div_iff₀ hL).mp hy

def cornerADRConstant (k : ℕ) : ℝ :=
  max (16 * cornerRadiusBound k ^ (k + 2)) (4 * 2 ^ (k + 1))

theorem cornerMeasure_adr (hd : k + 3 ≤ d) :
    ADR par (k + 2) (cornerADRConstant k) (cornerMeasure hd) := by
  have hL := cornerRadiusBound_pos k
  refine ⟨inferInstance, below_cornerMeasure_zero hd, ?_, ?_⟩
  · unfold cornerADRConstant
    positivity
  intro p hp r hr hR
  rw [support_cornerMeasure] at hp
  obtain ⟨x, hx, rfl⟩ := hp
  have he : r ^ ((k : ℝ) + 2) = r ^ (k + 2) := by
    simpa using Real.rpow_natCast r (k + 2)
  rw [he]
  constructor
  · refine le_trans ?_ (le_cornerMeasure_ball hd hx hr (below_cornerMeasure_lt hd hR).le)
    apply ENNReal.ofReal_le_ofReal
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (le_max_left _ _)
  · refine (cornerMeasure_ball_le hd x hr).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem exists_cornerMeasure_adr (hd : k + 3 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ADR par (k + 2) C (cornerMeasure hd) ∧
      IsCompact (cornerMeasure hd).support ∧
      (cornerMeasure hd).support = cornerPoint hd '' cornerDomain k :=
  ⟨cornerADRConstant k, (cornerMeasure_adr hd).positive, cornerMeasure_adr hd,
    isCompact_support_cornerMeasure hd, support_cornerMeasure hd⟩

end Parabolic
