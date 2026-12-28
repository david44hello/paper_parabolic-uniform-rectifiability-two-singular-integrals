-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeatKernelBounds
public import Parabolic.Restrict
public import Parabolic.Sharp

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

/-! ## Uniform heat maximal estimates

The bound in `Inputs.HLYY11i` can depend on the measure. We obtain
uniformity by assembling a sequence of separated restrictions into a
single finite measure. The scalar argument precedes the coordinate
estimates and the pullback along the first spatial block. -/

variable {d N : ℕ} {s A B C M : ℝ} {μ : Measure (Point d)} {δ : Diff d}

theorem forwardHeat_standard (h : GroupKernelBounds d s (forwardHeat s) B) (i : Fin (d+d)) :
    Inputs.StandardKernel (groupDiff d) s B (fun z => forwardHeat s z i) := by
  refine ⟨(PiLp.continuous_apply 2 _ i).measurable.comp (measurable_forwardHeat s),?_⟩
  intro x y z hxy hnear
  obtain ⟨h₁,h₂,h₃⟩ := h x y z hxy hnear
  exact ⟨(PiLp.norm_apply_le _ i).trans h₁, (PiLp.norm_apply_le (_ - _) i).trans h₂,
    (PiLp.norm_apply_le (_ - _) i).trans h₃⟩

namespace ForwardMax
variable {K : Point d → ℝ} {f : Point d → ℝ} {r : ℝ}

/-- Restrict both sides of a maximal estimate by extending the input by zero. -/
theorem restrict (h : MaxBound δ μ K M) {S : Set (Point d)} (hS : MeasurableSet S) :
    MaxBound δ (μ.restrict S) K M := by
  intro f hf
  obtain ⟨hc,hm,hu⟩ := h (S.indicator f) ((memLp_indicator_iff_restrict hS.nullMeasurableSet).mpr hf)
  have he (p : Point d) : (fun q => S.indicator f q • K (δ p q)) =
      S.indicator (fun q => f q • K (δ p q)) := by
    funext q
    by_cases h : q ∈ S <;> simp [h]
  have ht : maximal δ (μ.restrict S) K f = maximal δ μ K (S.indicator f) := by
    funext p
    unfold maximal integralOn
    simp_rw [he p, integral_indicator hS, Measure.restrict_comm hS]
  rw [ht]
  refine ⟨?_,hm.restrict S,?_⟩
  · intro a ha
    filter_upwards [ae_restrict_of_ae (hc a ha)] with p hp
    rw [IntegrableOn, he p, integrable_indicator_iff hS, IntegrableOn,
      Measure.restrict_comm hS] at hp
    exact hp
  · rw [eLpNorm_indicator_eq_eLpNorm_restrict hS.nullMeasurableSet] at hu
    exact (eLpNorm_restrict_le _ _ _ _).trans hu

/-- Pull back a maximal estimate, including its full family of tails,
through an arbitrary homogeneous change of variables. -/
theorem pull {F : Point d ≃ₜ Point d} (hr : 0 < r)
    (hF : ∀ p q, δ (F p) (F q) = scale r⁻¹ (δ p q))
    (hK : ∀ a : ℝ, 0 < a → ∀ z, K (scale a z) = (a ^ (-s)) • K z)
    (h : MaxBound δ (ENNReal.ofReal (r^(-s)) • μ.map F) K M) :
    MaxBound δ μ K M := by
  let c := ENNReal.ofReal (r^(-s))
  have hp : 0 < r^(-s) := by positivity
  have hc : c ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have he := F.measurableEmbedding
  intro f hf
  let g := f ∘ F.symm
  have hg : g ∘ F = f := by ext; simp [g]
  have hg' : MemLp g 2 (c • μ.map F) :=
    (Annular.memLp_smul_map_iff he hc ENNReal.ofReal_ne_top).mpr (by rw [hg]; exact hf)
  obtain ⟨hconv,_,hbound⟩ := h g hg'
  have hsct (p : Point d) (a : ℝ) :
      (IntegrableOn (fun y => g y • K (δ (F p) y)) {y | gauge (δ (F p) y) ∈ Ioi a}
        (c • μ.map F) ↔ IntegrableOn (fun y => f y • K (δ p y))
          {y | gauge (δ p y) ∈ Ioi (r*a)} μ) ∧
      integralOn δ (c • μ.map F) K g (Ioi a) (F p) =
        integralOn δ μ K f (Ioi (r*a)) p := by
    have hpre : F ⁻¹' {y | gauge (δ (F p) y) ∈ Ioi a} =
        {y | gauge (δ p y) ∈ Ioi (r*a)} := by
      ext y
      simp only [mem_preimage, mem_ofPred_eq, mem_Ioi, hF, gauge_scale (inv_pos.mpr hr),
        lt_inv_mul_iff₀ hr]
    have hfun : (fun y => g y • K (δ (F p) y)) ∘ F =
        fun y => (r^(-s))⁻¹ • (f y • K (δ p y)) := by
      funext y
      simp only [Function.comp_apply, hF, hK _ (inv_pos.mpr hr), Real.inv_rpow hr.le,
        g, F.symm_apply_apply]
      exact smul_comm _ _ _
    constructor
    · rw [IntegrableOn, Measure.restrict_smul, integrable_smul_measure hc ENNReal.ofReal_ne_top,
        he.restrict_map, he.integrable_map_iff, hpre, hfun, integrable_fun_smul_iff (inv_ne_zero hp.ne')]
      rfl
    · unfold integralOn c
      rw [Measure.restrict_smul, integral_smul_measure, he.restrict_map, hpre, he.integral_map,
        ENNReal.toReal_ofReal hp.le]
      change (r^(-s)) • (∫ y in {y | gauge (δ p y) ∈ Ioi (r*a)},
        ((fun z => g z • K (δ (F p) z)) ∘ F) y ∂μ) = _
      rw [hfun,integral_smul,smul_inv_smul₀ hp.ne']
  have hop : maximal δ (c • μ.map F) K g ∘ F = maximal δ μ K f := by
    funext p
    simp only [Function.comp_apply, maximal, (hsct p _).2]
    apply le_antisymm
    · exact iSup₂_le fun a ha => le_iSup₂_of_le (r*a) (mul_pos hr ha) le_rfl
    · refine iSup₂_le fun a ha => le_iSup₂_of_le (a/r) (div_pos ha hr) ?_
      rw [mul_div_cancel₀ _ hr.ne']
  have hb : eLpNorm (maximal δ μ K f) 2 μ ≤ ENNReal.ofReal M * eLpNorm f 2 μ := by
    rw [eLpNorm_smul_measure_of_ne_zero hc, he.eLpNorm_map_measure, smul_eq_mul,
      Annular.eLpNorm_smul_map he hc,hop,hg,mul_left_comm (ENNReal.ofReal M)] at hbound
    have ha : 0 ≤ (1 / (2:ℝ≥0∞)).toReal := ENNReal.toReal_nonneg
    have hp' := Real.rpow_pos_of_pos hp (1 / (2:ℝ≥0∞)).toReal
    unfold c at hbound
    rw [ENNReal.ofReal_rpow_of_nonneg hp.le ha] at hbound
    exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hp').ne'
      ENNReal.ofReal_ne_top).mp hbound
  refine ⟨?_,(memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr
    (hb.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)),hb⟩
  · intro a ha
    have ht := hconv (a/r) (div_pos ha hr)
    unfold Converges at ht
    rw [Measure.ae_ennreal_smul_measure_iff hc, he.ae_map_iff] at ht
    filter_upwards [ht] with p hp'
    simpa only [mul_div_cancel₀ _ hr.ne'] using (hsct p (a/r)).1.mp hp'

private theorem sq_eLp {X : Type} [MeasurableSpace X] {ν : Measure X}
    {u : X → ℝ≥0∞} (hu : AEStronglyMeasurable u ν) :
    eLpNorm u 2 ν ^ 2 = ∫⁻ p, u p ^ 2 ∂ν := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hu,
    ENNReal.toReal_ofNat, ← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul]
  norm_num

/-- Exhaustion by bounded sets, using Fatou on the truncated maximal functions. -/
theorem exhaust [SigmaFinite μ] (hδ : Homogeneous δ) (hs : 0 < s) (hA : 0 < A) (hB : 0 < B)
    (hg : ∀ p r, 0 < r → μ (ball δ p r) ≤ ENNReal.ofReal (A*r^s))
    (hk : Inputs.StandardKernel δ s B K)
    (h : ∀ R : ℝ, 0 < R → MaxBound δ (μ.restrict (ball δ 0 R)) K M) :
    MaxBound δ μ K M := by
  intro f hf
  have ht (a : ℝ) (ha : 0 < a) := hk.tail_converges hδ hs hA hB hg ha hf
  have hm := aestronglyMeasurable_maximal hδ.continuous.measurable
    hk.1.stronglyMeasurable hf.aestronglyMeasurable ht
  let S := fun n : ℕ => ball δ (0 : Point d) ((n:ℝ)+1)
  have hS (n) : MeasurableSet (S n) :=
    measurableSet_gauge_mem hδ.continuous.measurable measurableSet_Iio _
  have hmono : Monotone S := by
    intro i j hij p hp
    exact (show gauge (δ 0 p) < (i:ℝ)+1 from hp).trans_le
      (add_le_add (Nat.cast_le.mpr hij) le_rfl)
  have he (p : Point d) : ∀ᶠ n in atTop, p ∈ S n := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (gauge (δ 0 p)))]
      with n hn
    exact lt_trans hn (lt_add_one _)
  have hcover : (⋃ n, S n) = univ := eq_univ_of_forall fun p => mem_iUnion.mpr (he p).exists
  let G := fun n => (S n).indicator (maximal δ (μ.restrict (S n)) K f)
  have hn (n : ℕ) := (h (n+1) (by positivity) f (hf.restrict (S n))).2
  have hm' (n) : AEStronglyMeasurable (G n) μ :=
    (aestronglyMeasurable_indicator_iff (hS n)).mpr (hn n).1.aestronglyMeasurable
  let L := ENNReal.ofReal M * eLpNorm f 2 μ
  have hb (n) : (∫⁻ p, (G n p)^2 ∂μ) ≤ L^2 := by
    rw [← sq_eLp (hm' n)]
    unfold G
    rw [eLpNorm_indicator_eq_eLpNorm_restrict (hS n).nullMeasurableSet]
    exact pow_le_pow_left ((hn n).2.trans (mul_le_mul_of_nonneg_left
      (eLpNorm_restrict_le _ _ _ _) zero_le)) 2
  have hu : eLpNorm (maximal δ μ K f) 2 μ ≤ L := by
    apply ennreal_le_of_sq_le_sq
    rw [sq_eLp hm]
    refine le_trans ?_ ((lintegral_liminf_le' (μ := μ) (u := atTop)
      (f := fun n p => (G n p)^2) (fun n => (hm' n).aemeasurable.pow_const 2)).trans
        (liminf_le_of_frequently_le' (Eventually.of_forall hb).frequently))
    refine lintegral_mono_ae ?_
    filter_upwards [ae_integrableOn_all_Ioi ht] with p hp
    let v := maximal δ μ K f p
    have hlim : Tendsto (fun n => min v (G n p)) atTop (𝓝 v) := by
      refine tendsto_order.mpr ⟨?_,fun b hvb => Eventually.of_forall fun n =>
        lt_of_le_of_lt (min_le_left _ _) hvb⟩
      intro b hb
      obtain ⟨a,ha⟩ := lt_iSup_iff.mp hb
      obtain ⟨ha0,hba⟩ := lt_iSup_iff.mp ha
      have ht' : Tendsto (fun n => integralOn δ (μ.restrict (S n)) K f (Ioi a) p)
          atTop (𝓝 (integralOn δ μ K f (Ioi a) p)) := by
        let U := {q | gauge (δ p q) ∈ Ioi a}
        have hi : IntegrableOn (fun q => f q • K (δ p q)) (⋃ n, S n) (μ.restrict U) := by
          rw [hcover,integrableOn_univ]
          exact hp a ha0
        have hlim' := tendsto_setIntegral_of_monotone hS hmono hi
        rw [hcover,setIntegral_univ] at hlim'
        refine hlim'.congr' (Eventually.of_forall fun n => ?_)
        change (∫ q in S n, f q • K (δ p q) ∂μ.restrict U) =
          ∫ q in U, f q • K (δ p q) ∂μ.restrict (S n)
        rw [Measure.restrict_comm (hS n)]
      have hval := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ht'.norm)
      filter_upwards [he p,hval.eventually_const_lt hba] with n hpn hvn
      refine lt_min hb ?_
      unfold G
      rw [indicator_of_mem hpn]
      exact hvn.trans_le (le_iSup₂_of_le a ha0 le_rfl)
    exact (ENNReal.Tendsto.pow (n := 2) hlim).liminf_eq.ge.trans (liminf_le_liminf
      (Eventually.of_forall fun n => pow_le_pow_left (min_le_right _ _) 2))
  exact ⟨ht,(memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr
    (hu.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)),hu⟩

section Blocks

variable {ν : ℕ → Measure (Point d)} {S : ℕ → Set (Point d)}

private theorem sum_sq_bound (u : Point d → ℝ)
    (hm : AEStronglyMeasurable u (Measure.sum ν)) (hf : MemLp f 2 (Measure.sum ν))
    (h : ∀ i, eLpNorm u 2 (ν i) ≤ ENNReal.ofReal M * eLpNorm f 2 (ν i)) :
    eLpNorm u 2 (Measure.sum ν) ≤ ENNReal.ofReal M * eLpNorm f 2 (Measure.sum ν) := by
  apply ennreal_le_of_sq_le_sq
  rw [eLpNorm_two_sq_eq_lintegral hm, mul_pow, eLpNorm_two_sq_eq_lintegral hf.aestronglyMeasurable,
    lintegral_sum_measure,lintegral_sum_measure,← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun i => ?_
  have hle := Measure.le_sum ν i
  rw [← eLpNorm_two_sq_eq_lintegral (hm.mono_measure hle),
    ← eLpNorm_two_sq_eq_lintegral (hf.mono_measure hle).aestronglyMeasurable, ← mul_pow]
  exact pow_le_pow_left (h i) 2

/-- A kernel supported at distances less than one acts independently
on the separated pieces. -/
private theorem op_sum [IsFiniteMeasure (Measure.sum ν)] (hδ : Homogeneous δ)
    (hS : ∀ i, MeasurableSet (S i)) (hν : ∀ i, ∀ᵐ p ∂ν i, p ∈ S i)
    (he : ∀ i, (Measure.sum ν).restrict (S i) = ν i)
    (hsep : ∀ i j : ℕ, i ≠ j → ∀ p ∈ S i, ∀ q ∈ S j, 1 ≤ gauge (δ p q))
    (hk : Measurable K) (hz : ∀ z, 1 ≤ gauge z → K z = 0)
    (hb : ∀ i, OpBound δ (ν i) K M) :
    OpBound δ (Measure.sum ν) K M := by
  intro f hf
  let σ := Measure.sum ν
  let H := fun p q => K (δ p q) * f q
  have hfm (i) := hf.mono_measure (Measure.le_sum ν i)
  have hrow (i) (p) (hp : p ∈ S i) : H p =ᵐ[σ] (S i).indicator (H p) := by
    refine Measure.ae_sum_iff.mpr ?_
    intro j
    filter_upwards [hν j] with q hq
    by_cases ht : q ∈ S i
    · exact (indicator_of_mem ht _).symm
    have hij : i ≠ j := by rintro rfl; contradiction
    rw [indicator_of_notMem ht]
    exact mul_eq_zero.mpr (.inl (hz _ (hsep i j hij p hp q hq)))
  have hc (i) : ∀ᵐ p ∂ν i, Integrable (H p) σ := by
    filter_upwards [hν i, (hb i f (hfm i)).1] with p hp hi
    refine (integrable_congr (hrow i p hp)).mpr ((integrable_indicator_iff (hS i)).mpr ?_)
    rw [IntegrableOn,he]
    exact hi
  let u := fun p => ∫ q, H p q ∂σ
  have hm : AEStronglyMeasurable (Function.uncurry H) (σ.prod σ) :=
    (hk.comp hδ.continuous.measurable).aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd
  have hu : AEStronglyMeasurable u σ := hm.integral_prod_right'
  have hn : eLpNorm u 2 σ ≤ ENNReal.ofReal M * eLpNorm f 2 σ := by
    refine sum_sq_bound u hu hf (fun i => ?_)
    have heq : u =ᵐ[ν i] fun p => ∫ q, H p q ∂ν i := by
      filter_upwards [hν i] with p hp
      change (∫ q, H p q ∂σ) = _
      rw [integral_congr_ae (hrow i p hp), integral_indicator (hS i)]
      unfold σ
      rw [he]
    rw [eLpNorm_congr_ae heq]
    exact (hb i f (hfm i)).2.2
  exact ⟨Measure.ae_sum_iff.mpr hc,(memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr
    (hn.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)),hn⟩

private theorem bounded_op [IsFiniteMeasure μ] (hδ : Homogeneous δ) (hk : Measurable K)
    (hb : ∀ z, ‖K z‖ ≤ B) :
    OpBound δ μ K (B * μ.real univ) := by
  intro f hf
  have aux (F : Point d → ℝ) (hm : Measurable F) (h : ∀ x, ‖F x‖ ≤ B) :
      Integrable F μ ∧ (∫ p, |F p| ∂μ) ≤ B * μ.real univ := by
    have hi := (MemLp.of_bound (p := 1) (μ := μ) hm.aestronglyMeasurable B
      (Eventually.of_forall h)).integrable le_rfl
    refine ⟨hi, (integral_mono hi.abs (integrable_const B) (fun x => h x)).trans_eq ?_⟩
    rw [integral_const,smul_eq_mul,mul_comm]
  have hm := hk.comp hδ.continuous.measurable
  exact schur_of_integral hm
    (Eventually.of_forall fun p => aux _ (hm.comp measurable_prodMk_left) fun _ => hb _)
    (Eventually.of_forall fun p => aux _ (hm.comp measurable_prodMk_right) fun _ => hb _) hf

/-- The part of an annulus beyond distance one has a common Schur bound. -/
private theorem annular_sum [IsFiniteMeasure (Measure.sum ν)] (hδ : Homogeneous δ)
    (hzero : ∀ z, δ z 0 = z)
    (hs : 0 < s) (hB : 0 < B) (hM : 0 < M) (hk : Inputs.StandardKernel δ s B K)
    (hS : ∀ i, MeasurableSet (S i)) (hν : ∀ i, ∀ᵐ p ∂ν i, p ∈ S i)
    (he : ∀ i, (Measure.sum ν).restrict (S i) = ν i)
    (hsep : ∀ i j : ℕ, i ≠ j → ∀ p ∈ S i, ∀ q ∈ S j, 1 ≤ gauge (δ p q))
    (hb : ∀ i, Annular δ (ν i) K M) :
    Annular δ (Measure.sum ν) K (M + B * (Measure.sum ν).real univ) := by
  apply (annular_iff_opBound_sharpCut hδ.continuous.measurable).mpr
  intro a b ha hab
  let H := sharpCut K a (min b 1)
  have hk' := measurable_sharpCut hk.1 a (min b 1)
  have hn : OpBound δ (Measure.sum ν) H M := by
    refine op_sum hδ hS hν he hsep hk' ?_ (fun i => ?_)
    · intro z hz
      unfold H sharpCut
      exact ite_eq_right (fun h => (h.2.trans_le (min_le_right _ _)).not_ge hz)
    · by_cases h : a < min b 1
      · exact (annular_iff_opBound_sharpCut hδ.continuous.measurable).mp (hb i) _ _ ha h
      · have hz : sharpCut K a (min b 1) = 0 := by
          ext z
          exact ite_eq_right fun hz => h (hz.1.trans hz.2)
        unfold H
        rw [hz]
        exact OpBound.zero
  have hf : OpBound δ (Measure.sum ν) (sharpCut K a b - H) (B * (Measure.sum ν).real univ) := by
    refine bounded_op hδ ((measurable_sharpCut hk.1 a b).sub hk') ?_
    intro z
    simp only [Pi.sub_apply,H,sharpCut,mem_Ioo,lt_min_iff]
    by_cases hz : gauge z < 1
    · simp [hz,hB.le]
    have h1 := le_of_not_gt hz
    have hp : 0 < gauge z := zero_lt_one.trans_le h1
    have hbound : ‖K z‖ ≤ B := by
      have hright := hzero z
      have hsize := (hk.2 z 0 z (by rwa [hright])
        (by rw [hδ.diag,gauge_zero,hright]; positivity)).1
      rw [hright] at hsize
      exact hsize.trans (mul_le_of_le_one_right hB.le
        (Real.rpow_le_one_of_one_le_of_nonpos h1 (neg_nonpos.mpr hs.le)))
    simp only [hz,and_false,ite_false,sub_zero]
    split
    · exact hbound
    · exact (norm_zero.trans_le hB.le)
  simpa only [add_sub_cancel] using hn.add hf hM.le
    (mul_nonneg hB.le measureReal_nonneg)

end Blocks

section Glue
variable {ν : ℕ → Measure (Point d)} {S : ℕ → Set (Point d)}

/-- A set meeting only the ith piece sees precisely that summand. -/
private theorem sum_single (hν : ∀ i, ∀ᵐ p ∂ν i, p ∈ S i) (U : Set (Point d)) (i : ℕ)
    (hu : ∀ j, j ≠ i → ∀ p ∈ S j, p ∉ U) :
    Measure.sum ν U = ν i U := by
  rw [Measure.sum_apply_of_countable]
  refine tsum_eq_single i ?_
  intro j hj
  by_contra h
  obtain ⟨p,hp,hpj⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae h (ae_restrict_of_ae (hν j))
  exact hu j hj p hpj hp

private theorem sum_restrict (hδ : Homogeneous δ)
    (hν : ∀ i, ∀ᵐ p ∂ν i, p ∈ S i)
    (hsep : ∀ i j : ℕ, i ≠ j → ∀ p ∈ S i, ∀ q ∈ S j, 1 ≤ gauge (δ p q)) (i : ℕ) :
    (Measure.sum ν).restrict (S i) = ν i := by
  ext U hU
  rw [Measure.restrict_apply hU]
  refine (sum_single hν _ i ?_).trans ?_
  · intro j hj p hp h
    have hlt := hsep j i hj p hp p h.2
    rw [hδ.diag, gauge_zero] at hlt
    exact zero_lt_one.not_ge hlt
  · rw [← Measure.restrict_apply hU,Measure.restrict_eq_self_of_ae_mem (hν i)]

/-- Small balls see at most one piece. For the remaining radii the
finite total mass supplies a growth constant. -/
private theorem sum_growth [IsFiniteMeasure (Measure.sum ν)] (hm : Inputs.MetricData δ N)
    (hs : 0 < s) (hA : 0 < A) (hν : ∀ i, ∀ᵐ p ∂ν i, p ∈ S i)
    (hsep : ∀ i j : ℕ, i ≠ j → ∀ p ∈ S i, ∀ q ∈ S j, 1 ≤ gauge (δ p q))
    (hg : ∀ i p r, 0 < r → ν i (ball δ p r) ≤ ENNReal.ofReal (A*r^s)) :
    ∃ D : ℝ, 0 < D ∧ ∀ p r, 0 < r → Measure.sum ν (ball δ p r) ≤ ENNReal.ofReal (D*r^s) := by
  let σ := Measure.sum ν
  let D := max A (σ.real univ * 2^s)
  refine ⟨D,hA.trans_le (le_max_left _ _),?_⟩
  intro p r hr
  by_cases hr' : 2*r ≤ 1
  · by_cases h : ∃ i, ν i (ball δ p r) ≠ 0
    · obtain ⟨i,hi⟩ := h
      obtain ⟨q,hq,hqi⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae hi
        (ae_restrict_of_ae (hν i))
      have hsub (j) (hj : j ≠ i) (z) (hz : z ∈ S j) : z ∉ ball δ p r := by
        intro hz'
        have hdist := (hsep j i hj z hz q hqi).trans (hm.triangle z p q)
        rw [hm.symm z p] at hdist
        change gauge (δ p z) < r at hz'
        change gauge (δ p q) < r at hq
        linarith
      rw [sum_single hν _ i hsub]
      exact (hg i p r hr).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
    · have hz (i) : ν i (ball δ p r) = 0 := by_contra fun hn => h ⟨i,hn⟩
      simp [Measure.sum_apply_of_countable,hz]
  · refine (measure_mono (subset_univ _)).trans ?_
    change σ univ ≤ _
    have he : ENNReal.ofReal (σ.real univ) = σ univ :=
      ENNReal.ofReal_toReal (measure_ne_top σ _)
    refine he.ge.trans (ENNReal.ofReal_le_ofReal ?_)
    calc
      _ ≤ σ.real univ * (2*r)^s := le_mul_of_one_le_right measureReal_nonneg
        (Real.one_le_rpow (le_of_not_ge hr') hs.le)
      _ = σ.real univ * 2^s * r^s := by rw [Real.mul_rpow zero_le_two hr.le,mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

/-- Invoke the qualitative corollary only once for the whole sum, then
restrict its single constant to each piece. -/
private theorem glue [IsFiniteMeasure (Measure.sum ν)] (hδ : Homogeneous δ)
    (hzero : ∀ z, δ z 0 = z) (hm : Inputs.MetricData δ N) (hh : Inputs.HLYY11i δ)
    (hs : 0 < s) (hA : 0 < A) (hB : 0 < B) (hM : 0 < M)
    (hk : Inputs.StandardKernel δ s B K)
    (hS : ∀ i, MeasurableSet (S i)) (hν : ∀ i, ∀ᵐ p ∂ν i, p ∈ S i)
    (hsep : ∀ i j : ℕ, i ≠ j → ∀ p ∈ S i, ∀ q ∈ S j, 1 ≤ gauge (δ p q))
    (hg : ∀ i p r, 0 < r → ν i (ball δ p r) ≤ ENNReal.ofReal (A*r^s))
    (hb : ∀ i, Annular δ (ν i) K M) :
    ∃ L : ℝ, 0 < L ∧ ∀ i, MaxBound δ (ν i) K L := by
  have he := sum_restrict hδ hν hsep
  obtain ⟨D,hD,hgrowth⟩ := sum_growth hm hs hA hν hsep hg
  have han := annular_sum hδ hzero hs hB hM hk hS hν he hsep hb
  let σ := Measure.sum ν
  have hpos : 0 < M + B * σ.real univ := add_pos_of_pos_of_nonneg hM
    (mul_nonneg hB.le measureReal_nonneg)
  obtain ⟨T,hT,hpair⟩ := han.associated_operator hpos
  obtain ⟨L,hL,hl⟩ := hh N hm s D B _ hs hD hB hpos σ (by infer_instance)
    (hδ.null_singletons hs hgrowth) hgrowth K hk T hT hpair
  have hmax : MaxBound δ σ K L := by
    intro f hf
    have ht (a) (ha : 0 < a) := hk.tail_converges hδ hs hD hB hgrowth ha hf
    have hm' := aestronglyMeasurable_maximal hδ.continuous.measurable
      hk.1.stronglyMeasurable hf.aestronglyMeasurable ht
    have hbound := hl f hf ht hm'
    exact ⟨ht,(memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr (hbound.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)),hbound⟩
  refine ⟨L,hL,fun i => ?_⟩
  rw [← he i]
  exact restrict hmax (hS i)

end Glue

/-- A bound uniform in the ADR measure on just one fixed ball already
gives the same global bound: vary the normalization, then exhaust. -/
private theorem of_local (hδ : Homogeneous δ) (hzero : ∀ z, δ z 0 = z)
    (hneg : ∀ z, δ 0 z = -z) (hs : 0 < s) (hA : 0 < A) (hB : 0 < B)
    (hg : ∀ ν, ADR δ s C ν → ∀ x r, 0 < r →
      ν (ball δ x r) ≤ ENNReal.ofReal (A*r^s))
    (hk : Inputs.StandardKernel δ s B K)
    (hK : ∀ a : ℝ, 0 < a → ∀ z, K (scale a z) = (a ^ (-s)) • K z)
    {z : Point d} {t L : ℝ} (ht : 0 < t)
    (h : ∀ ν, ADR δ s C ν → Annular δ ν K M →
      MaxBound δ (ν.restrict (ball δ z t)) K L)
    (hμ : ADR δ s C μ) (ha : Annular δ μ K M) : MaxBound δ μ K L := by
  have := hμ.sigmaFinite
  refine exhaust hδ hs hA hB (hg μ hμ) hk ?_
  intro R hR
  let u := R / t
  have hu : 0 < u := div_pos hR ht
  let p := -(scale u z)
  let F := hδ.normalizeHomeomorph (hδ.invertibleTranslations hzero hneg) p hu
  have he : MeasurableEmbedding (normalizeMap δ p u) := F.measurableEmbedding
  have hz : normalizeMap δ p u 0 = z := by
    rw [normalizeMap,hneg,show -p = scale u z from neg_neg _,scale_inv_scale hu]
  have hpre : normalizeMap δ p u ⁻¹' ball δ z t = ball δ 0 R := by
    have h' := hδ.preimage_ball_normalizeMap hu p 0 t
    rw [hz,show u*t = R from div_mul_cancel₀ _ ht.ne'] at h'
    exact h'
  have hmax := h _ (hμ.normalize hδ p hu) (ha.rescale hδ hu p he hK)
  unfold normalizeMeasure at hmax
  rw [Measure.restrict_smul, he.restrict_map, hpre] at hmax
  refine pull (F := F) hu ?_ hK hmax
  intro x y
  change δ (normalizeMap δ p u x) (normalizeMap δ p u y) = _
  rw [normalizeMap,normalizeMap,hδ.dilate,hδ.translate]

/-- Uniformization of the qualitative maximal theorem for homogeneous
scalar kernels. If no uniform bound exists, place one offending restriction
at each of a sequence of separated centers. The radii give summable mass.
Applying the qualitative theorem to the resulting single measure bounds
all these restrictions simultaneously. -/
theorem scalar_uniform (hδ : Homogeneous δ)
    (hzero : ∀ z, δ z 0 = z) (hneg : ∀ z, δ 0 z = -z)
    (hm : Inputs.MetricData δ N) (hh : Inputs.HLYY11i δ)
    (z : ℕ → Point d) (hz : ∀ i j, i ≠ j → 4 ≤ gauge (δ (z i) (z j)))
    (hs : 0 < s) (hC : 0 < C) (hB : 0 < B) (hM : 0 < M)
    (hk : Inputs.StandardKernel δ s B K)
    (hK : ∀ a : ℝ, 0 < a → ∀ x, K (scale a x) = (a ^ (-s)) • K x) :
    ∃ L : ℝ, 0 < L ∧ ∀ μ, ADR δ s C μ → Annular δ μ K M → MaxBound δ μ K L := by
  obtain ⟨A,hA,hg⟩ := hδ.growth_all hm.symm hm.triangle hs.le hC
  let t := fun n : ℕ => ((1/2 : ℝ)^n)^(1/s)
  have ht (n) : 0 < t n := by unfold t; positivity
  have hle (n) : t n ≤ 1 :=
    Real.rpow_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) (by positivity)
  have hpow (n) : (t n)^s = (1/2 : ℝ)^n := by
    unfold t
    rw [← Real.rpow_mul (by positivity),div_mul_cancel₀ _ hs.ne',Real.rpow_one]
  let S := fun n => ball δ (z n) (t n)
  have hS (n) : MeasurableSet (S n) :=
    measurableSet_gauge_mem hδ.continuous.measurable measurableSet_Iio _
  have hsep : ∀ i j : ℕ, i ≠ j → ∀ p ∈ S i, ∀ q ∈ S j, 1 ≤ gauge (δ p q) := by
    intro i j hij p hp q hq
    change gauge (δ (z i) p) < t i at hp
    change gauge (δ (z j) q) < t j at hq
    rw [hm.symm] at hq
    linarith only [hp,hq,hle i,hle j,hz i j hij,hm.triangle (z i) p (z j),
      hm.triangle p q (z j)]
  by_contra hn
  have bad (n : ℕ) : ∃ μ, ADR δ s C μ ∧ Annular δ μ K M ∧
      ¬ MaxBound δ (μ.restrict (S n)) K ((n:ℝ)+1) := by
    by_contra! h
    apply hn
    refine ⟨(n:ℝ)+1, by positivity, fun μ hμ ha => ?_⟩
    exact of_local hδ hzero hneg hs hA hB hg hk hK (z := z n) (ht n) h hμ ha
  choose σ hσ ha hbad using bad
  let ν := fun n => (σ n).restrict (S n)
  have hmass (n) : ν n univ ≤ ENNReal.ofReal (A * (1/2 : ℝ)^n) := by
    unfold ν
    rw [Measure.restrict_apply_univ, ← hpow]
    exact hg _ (hσ n) _ _ (ht n)
  have hfin : IsFiniteMeasure (Measure.sum ν) := by
    constructor
    rw [Measure.sum_apply_of_countable]
    refine (tsum_le_tsum hmass).trans_lt ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      (summable_geometric_two.mul_left A)]
    exact ENNReal.ofReal_lt_top
  have hsupp (n) : ∀ᵐ p ∂ν n, p ∈ S n := ae_restrict_mem (hS n)
  have hg' (n : ℕ) (p) (r) (hr : 0 < r) :
      ν n (ball δ p r) ≤ ENNReal.ofReal (A*r^s) :=
    (Measure.restrict_le_self _).trans (hg _ (hσ n) p r hr)
  obtain ⟨L,hL,hmax⟩ := glue hδ hzero hm hh hs hA hB hM hk hS hsupp hsep hg'
    (fun n => (ha n).restrict (hS n))
  obtain ⟨n,hn'⟩ := exists_nat_gt L
  exact hbad n ((hmax n).mono (hn'.le.trans (le_add_of_nonneg_right zero_le_one)))

/-- Widely separated centers on the time axis of the group. -/
theorem group_centers (n : ℕ) :
    ∃ z : ℕ → Point (n+n), ∀ i j, i ≠ j → 4 ≤ gauge (groupDiff n (z i) (z j)) := by
  let z := fun i : ℕ => ((0 : Space (n+n)), 4*(i:ℝ))
  refine ⟨z,?_⟩
  intro i j hij
  have hgap : 4 ≤ |4*(i:ℝ) - 4*(j:ℝ)| := by
    rcases lt_or_gt_of_ne hij with h|h
    · have h' : (i:ℝ)+1 ≤ j := by exact_mod_cast h
      linarith [neg_le_abs (4*(i:ℝ) - 4*(j:ℝ))]
    · have h' : (j:ℝ)+1 ≤ i := by exact_mod_cast h
      linarith [le_abs_self (4*(i:ℝ) - 4*(j:ℝ))]
  apply le_of_sq_le_sq _ (gauge_nonneg _)
  refine le_trans ?_ (four_mul_abs_snd_le_gauge_sq _)
  simp only [z,groupDiff,inner_zero_right,zero_div,sub_zero]
  linarith

/-- Uniform vector estimate on the group from the scalar estimates
for its homogeneous coordinates. -/
theorem group_uniform (hh : Inputs.HLYY11i (groupDiff d)) (hd : 0 < d)
    (hs : 0 < s) (hC : 0 < C) (hB : 0 < B) (hM : 0 < M)
    {H : Point (d+d) → Space (d+d)} (hmeas : Measurable H)
    (hstd : ∀ i, Inputs.StandardKernel (groupDiff d) s B (fun z => H z i))
    (hscale : ∀ a : ℝ, 0 < a → ∀ z, H (scale a z) = a^(-s) • H z) :
    ∃ L : ℝ, 0 < L ∧ ∀ ν : Measure (Point (d+d)), ADR (groupDiff d) s C ν →
      Annular (groupDiff d) ν H M → MaxBound (groupDiff d) ν H L := by
  obtain ⟨N,hm⟩ := group_metricData d
  obtain ⟨z,hz⟩ := group_centers d
  have hzero (p : Point (d+d)) : groupDiff d p 0 = p := by
    have hrot : rotate (0 : Space (d+d)) = 0 := by simpa using rotate_smul (n := d) 0 0
    apply Prod.ext <;> simp [groupDiff,hrot]
  have hneg (p : Point (d+d)) : groupDiff d 0 p = -p := by
    apply Prod.ext <;> simp [groupDiff]
  have hcoord (i : Fin (d+d)) (a : ℝ) (ha : 0 < a) (p : Point (d+d)) :
      H (scale a p) i = a^(-s) • H p i := by rw [hscale a ha, PiLp.smul_apply]
  choose L hL hu using fun i => scalar_uniform (group_homogeneous d) hzero hneg hm hh z hz
    hs hC hB hM (hstd i) (hcoord i)
  have hpos : 0 < 1 + ∑ i, L i := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun i _ => (hL i).le)
  refine ⟨((d+d:ℕ):ℝ) * (1 + ∑ i, L i),by positivity,?_⟩
  intro ν hν hann
  have := hν.sigmaFinite
  refine MaxBound.of_coord (group_homogeneous d).continuous.measurable hmeas ?_
  intro i
  exact (hu i ν hν (hann.coord i)).mono ((Finset.single_le_sum (f := L)
    (fun j _ => (hL j).le) (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one))

end ForwardMax

/-- Uniform maximal estimate for the forward heat kernel. The bound is
chosen before the measure and depends only on the fixed numerical data. -/
theorem forwardHeat_maximal (hh : Inputs.HLYY11i (groupDiff d)) (hd : 0 < d)
    (hs : 0 < s) (hC : 0 < C) (hM : 0 < M) :
    ∃ L : ℝ, 0 < L ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      Annular par μ (forwardHeat s) M → MaxBound par μ (forwardHeat s) L := by
  obtain ⟨B,hB,hK⟩ := forwardHeat_group_bounds d s
  obtain ⟨L,hL,hu⟩ := ForwardMax.group_uniform hh hd hs hC hB hM
    (measurable_forwardHeat s) (forwardHeat_standard hK) (fun _ ha => forwardHeat_scale s ha)
  refine ⟨L,hL,?_⟩
  intro μ hμ h
  have h' : Annular (groupDiff d) (lifted μ) (forwardHeat s) M := by
    rw [lifted,subgroup,annular_map_linearChart_iff (L := firstBlock d) subgroup_diff,
      forwardHeat_comp_linearChart,annular_linearIsometry_comp_iff]
    exact h
  exact MaxBound.forwardHeat_of_map_linearChart (L := firstBlock d) (hu _ hμ.lifted h')
    subgroup_diff

/-- Uniform version of evenHeat_maximal with the same order of quantifiers
as the forward estimate. -/
theorem evenHeat_maximal_uniform (hh : Inputs.HLYY11i (groupDiff d)) (hd : 0 < d)
    (hs : 0 < s) (hC : 0 < C) (hM : 0 < M) :
    ∃ L : ℝ, 0 < L ∧ ∀ μ : Measure (Point d), ADR par s C μ →
      Annular par μ (evenHeat s) M → MaxBound par μ (evenHeat s) L := by
  obtain ⟨B,hB,hK⟩ := evenHeat_group_bounds d s
  obtain ⟨L,hL,hu⟩ := ForwardMax.group_uniform hh hd hs hC hB hM
    (measurable_evenHeat s) (evenHeat_standard hK) (fun _ ha => evenHeat_scale s ha)
  refine ⟨L,hL,?_⟩
  intro μ hμ h
  have h' : Annular (groupDiff d) (lifted μ) (evenHeat s) M := by
    rw [lifted,subgroup,annular_map_linearChart_iff (L := firstBlock d) subgroup_diff,
      evenHeat_comp_linearChart,annular_linearIsometry_comp_iff]
    exact h
  exact MaxBound.evenHeat_of_map_linearChart (L := firstBlock d) (hu _ hμ.lifted h')
    subgroup_diff

/-- Qualitative maximal upgrade on the first spatial block. -/
theorem forwardHeat_maximal_of_annular (hh : Inputs.HLYY11i (groupDiff d)) (hd : 0 < d)
    (hs : 0 < s) (hM : 0 < M) (hμ : ADR par s C μ) (h : Annular par μ (forwardHeat s) M) :
    ∃ L : ℝ, 0 < L ∧ MaxBound par μ (forwardHeat s) L := by
  obtain ⟨L,hL,hu⟩ := forwardHeat_maximal hh hd hs hμ.positive hM
  exact ⟨L,hL,hu μ hμ h⟩

end Parabolic
