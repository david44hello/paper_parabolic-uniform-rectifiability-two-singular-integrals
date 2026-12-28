-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.VectorMax
public import Parabolic.Symmetrize
public import Parabolic.ScalarTest

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ : Measure (Point d)} {s M N : ℝ}

private theorem ae_finite_of_memLp_two {g : Point d → ℝ≥0∞} (hg : MemLp g 2 μ) :
    ∀ᵐ p ∂μ, g p ≠ ∞ := by
  have hfin := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top
    two_ne_zero ENNReal.ofNat_ne_top hg.eLpNorm_lt_top
  have hi : (∫⁻ p, g p ^ (2 : ℕ) ∂μ) < ∞ := by
    simpa [ENNReal.rpow_two] using hfin
  filter_upwards [ae_lt_top' (hg.aemeasurable.pow_const (2 : ℕ)) hi.ne] with p hp
  intro he
  simp [he] at hp

/-- Remove a Borel null set before choosing a bounded level. The pointwise
predicate P itself need not be measurable. -/
private theorem compact_level_of_ae [μ.Regular] {A : Set (Point d)}
    (hm : MeasurableSet A) (hp : 0 < μ A) (hf : μ A ≠ ∞)
    {g : Point d → ℝ} (hg : Measurable g) {P : Point d → Prop} (hP : ∀ᵐ p ∂μ, P p) :
    ∃ N : ℝ, 0 < N ∧ ∃ K : Set (Point d), IsCompact K ∧ K ⊆ A ∧ 0 < μ K ∧
      ∀ p ∈ K, P p ∧ g p ≤ N := by
  obtain ⟨Z, hZ, hmZ, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  let S (n : ℕ) := (A \ Z) ∩ {p | g p ≤ (n : ℝ)}
  have hpos : ∃ n, 0 < μ (S n) := by
    by_contra! h
    have hu : μ (⋃ n, S n) = 0 := measure_iUnion_null fun n => nonpos_iff_eq_zero.mp (h n)
    refine hp.ne' (measure_mono_null ?_ (measure_union_null hz hu))
    intro p hpa
    by_cases hzp : p ∈ Z
    · exact Or.inl hzp
    obtain ⟨n, hn⟩ := exists_nat_gt (g p)
    exact Or.inr (mem_iUnion.mpr ⟨n, ⟨hpa, hzp⟩, hn.le⟩)
  obtain ⟨n, hn⟩ := hpos
  have hs : MeasurableSet (S n) := (hm.diff hmZ).inter (measurableSet_le hg measurable_const)
  have hsub : S n ⊆ A := fun _ hx => hx.1.1
  obtain ⟨K, hK, hkc, hkp⟩ := hs.exists_lt_isCompact_of_ne_top
    (ne_top_of_le_ne_top hf (measure_mono hsub)) hn
  refine ⟨(n : ℝ) + 1, by positivity, K, hkc, hK.trans hsub, hkp, ?_⟩
  intro p hpk
  obtain ⟨⟨_, hpz⟩, hpn⟩ := hK hpk
  exact ⟨by_contra fun h => hpz (hZ h), le_trans hpn (le_add_of_nonneg_right zero_le_one)⟩

/-- One finite-measure indicator supplies integrability for every real cut
and one measurable majorant for all of the corresponding tail norms. -/
theorem MaxBound.indicator_tails {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Point d → F} (hmax : MaxBound par μ H M)
    {B : Set (Point d)} (hB : MeasurableSet B) (hfin : μ B ≠ ∞) :
    ∃ g : Point d → ℝ, Measurable g ∧ ∀ᵐ p ∂μ, ∀ a : ℝ, 0 < a →
      IntegrableOn (fun q => H (par p q)) ({q | a < gauge (par p q)} ∩ B) μ ∧
      ‖∫ q in {q | a < gauge (par p q)} ∩ B, H (par p q) ∂μ‖ ≤ g p := by
  let f := B.indicator (fun _ => (1 : ℝ))
  have hf : MemLp f 2 μ := memLp_indicator_const 2 hB.nullMeasurableSet 1 (Or.inr hfin)
  obtain ⟨hc, hm, _⟩ := hmax f hf
  let T := maximal par μ H f
  have hmT : AEMeasurable T μ := hm.aemeasurable
  refine ⟨fun p => (hmT.mk T p).toReal, hmT.measurable_mk.ennreal_toReal, ?_⟩
  filter_upwards [ae_integrableOn_all_Ioi hc, ae_finite_of_memLp_two hm, hmT.ae_eq_mk]
    with p hi hp he
  intro a ha
  have hfun : (fun q => f q • H (par p q)) = B.indicator (fun q => H (par p q)) := by
    funext q
    by_cases hq : q ∈ B <;> simp [f, hq]
  constructor
  · have h := hi a ha
    rw [IntegrableOn, hfun, integrable_indicator_iff hB, IntegrableOn,
      Measure.restrict_restrict hB, inter_comm] at h
    exact h
  · have hle : ENNReal.ofReal ‖integralOn par μ H f (Ioi a) p‖ ≤ T p :=
      le_iSup_of_le a (le_iSup_of_le ha le_rfl)
    have h := ENNReal.toReal_mono hp hle
    rw [ENNReal.toReal_ofReal (norm_nonneg _), integralOn, hfun, setIntegral_indicator hB] at h
    exact h.trans_eq (congrArg ENNReal.toReal he)

/-- Select a compact positive-mass set of support centers in the quarter
ball on which the single unit-ball test controls all positive cuts. -/
theorem MaxBound.exists_compact_tails {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Point d → F} (hmax : MaxBound par μ H M) (hμ : μ.Regular) (h0 : 0 ∈ μ.support) :
    ∃ N : ℝ, 0 < N ∧ ∃ K : Set (Point d), IsCompact K ∧
      K ⊆ μ.support ∩ ball par 0 (1 / 4) ∧ 0 < μ K ∧
      ∀ p ∈ K, ∀ a : ℝ, 0 < a →
        IntegrableOn (fun q => H (par p q)) ({q | a < gauge (par p q)} ∩ ball par 0 1) μ ∧
        ‖∫ q in {q | a < gauge (par p q)} ∩ ball par 0 1, H (par p q) ∂μ‖ ≤ N := by
  have : μ.Regular := hμ
  have hfin : μ (ball par 0 1) ≠ ∞ :=
    ne_top_of_le_ne_top (isCompact_closedBall (0 : Point d) (1 + 1 ^ 2)).measure_lt_top.ne
      (measure_mono (ball_subset_metric_closedBall 0 zero_le_one))
  have hsub : ball par (0 : Point d) (1 / 4) ⊆ ball par 0 1 := by
    intro p hp
    exact (show gauge (par 0 p) < 1 / 4 from hp).trans (by norm_num)
  have ho : IsOpen (ball par (0 : Point d) (1 / 4)) :=
    isOpen_Iio.preimage (continuous_gauge.comp (continuous_const.sub continuous_id))
  have hpos : 0 < μ (ball par 0 (1 / 4)) := by
    apply (Measure.mem_support_iff_forall _).mp h0
    exact ho.mem_nhds (by norm_num [ball, par])
  obtain ⟨g, hg, htail⟩ := hmax.indicator_tails (measurable_ball _ _) hfin
  have hs : ∀ᵐ p ∂μ, p ∈ μ.support := Measure.support_mem_ae
  obtain ⟨N, hN, K, hK, hKA, hmass, hgood⟩ := compact_level_of_ae ho.measurableSet hpos
    (ne_top_of_le_ne_top hfin (measure_mono hsub)) hg (hs.and htail)
  refine ⟨N, hN, K, hK, fun p hp => ⟨(hgood p hp).1.1, hKA hp⟩, hmass, ?_⟩
  intro p hp a ha
  obtain ⟨⟨_, ht⟩, hle⟩ := hgood p hp
  exact ⟨(ht a ha).1, (ht a ha).2.trans hle⟩

/-- Subtraction of strict tails retains the entire outer sphere. For these
centers and radii the annulus is contained in the unit test ball. -/
theorem ioc_bound_of_unit_tails {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Point d → F} {p : Point d} (hp : p ∈ ball par 0 (1 / 4))
    (ht : ∀ a : ℝ, 0 < a →
      IntegrableOn (fun q => H (par p q)) ({q | a < gauge (par p q)} ∩ ball par 0 1) μ ∧
      ‖∫ q in {q | a < gauge (par p q)} ∩ ball par 0 1, H (par p q) ∂μ‖ ≤ N)
    {a b : ℝ} (ha : 0 < a) (hb : b ≤ 1 / 2) :
    IntegrableOn (fun q => H (par p q)) {q | gauge (par p q) ∈ Ioc a b} μ ∧
      ‖∫ q in {q | gauge (par p q) ∈ Ioc a b}, H (par p q) ∂μ‖ ≤ 2 * N := by
  let S (t : ℝ) := {q | t < gauge (par p q)} ∩ ball par 0 1
  have hu : {q | gauge (par p q) ∈ Ioc a b} ⊆ S a := by
    intro q hq
    have h₁ : gauge (par 0 p) < 1 / 4 := hp
    have h₂ : gauge (par p q) ≤ b := hq.2
    exact ⟨hq.1, (par_triangle 0 p q).trans_lt (by linarith only [h₁, h₂, hb])⟩
  obtain ⟨hi, hle⟩ := ht a ha
  refine ⟨hi.mono_set hu, ?_⟩
  by_cases hab : a < b
  · have he : {q | gauge (par p q) ∈ Ioc a b} = S a \ S b := by
      ext q
      constructor
      · intro hq
        exact ⟨hu hq, fun h => not_lt.mpr hq.2 h.1⟩
      · rintro ⟨⟨hq, hqB⟩, hn⟩
        exact ⟨hq, le_of_not_gt fun h => hn ⟨h, hqB⟩⟩
    have hm : MeasurableSet (S b) :=
      (measurableSet_lt measurable_const (measurable_radius p)).inter (measurable_ball _ _)
    have hsub : S b ⊆ S a := fun q hq => ⟨hab.trans hq.1, hq.2⟩
    rw [he, setIntegral_sdiff hm hi hsub, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add hle (ht b (ha.trans hab)).2)
  · have hN : 0 ≤ N := (norm_nonneg _).trans hle
    rw [Ioc_eq_empty hab]
    simpa using (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hN)

/-- A single compact set of positive measure works simultaneously for all
unit-ball lower cuts and all small half-open annuli of the even heat kernel. -/
theorem evenHeat_good_set (hμ : μ.Regular) (h0 : 0 ∈ μ.support)
    (hmax : MaxBound par μ (evenHeat s) M) :
    ∃ N : ℝ, 0 < N ∧ ∃ K : Set (Point d), IsCompact K ∧
      K ⊆ μ.support ∩ ball par 0 (1 / 4) ∧ 0 < μ K ∧ ∀ p ∈ K,
        (∀ a : ℝ, 0 < a →
          IntegrableOn (fun q => evenHeat s (par p q))
            ({q | a < gauge (par p q)} ∩ ball par 0 1) μ ∧
          ‖∫ q in {q | a < gauge (par p q)} ∩ ball par 0 1, evenHeat s (par p q) ∂μ‖ ≤ N) ∧
        ∀ a b : ℝ, 0 < a → b ≤ 1 / 2 →
          IntegrableOn (fun q => evenHeat s (par p q)) {q | gauge (par p q) ∈ Ioc a b} μ ∧
          ‖∫ q in {q | gauge (par p q) ∈ Ioc a b}, evenHeat s (par p q) ∂μ‖ ≤ 2 * N := by
  obtain ⟨N, hN, K, hK, hsub, hpos, ht⟩ := hmax.exists_compact_tails hμ h0
  refine ⟨N, hN, K, hK, hsub, hpos, ?_⟩
  intro p hp
  exact ⟨ht p hp, fun _ _ ha hb => ioc_bound_of_unit_tails (hsub hp).2 (ht p hp) ha hb⟩

end Parabolic
