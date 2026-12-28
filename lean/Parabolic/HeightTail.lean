-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.WeightedGrowth

@[expose] public section
open MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ : Measure (Point d)} {v : Point d → ℝ} {s G δ T : ℝ}

namespace HeightTail

variable {r D α : ℝ}

def shell (d : ℕ) (r : ℝ) : Set (Point d) :=
  {p | r ≤ gauge p ∧ gauge p < 2*r}

theorem shell_meas (d : ℕ) (r : ℝ) : MeasurableSet (shell d r) :=
  (measurableSet_le measurable_const measurable_gauge).inter
    (measurableSet_lt measurable_gauge measurable_const)

theorem shell_subset (d : ℕ) (r : ℝ) : shell d r ⊆ ball par 0 (2*r) := by
  intro p hp
  change gauge (par 0 p) < 2*r
  rw [par, zero_sub, gauge_neg]
  exact hp.2

theorem shell_cover (d : ℕ) (hT : 0 < T) :
    (ball par 0 T)ᶜ ⊆ ⋃ n : ℕ, shell d ((2:ℝ)^n*T) := by
  intro p hp
  have hl : T ≤ gauge p := by
    change ¬ gauge (par 0 p) < T at hp
    rwa [par, zero_sub, gauge_neg, not_lt] at hp
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near ((one_le_div hT).mpr hl)
    (by norm_num : (1:ℝ) < 2)
  rw [pow_succ, div_lt_iff₀ hT] at hn'
  exact mem_iUnion.mpr ⟨n,(le_div_iff₀ hT).mp hn,by linarith⟩

/-- A ball growth exponent s + 2 + α gives a weighted shell bound of
order r^α. Neither the height nor its weighted version needs to be measurable. -/
theorem shell_le (hs : 0 < s) (hr : 0 < r)
    (hL : (∫⁻ p in ball par 0 (2*r), ENNReal.ofReal |v p| ∂μ) ≤
      ENNReal.ofReal (D * (2*r)^(s+2+α))) :
    (∫⁻ p in shell d r, ENNReal.ofReal (|v p| * gauge p ^ (-s-2)) ∂μ) ≤
      ENNReal.ofReal (D * 2^(s+2+α) * r^α) := by
  calc
    _ ≤ ∫⁻ p in shell d r, ENNReal.ofReal (r^(-s-2)) * ENNReal.ofReal |v p| ∂μ := by
      refine setLIntegral_mono' (shell_meas d r) fun p hp => ?_
      rw [← ENNReal.ofReal_mul (by positivity), mul_comm _ |v p|]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hr hp.1 (by linarith)) (abs_nonneg _))
    _ ≤ ENNReal.ofReal (r^(-s-2)) * ENNReal.ofReal (D * (2*r)^(s+2+α)) := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_of_nonneg_left ((lintegral_mono_set (shell_subset d r)).trans hL) zero_le
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity), Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hr.le]
      have hpow : r^(-s-2) * r^(s+2+α) = r^α := by
        rw [← Real.rpow_add hr, show -s-2+(s+2+α) = α by ring]
      rw [← hpow]
      exact congrArg ENNReal.ofReal (by ring)

/-- Geometric factor in the dyadic tail estimate. -/
def factor (s α : ℝ) : ℝ := 2^(s+2+α) * (1 - (2:ℝ)^α)⁻¹

theorem factor_pos (s : ℝ) (hα : α < 0) : 0 < factor s α := by
  have h : 0 < 1 - (2:ℝ)^α :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hα)
  unfold factor
  positivity

/-- Sum shells with inner radii 2^n T. The closed lower endpoints
include the sphere at radius T. -/
theorem tail_le (hs : 0 < s) (hD : 0 < D) (hα : α < 0)
    (hL : ∀ r : ℝ, 1 ≤ r → (∫⁻ p in ball par 0 r, ENNReal.ofReal |v p| ∂μ) ≤
      ENNReal.ofReal (D * r^(s+2+α))) (hT : 1 ≤ T) :
    (∫⁻ p in (ball par 0 T)ᶜ, ENNReal.ofReal (|v p| * gauge p ^ (-s-2)) ∂μ) ≤
      ENNReal.ofReal (D * factor s α * T^α) := by
  let U := fun n : ℕ => shell d ((2:ℝ)^n*T)
  let M := D * 2^(s+2+α) * T^α
  have ht := zero_lt_one.trans_le hT
  have hM : 0 < M := by unfold M; positivity
  have hq : (2:ℝ)^α < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) hα
  have hsum : ∑' n : ℕ, ENNReal.ofReal (M * ((2:ℝ)^α)^n) =
      ENNReal.ofReal (D * factor s α * T^α) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
      ((summable_geometric_of_lt_one (by positivity) hq).mul_left M),
      tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hq]
    unfold M factor
    exact congrArg ENNReal.ofReal (by ring)
  refine (lintegral_mono_set (shell_cover d ht)).trans ?_
  rw [← hsum]
  refine (lintegral_iUnion_le U _).trans (tsum_le_tsum fun n => ?_)
  have hr : 1 ≤ (2:ℝ)^n*T := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by norm_num)) hT
  refine (shell_le hs (zero_lt_one.trans_le hr) (hL _ (by linarith))).trans_eq ?_
  rw [Real.mul_rpow (by positivity : 0 ≤ (2:ℝ)^n) ht.le,
    ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2), mul_comm (n:ℝ),
    Real.rpow_mul_natCast (by norm_num)]
  unfold M
  exact congrArg ENNReal.ofReal (by ring)

/-- The pointwise height estimate and volume growth control every ball
of radius at least one, including those past the cutoff. -/
theorem coarse_growth (hδ : 0 < δ)
    (hμ : ∀ r : ℝ, 0 < r → μ (ball par 0 r) ≤ ENNReal.ofReal (G * r^s))
    (hv : ∀ p, |v p| ≤ (1 + gauge p)/δ) (hr : 1 ≤ r) :
    (∫⁻ p in ball par 0 r, ENNReal.ofReal |v p| ∂μ) ≤
      ENNReal.ofReal (2 * G * δ⁻¹ * r^(s+1)) := by
  have hr' := zero_lt_one.trans_le hr
  calc
    _ ≤ ∫⁻ _p in ball par (0 : Point d) r, ENNReal.ofReal (2*r/δ) ∂μ := by
      refine setLIntegral_mono' (measurableSet_annulus (I := Iio r) measurableSet_Iio 0) ?_
      intro p hp
      have hp' : gauge p < r := by
        change gauge (par 0 p) < r at hp
        rwa [par,zero_sub,gauge_neg] at hp
      exact ENNReal.ofReal_le_ofReal ((hv p).trans
        (div_le_div_of_nonneg_right (by linarith) hδ.le))
    _ ≤ ENNReal.ofReal (2*r/δ) * ENNReal.ofReal (G * r^s) := by
      rw [setLIntegral_const]
      exact mul_le_mul_of_nonneg_left (hμ r hr') zero_le
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_add hr', Real.rpow_one]
      exact congrArg ENNReal.ofReal (by ring)

/-- Lose a quarter power on the controlled radii. On larger balls the
factor δ⁻¹ is absorbed by the square root of the radius. -/
theorem uniform_growth (hG : 0 < G) (hδ : 0 < δ)
    (hμ : ∀ r : ℝ, 0 < r → μ (ball par 0 r) ≤ ENNReal.ofReal (G * r^s))
    (hv : ∀ p, |v p| ≤ (1 + gauge p)/δ)
    (hg : ∀ r : ℝ, 1 ≤ r → r ≤ (δ⁻¹)^2 →
      (∫⁻ p in ball par 0 r, ENNReal.ofReal |v p| ∂μ) ≤ ENNReal.ofReal (G * r^(s+1+1/4)))
    (hr : 1 ≤ r) :
    (∫⁻ p in ball par 0 r, ENNReal.ofReal |v p| ∂μ) ≤
      ENNReal.ofReal (2 * G * r^(s+2+(-1/2))) := by
  have hr' := zero_lt_one.trans_le hr
  rcases le_total r ((δ⁻¹)^2) with h | h
  · refine (hg r hr h).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le hr (by linarith))
      (by positivity) (by positivity)
  · have hsq : δ⁻¹ ≤ r^((1:ℝ)/2) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le h
    refine (coarse_growth hδ hμ hv hr).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [show s+2+(-1/2) = (1:ℝ)/2 + (s+1) by ring, Real.rpow_add hr' (1/2) (s+1),
      ← mul_assoc (2*G) (r^((1:ℝ)/2))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)

end HeightTail

/-- Uniform normalized height tail. The constant is independent of the
measure, height, normalization parameter and starting radius. -/
theorem height_tail (hs : 0 < s) (hG : 0 < G) :
    ∃ A : ℝ, 0 < A ∧ ∀ μ : Measure (Point d),
      (∀ r : ℝ, 0 < r → μ (ball par 0 r) ≤ ENNReal.ofReal (G * r^s)) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ v : Point d → ℝ,
      (∀ p, |v p| ≤ (1 + gauge p)/δ) →
      (∀ r : ℝ, 1 ≤ r → r ≤ (δ⁻¹)^2 →
        (∫⁻ p in ball par 0 r, ENNReal.ofReal |v p| ∂μ) ≤ ENNReal.ofReal (G * r^(s+1+1/4))) →
      ∀ T : ℝ, 2 ≤ T →
        (∫⁻ p in (ball par 0 T)ᶜ, ENNReal.ofReal (|v p| * gauge p ^ (-s-2)) ∂μ) ≤
          ENNReal.ofReal (A * T^(-(1:ℝ)/2)) := by
  have ha : (-(1:ℝ)/2) < 0 := by norm_num
  refine ⟨2 * G * HeightTail.factor s (-1/2),
    mul_pos (by positivity) (HeightTail.factor_pos s ha),?_⟩
  intro μ hμ δ hδ _ v hv hg T hT
  exact HeightTail.tail_le hs (by positivity : 0 < 2*G) ha
    (fun _ hr => HeightTail.uniform_growth hG hδ hμ hv hg hr) (by linarith)
/-- The two-term form of (propTail). Use the original growth estimate
on the measure restricted to the cutoff ball and estimate the entire
exterior of that ball by the pointwise height bound. -/
theorem height_tail_sharp (hs : 0 < s) (hG : 0 < G) :
    ∃ A : ℝ, 0 < A ∧ ∀ μ : Measure (Point d),
      (∀ r : ℝ, 0 < r → μ (ball par 0 r) ≤ ENNReal.ofReal (G * r^s)) →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 → ∀ v : Point d → ℝ,
      (∀ p, |v p| ≤ (1 + gauge p)/δ) →
      (∀ r : ℝ, 1 ≤ r → r ≤ (δ⁻¹)^2 →
        (∫⁻ p in ball par 0 r, ENNReal.ofReal |v p| ∂μ) ≤ ENNReal.ofReal (G * r^(s+1+1/4))) →
      ∀ T : ℝ, 2 ≤ T →
        (∫⁻ p in (ball par 0 T)ᶜ, ENNReal.ofReal (|v p| * gauge p ^ (-s-2)) ∂μ) ≤
          ENNReal.ofReal (A * (T^(-(3:ℝ)/4) + δ)) := by
  let A₁ := G * HeightTail.factor s (-3/4)
  let A₂ := 2 * G * HeightTail.factor s (-1)
  have h₁ : 0 < A₁ := mul_pos hG (HeightTail.factor_pos s (by norm_num))
  have h₂ : 0 < A₂ := mul_pos (by positivity) (HeightTail.factor_pos s (by norm_num))
  refine ⟨max A₁ A₂, lt_max_of_lt_left h₁,?_⟩
  intro μ hμ δ hδ hδ' v hv hg T hT
  let R := (δ⁻¹)^2
  let U := ball par (0 : Point d) R
  let V := (ball par (0 : Point d) T)ᶜ
  let f := fun p => ENNReal.ofReal (|v p| * gauge p ^ (-s-2))
  have hR : 1 ≤ R := one_le_pow₀ ((one_le_inv₀ hδ).mpr hδ')
  have hU : MeasurableSet U := measurableSet_annulus (I := Iio R) measurableSet_Iio 0
  have hV : MeasurableSet V :=
    (measurableSet_annulus (I := Iio T) measurableSet_Iio 0).compl
  have hg' (r : ℝ) (hr : 1 ≤ r) :
      (∫⁻ p in ball par 0 r, ENNReal.ofReal |v p| ∂μ.restrict U) ≤
        ENNReal.ofReal (G * r^(s+2+(-3/4))) := by
    have hm : MeasurableSet (ball par (0 : Point d) r) :=
      measurableSet_annulus (I := Iio r) measurableSet_Iio 0
    rw [show s+2+(-3/4) = s+1+1/4 by ring, Measure.restrict_restrict hm]
    rcases le_total r R with h | h
    · exact (lintegral_mono_set inter_subset_left).trans (hg r hr h)
    · refine (lintegral_mono_set inter_subset_right).trans ((hg R hR le_rfl).trans ?_)
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (zero_le_one.trans hR) h (by positivity)) hG.le)
  have hnear : (∫⁻ p in V ∩ U, f p ∂μ) ≤ ENNReal.ofReal (A₁ * T^(-(3:ℝ)/4)) := by
    rw [← Measure.restrict_restrict hV]
    exact HeightTail.tail_le hs hG (by norm_num : (-(3:ℝ)/4) < 0) hg' (by linarith)
  have hfar : (∫⁻ p in Uᶜ, f p ∂μ) ≤ ENNReal.ofReal (A₂ * δ) := by
    have hL (r : ℝ) (hr : 1 ≤ r) :
        (∫⁻ p in ball par 0 r, ENNReal.ofReal |v p| ∂μ) ≤
          ENNReal.ofReal (2 * G * δ⁻¹ * r^(s+2+(-1))) := by
      rw [show s+2+(-1) = s+1 by ring]
      exact HeightTail.coarse_growth hδ hμ hv hr
    refine (HeightTail.tail_le hs (by positivity : 0 < 2*G*δ⁻¹)
      (by norm_num : (-1:ℝ) < 0) hL hR).trans_eq ?_
    unfold A₂ R
    rw [Real.rpow_neg_one, ← inv_pow, inv_inv]
    congr 1
    field_simp
  change (∫⁻ p in V, f p ∂μ) ≤ _
  rw [← lintegral_inter_add_sdiff f V hU]
  refine (add_le_add hnear ((lintegral_mono_set
    (show V \ U ⊆ Uᶜ from fun _ hp => hp.2)).trans hfar)).trans ?_
  have ht : 0 < T := by linarith
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), mul_add]
  exact ENNReal.ofReal_le_ofReal (add_le_add
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ.le))

end Parabolic
