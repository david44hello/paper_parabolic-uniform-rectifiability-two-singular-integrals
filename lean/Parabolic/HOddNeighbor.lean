-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Zeta
public import Parabolic.Recenter
public import Parabolic.Net
public import Parabolic.Testing
public import Parabolic.HOddDimension

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Classical
noncomputable section
namespace Parabolic.Odd.Heis

variable {n : ℕ} {μ : Measure (Point (n+n))} {U V p : Point (n+n)} {s C G A r R : ℝ}

private theorem neighbor_prev_radius (i : ℤ) : dyadicRadius (i - 1) = 2 * dyadicRadius i := by
  rw [dyadicRadius, dyadicRadius, show -(i - 1) = -i + 1 by omega,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm]

private theorem neighbor_bump_radius (i : ℤ) : dyadicRadius (i - 3) = 8 * dyadicRadius i := by
  rw [dyadicRadius, dyadicRadius, show -(i - 3) = -i + 3 by omega,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
  norm_num

/-- The difference of two nearby normalized tents has zero mean and is a
centered bump at eight times the smaller scale. -/
theorem zeta_neighbor_bump {f g : Point (n+n) → ℝ} (hs : 0 < s) (hC : 0 < C)
    (hr : 0 < r) (hne : gauge ((groupDiff n) U V) ≤ 6 * r)
    (hfin : μ (closedBall (groupDiff n) U (2 * (8 * r))) < ∞)
    (hf : ZetaBounds (groupDiff n) μ U r s C f) (hg : ZetaBounds (groupDiff n) μ V (2 * r) s C g) :
    CenteredBump (groupDiff n) μ U (8 * r) (16 * C * r ^ (-s)) (fun x => f x - g x) := by
  have hsub : Function.support (fun x => f x - g x) ⊆ closedBall (groupDiff n) U (2 * (8 * r)) := by
    intro x hx
    change gauge ((groupDiff n) U x) ≤ 2 * (8 * r)
    by_cases hfx : f x = 0
    · have hgx : g x ≠ 0 := fun hz => hx (by simp [hfx, hz])
      have hv : gauge ((groupDiff n) V x) ≤ 2 * (2 * r) := hg.support hgx
      linarith [(group_triangle n) U V x]
    · have hu : gauge ((groupDiff n) U x) ≤ 2 * r := hf.support hfx
      linarith
  have hpow : C * (2 * r) ^ (-s) ≤ C * r ^ (-s) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hr (by linarith)
      (neg_nonpos.mpr hs.le)) hC.le
  have hdiv : C * (2 * r) ^ (-s) / (2 * r) ≤ C * r ^ (-s) / r :=
    div_le_div₀ (by positivity) hpow hr (by linarith)
  refine ⟨by positivity, by positivity, hf.measurable.sub hg.measurable,
    (measure_mono hsub).trans_lt hfin, ?_, ?_, ?_, fun _ hx => hsub hx⟩
  · have hi := Integrable.of_integral_ne_zero (hf.integral.trans_ne one_ne_zero)
    have hj := Integrable.of_integral_ne_zero (hg.integral.trans_ne one_ne_zero)
    rw [integral_sub hi hj, hf.integral, hg.integral, sub_self]
  · intro x
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (hf.nonneg x), abs_of_nonneg (hg.nonneg x)]
    linarith [hf.size x, hg.size x, show 0 ≤ C * r ^ (-s) by positivity]
  · intro x y
    rw [sub_sub_sub_comm]
    refine (abs_sub _ _).trans ((add_le_add (hf.lip x y) (hg.lip x y)).trans ?_)
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right hdiv (gauge_nonneg _))).trans_eq ?_
    ring

/-- Combine the neighbors of one center. No hypothesis on the functions
multiplying zero coefficients is needed. -/
private theorem centered_row {ι : Type*} (K : Finset ι) (m : ι → ℝ) (f : ι → Point (n+n) → ℝ)
    (hr : 0 < r) (hA : 0 ≤ A) (hfin : μ (closedBall (groupDiff n) U (2 * r)) < ∞)
    (h : ∀ i ∈ K, m i ≠ 0 → CenteredBump (groupDiff n) μ U r A (f i)) :
    CenteredBump (groupDiff n) μ U r (A * ∑ i ∈ K, |m i|) (fun x => ∑ i ∈ K, m i * f i x) := by
  let L := K.filter fun i => m i ≠ 0
  have hb (i) (hi : i ∈ L) : CenteredBump (groupDiff n) μ U r A (f i) :=
    h i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
  have hz (i) (hi : i ∈ K) (ho : i ∉ L) : m i = 0 :=
    by_contra fun hne => ho (Finset.mem_filter.mpr ⟨hi, hne⟩)
  have he : (fun x => ∑ i ∈ K, m i * f i x) = fun x => ∑ i ∈ L, m i * f i x := by
    funext x
    exact (Finset.sum_subset (Finset.filter_subset _ _) fun i hi ho =>
      by rw [hz i hi ho, zero_mul]).symm
  have ha : ∑ i ∈ L, |m i| = ∑ i ∈ K, |m i| :=
    Finset.sum_subset (Finset.filter_subset _ _) fun i hi ho => by rw [hz i hi ho, abs_zero]
  rw [he, ← ha]
  have hsub : Function.support (fun x => ∑ i ∈ L, m i * f i x) ⊆ closedBall (groupDiff n) U (2 * r) := by
    intro x hx
    by_contra hout
    refine hx (Finset.sum_eq_zero fun i hi => ?_)
    have hf : f i x = 0 := Function.notMem_support.mp fun hn => hout ((hb i hi).radius x hn)
    rw [hf, mul_zero]
  refine ⟨hr, by positivity, ?_, (measure_mono hsub).trans_lt hfin, ?_, ?_, ?_,
    fun _ hx => hsub hx⟩
  · exact Finset.measurable_fun_sum L (f := fun i x => m i * f i x)
      (fun i hi => (hb i hi).measurable.const_mul _)
  · have hi (i) (hi : i ∈ L) : Integrable (fun x => m i * f i x) μ :=
      (hb i hi).integrable.const_mul _
    rw [integral_finsetSum L hi]
    exact Finset.sum_eq_zero fun i hi => by
      rw [integral_const_mul, (hb i hi).centered, mul_zero]
  · intro x
    rw [mul_comm A, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left ((hb i hi).size x) (abs_nonneg _)
  · intro x y
    rw [← Finset.sum_sub_distrib, mul_comm A, mul_div_assoc, mul_assoc, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left ((hb i hi).lip x y) (abs_nonneg _)

variable {N : ℕ} {I : Finset ℤ} {J : ℤ → Finset (Point (n+n))}
  {m : ℤ → Point (n+n) → Point (n+n) → ℝ}

/-- Sum all transfers out of one center before applying the square estimate. -/
def neighborRow (μ : Measure (Point (n+n))) (J : ℤ → Finset (Point (n+n)))
    (m : ℤ → Point (n+n) → Point (n+n) → ℝ) (i : ℤ) (U x : Point (n+n)) : ℝ :=
  ∑ V ∈ J (i - 1), m i U V * (normalizedZeta (groupDiff n) μ U (dyadicRadius i) x -
    normalizedZeta (groupDiff n) μ V (dyadicRadius (i - 1)) x)

private def neighborSize (s C : ℝ) (J : ℤ → Finset (Point (n+n)))
    (m : ℤ → Point (n+n) → Point (n+n) → ℝ) (i : ℤ) (U : Point (n+n)) : ℝ :=
  16 * C * dyadicRadius i ^ (-s) * ∑ V ∈ J (i - 1), |m i U V|

private theorem neighbor_level (hs : 0 < s) (hμ : ADR (groupDiff n) s C μ)
    (hG : 0 < G) (hg : ∀ p ∈ μ.support, ∀ R : ℝ, 0 < R →
      μ (ball (groupDiff n) p R) ≤ ENNReal.ofReal (G * R ^ s))
    (i : ℤ) (hd : Below (groupDiff n) μ (2 * dyadicRadius i))
    (hJ : ∀ U ∈ J i, U ∈ μ.support)
    (ha : ∀ U ∈ J i, ∀ V ∈ J (i - 1), m i U V ≠ 0 →
      V ∈ μ.support ∧ gauge ((groupDiff n) U V) ≤ 6 * dyadicRadius i)
    (hov : ∀ x, ((J i).filter fun U => gauge ((groupDiff n) x U) ≤ 16 * dyadicRadius i).card ≤ N) :
    CenteredBumpLevel (groupDiff n) μ s (G * 3 ^ s) N (i - 3) (J i)
      (neighborSize s C J m i) (neighborRow μ J m i) := by
  have hr := dyadic_pos i
  have h8 : 0 < 8 * dyadicRadius i := by positivity
  have hm (U) (hU : U ∈ J i) := zeta_closedBall_mass hg (hJ U hU) h8
  have hb (U) (hU : U ∈ J i) :
      CenteredBump (groupDiff n) μ U (8 * dyadicRadius i) (neighborSize s C J m i U)
        (neighborRow μ J m i U) := by
    have hf := (hm U hU).trans_lt ENNReal.ofReal_lt_top
    have hz := hμ.normalizedZeta_bounds (group_homogeneous n) (group_triangle n) gauge_groupDiff_comm
      hg (hJ U hU) hr (hd.mono (by linarith))
    unfold neighborRow neighborSize
    rw [neighbor_prev_radius]
    refine centered_row (J (i - 1)) (m i U)
      (fun V x => normalizedZeta (groupDiff n) μ U (dyadicRadius i) x -
        normalizedZeta (groupDiff n) μ V (2 * dyadicRadius i) x)
      h8 (mul_nonneg (mul_nonneg (by norm_num) hμ.positive.le)
        (Real.rpow_nonneg hr.le _)) hf ?_
    intro V hV hn
    obtain ⟨hv, hne⟩ := ha U hU V hV hn
    exact zeta_neighbor_bump hs hμ.positive hr hne hf hz
      (hμ.normalizedZeta_bounds (group_homogeneous n) (group_triangle n) gauge_groupDiff_comm
        hg hv (by positivity) hd)
  constructor
  · intro U hU
    change CenteredBump (groupDiff n) μ U (dyadicRadius (i - 3)) _ _
    rw [neighbor_bump_radius]
    exact hb U hU
  · intro U hU
    change μ.real _ ≤ G * 3 ^ s * dyadicRadius (i - 3) ^ s
    rw [neighbor_bump_radius]
    have hsub : Function.support (neighborRow μ J m i U) ⊆
        closedBall (groupDiff n) U (2 * (8 * dyadicRadius i)) := fun x hx => (hb U hU).radius x hx
    exact ENNReal.toReal_le_of_le_ofReal (by positivity)
      ((measure_mono hsub).trans (hm U hU))
  · intro x
    refine (Finset.card_le_card ?_).trans (hov x)
    intro U hU
    obtain ⟨hU, hx⟩ := Finset.mem_filter.mp hU
    refine Finset.mem_filter.mpr ⟨hU, ?_⟩
    rw [gauge_groupDiff_comm]
    linarith only [(hb U hU).radius x hx]

/-- Relabel the finite family by the actual bump scales before using
the dyadic square estimate, then restrict by Cauchy–Schwarz. -/
private theorem shifted_bump_l1 {K W V : ℝ} {S : Set (Point (n+n))}
    {a : ℤ → Point (n+n) → ℝ} {g : ℤ → Point (n+n) → Point (n+n) → ℝ}
    (hG : 0 ≤ G) (hK : 0 ≤ K) (hV : 0 < V)
    (hS : μ S ≤ ENNReal.ofReal (G * V))
    (h : ∀ i ∈ I, CenteredBumpLevel (groupDiff n) μ s K N (i - 3) (J i) (a i) (g i))
    (he : (∑ i ∈ I, ∑ U ∈ J i, dyadicRadius (i - 3) ^ s * (a i U) ^ 2) ≤ W * V) :
    (∫ x in S, |∑ i ∈ I, ∑ U ∈ J i, g i U x| ∂μ) ≤
      Real.sqrt (16 * (N : ℝ) * K * W * G) * V := by
  have hi : Set.InjOn (fun i : ℤ => i - 3) (↑I : Set ℤ) := by
    intro i _ j _ heq
    change i - 3 = j - 3 at heq
    omega
  have hshift (j) (hj : j ∈ I.image (fun i => i - 3)) :
      CenteredBumpLevel (groupDiff n) μ s K N j (J (j + 3)) (a (j + 3)) (g (j + 3)) := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    simpa only [sub_add_cancel] using h i hi
  have hsq := CenteredBumpLevel.sum_sq_le (J := fun j => J (j + 3))
    (a := fun j => a (j + 3)) (g := fun j => g (j + 3)) hK hshift
  simp only [Finset.sum_image hi, sub_add_cancel] at hsq
  have hmem : MemLp (fun x => ∑ i ∈ I, ∑ U ∈ J i, g i U x) 2 μ := by
    apply memLp_finsetSum
    intro i hi
    apply memLp_finsetSum
    intro U hU
    have hb := (h i hi).bump U hU
    apply (memLp_two_iff_integrable_sq hb.measurable.aestronglyMeasurable).mpr
    simpa only [sq] using hb.integrable_mul hb
  refine recenter_local_l1_of_l2 hG hV hS hmem (hsq.trans ?_)
  rw [mul_assoc (16 * (N : ℝ) * K)]
  exact mul_le_mul_of_nonneg_left he (by positivity)

private theorem neighbor_energy (s C : ℝ) (I : Finset ℤ) (J : ℤ → Finset (Point (n+n)))
    (m : ℤ → Point (n+n) → Point (n+n) → ℝ) :
    (∑ i ∈ I, ∑ U ∈ J i, dyadicRadius (i - 3) ^ s * (neighborSize s C J m i U) ^ 2) =
      8 ^ s * (16 * C) ^ 2 *
        ∑ i ∈ I, ∑ U ∈ J i, dyadicRadius i ^ (-s) * (∑ V ∈ J (i - 1), |m i U V|) ^ 2 := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  have hr := dyadic_pos i
  have hp := Real.rpow_pos_of_pos hr s
  rw [neighborSize, neighbor_bump_radius, Real.mul_rpow (by norm_num) hr.le,
    Real.rpow_neg hr.le]
  field_simp

/-- Uniform local L¹ bound for transfers between adjacent dyadic scales.
Only neighbors participating in nonzero transfers must be support points. -/
theorem neighbor_l1 (n : ℕ) (hs : 0 < s) (hC : 0 < C) (hA : 0 < A) :
    ∃ D : ℝ, 0 < D ∧ ∀ μ : Measure (Point (n+n)), ADR (groupDiff n) s C μ →
      ∀ p ∈ μ.support, ∀ R : ℝ, 0 < R → ∀ I : Finset ℤ, ∀ J : ℤ → Finset (Point (n+n)),
      (∀ i ∈ I, (↑(J i) : Set (Point (n+n))) ⊆ μ.support ∩ closedBall (groupDiff n) p R) →
      (∀ i ∈ I, (↑(J i) : Set (Point (n+n))).Pairwise
        (fun U V => dyadicRadius i ≤ gauge ((groupDiff n) U V))) →
      (∀ i ∈ I, dyadicRadius i ≤ R ∧ Below (groupDiff n) μ (2 * dyadicRadius i)) →
      ∀ m : ℤ → Point (n+n) → Point (n+n) → ℝ,
      (∀ i ∈ I, ∀ U ∈ J i, ∀ V ∈ J (i - 1),
        6 * dyadicRadius i < gauge ((groupDiff n) U V) → m i U V = 0) →
      (∀ i ∈ I, ∀ U ∈ J i, ∀ V ∈ J (i - 1), m i U V ≠ 0 → V ∈ μ.support) →
      (∑ i ∈ I, ∑ U ∈ J i,
        dyadicRadius i ^ (-s) * (∑ V ∈ J (i - 1), |m i U V|) ^ 2) ≤ A * R ^ s →
      (∫ x in ball (groupDiff n) p (R / 16),
        |∑ i ∈ I, ∑ U ∈ J i, ∑ V ∈ J (i - 1), m i U V *
          (normalizedZeta (groupDiff n) μ U (dyadicRadius i) x -
            normalizedZeta (groupDiff n) μ V (dyadicRadius (i - 1)) x)| ∂μ) ≤ D * R ^ s := by
  obtain ⟨G, hG, hg⟩ := (group_homogeneous n).upper_growth hs.le hC
  obtain ⟨N, hov⟩ := (group_homogeneous n).separated_overlap gauge_groupDiff_comm
    (by norm_num : (0 : ℝ) < 16)
  let K := G * 3 ^ s
  let W := 8 ^ s * (16 * C) ^ 2 * A
  have hK : 0 < K := by unfold K; positivity
  have hW : 0 < W := by unfold W; positivity
  refine ⟨Real.sqrt (16 * ((N + 1 : ℕ) : ℝ) * K * W * G), by positivity, ?_⟩
  intro μ hμ p hp R hR I J hJ hsep hscale m hfar hprev henergy
  have hlevel (i) (hi : i ∈ I) :
      CenteredBumpLevel (groupDiff n) μ s K (N + 1) (i - 3) (J i)
        (neighborSize s C J m i) (neighborRow μ J m i) := by
    refine neighbor_level hs hμ hG (hg μ hμ) i (hscale i hi).2
      (fun U hU => (hJ i hi hU).1) ?_ ?_
    · intro U hU V hV hn
      exact ⟨hprev i hi U hU V hV hn, le_of_not_gt fun h => hn (hfar i hi U hU V hV h)⟩
    · intro x
      exact (hov _ (dyadic_pos i) (J i) (hsep i hi) x).trans (Nat.le_succ N)
  have he : (∑ i ∈ I, ∑ U ∈ J i,
      dyadicRadius (i - 3) ^ s * (neighborSize s C J m i U) ^ 2) ≤ W * R ^ s := by
    unfold W
    rw [neighbor_energy, mul_assoc (8 ^ s * (16 * C) ^ 2)]
    exact mul_le_mul_of_nonneg_left henergy (by positivity)
  have hS : μ (ball (groupDiff n) p (R / 16)) ≤ ENNReal.ofReal (G * R ^ s) := by
    refine (measure_mono ?_).trans (hg μ hμ p hp R hR)
    intro x hx
    exact (show gauge ((groupDiff n) p x) < R / 16 from hx).trans (by linarith)
  exact shifted_bump_l1 hG.le hK.le (Real.rpow_pos_of_pos hR s) hS hlevel he

end Parabolic.Odd.Heis
