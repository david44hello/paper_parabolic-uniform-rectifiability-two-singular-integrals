-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddTest
public import Parabolic.BumpCut
public import Parabolic.Partition
public import Parabolic.Net

@[expose] public section
open Set
open scoped Classical
noncomputable section
namespace Parabolic.Odd

variable {d N : ℕ} {r B : ℝ}

/-- Restriction to the first block removes the shear in the normalized cutoff. -/
def parCut (r : ℝ) (U x : Point d) : ℝ :=
  BumpCut.phi r (subgroup d U) (subgroup d x)

def parTime (r : ℝ) (U x : Point d) : ℝ :=
  BumpCut.psi r (subgroup d U) (subgroup d x)

theorem parCut_eq (r : ℝ) (U x : Point d) :
    parCut r U x = BumpCut.unitCut (normalizeMap par U r x) := by
  unfold parCut BumpCut.phi BumpCut.unitCut normalizeMap
  rw [subgroup_diff]
  have he (q : Point d) : scale r⁻¹ (subgroup d q) = subgroup d (scale r⁻¹ q) := by
    simp [scale, subgroup, linearChart]
  rw [he, gauge_subgroup]

theorem parCut_one (hr : 0 < r) {U x : Point d} (hx : gauge (par U x) ≤ r) :
    parCut r U x = 1 := by
  apply BumpCut.phi_one hr
  rwa [subgroup_diff, gauge_subgroup]

theorem parCut_zero (hr : 0 < r) {U x : Point d} (hx : 2 * r ≤ gauge (par U x)) :
    parCut r U x = 0 ∧ parTime r U x = 0 := by
  apply BumpCut.outer_zero hr
  rwa [subgroup_diff, gauge_subgroup]

/-- The group mixed estimate restricted to the subgroup, at any scale. -/
theorem parCut_mixed (d : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ r : ℝ, 0 < r → ∀ U x y z : Point d,
      |(parCut r U x - parCut r U (x - z)) - (parCut r U y - parCut r U (y - z))| ≤
        A / r ^ 2 * gauge (par x y) * gauge z := by
  obtain ⟨A, hA, _, hm⟩ := group_mixed_estimate (n := d) BumpCut.smooth_unitCut
    (fun _ h => (BumpCut.unit_zero h).1)
  refine ⟨A, hA, ?_⟩
  intro r hr U x y z
  let T (p : Point d) := normalizeMap (groupDiff d) (subgroup d U) r (subgroup d p)
  let Z := scale r⁻¹ (subgroup d z)
  have hshift (p : Point d) : groupDiff d (T p) Z = T (p - z) := by
    unfold T Z normalizeMap
    rw [(group_homogeneous d).dilate, subgroup_diff, subgroup_diff, subgroup_diff]
    simp only [par, sub_right_comm]
  have hdist : gauge (groupDiff d (T x) (T y)) = r⁻¹ * gauge (par x y) := by
    unfold T
    rw [(group_homogeneous d).gauge_normalizeMap hr, subgroup_diff, gauge_subgroup]
  have hZ : gauge (groupDiff d 0 Z) = r⁻¹ * gauge z := by
    rw [gauge_groupDiff_comm, groupDiff_zero_right]
    unfold Z
    rw [gauge_scale (inv_pos.mpr hr), gauge_subgroup]
  have h := hm (T x) (T y) 0 Z
  rw [groupDiff_zero_right, groupDiff_zero_right, hshift, hshift, sub_sub_sub_comm,
    hdist, hZ] at h
  refine h.trans_eq ?_
  ring

theorem parCut_mem (r : ℝ) (U x : Point d) : parCut r U x ∈ Icc (0 : ℝ) 1 :=
  BumpCut.unitCut_mem _

/-- One constant for the bump data and the mixed estimates at all centers and scales. -/
theorem parCut_uniform (d : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ r : ℝ, 0 < r →
      (∀ J : Finset (Point d), NetBumps par J r B (parCut r) (parTime r)) ∧
      ∀ U : Point d, Test r B (parCut r U) := by
  obtain ⟨A, hA, hmix⟩ := parCut_mixed d
  obtain ⟨C, hC, hbounds⟩ := BumpCut.uniform_bounds d
  let B := max 1 (max A C)
  have hB : 1 ≤ B := le_max_left _ _
  have ha : A ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hc : C ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨B, hB, ?_⟩
  intro r hr
  obtain ⟨hsize, hφ, hψ⟩ := hbounds r hr
  have hl (U x y : Point d) :
      |parCut r U x - parCut r U y| ≤ B / r * gauge (par x y) := by
    have h := hφ (subgroup d U) (subgroup d x) (subgroup d y)
    rw [subgroup_diff, gauge_subgroup] at h
    exact h.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc hr.le)
      (gauge_nonneg _))
  constructor
  · intro J
    refine ⟨fun U _ => parCut_mem r U, fun _ _ _ hx => parCut_one hr (le_of_lt hx),
      fun _ _ _ hx => parCut_zero hr hx.le, ?_, ?_, fun U _ => hl U, ?_⟩
    · intro U _ x
      exact BumpCut.hasDerivAt_phi r (subgroup d U) (subgroup d x)
    · intro U _ x
      exact (hsize (subgroup d U) (subgroup d x)).trans hc
    · intro U _ x y
      have h := hψ (subgroup d U) (subgroup d x) (subgroup d y)
      rw [subgroup_diff, gauge_subgroup] at h
      exact h.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hc hr.le)
        (gauge_nonneg _))
  · intro U
    refine ⟨?_, hl U, ?_⟩
    · intro x
      rw [abs_of_nonneg (parCut_mem r U x).1]
      exact (parCut_mem r U x).2.trans hB
    · intro x y z
      exact (hmix r hr U x y z).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha (sq_nonneg r))
          (gauge_nonneg _)) (gauge_nonneg _))

/-- A cutoff for the inner sixteenth of a ball, zero from radius `R / 8` on. -/
theorem exists_cutoff (d : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (p : Point d) (R : ℝ), 0 < R →
      ∃ χ : Point d → ℝ, Test (R / 16) B χ ∧
        (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
        (∀ x, gauge (par p x) ≤ R / 16 → χ x = 1) ∧
        (∀ x, R / 8 ≤ gauge (par p x) → χ x = 0) := by
  obtain ⟨B, hB, h⟩ := parCut_uniform d
  refine ⟨B, zero_lt_one.trans_le hB, ?_⟩
  intro p R hR
  have hr : 0 < R / 16 := by positivity
  exact ⟨parCut (R / 16) p, (h _ hr).2 p, parCut_mem _ p, fun _ => parCut_one hr,
    fun x hx => (parCut_zero hr (U := p) (x := x) (by linarith)).1⟩

/-- A product of `m` tests costs at most `(4 * B)^m`. -/
theorem test_prod {ι : Type*} (I : Finset ι) {F : ι → Point d → ℝ}
    (hr : 0 < r) (hB : 0 ≤ B) (h : ∀ i ∈ I, Test r B (F i)) :
    Test r ((4 * B) ^ I.card) (fun x => ∏ i ∈ I, F i x) := by
  induction I using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.card_empty, pow_zero]
    refine ⟨fun _ => by norm_num, ?_, ?_⟩
    · intro x y
      rw [sub_self, abs_zero]
      exact mul_nonneg (by positivity) (gauge_nonneg _)
    · intro x y z
      simp only [sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg (by positivity) (gauge_nonneg _)) (gauge_nonneg _)
  | @insert i I hi ih =>
    simp only [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)) hr hB (by positivity)

theorem Test.one_sub {g : Point d → ℝ} (hg : Test r B g) (hB : 1 ≤ B)
    (h : ∀ x, g x ∈ Icc (0 : ℝ) 1) : Test r B (fun x => 1 - g x) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x
    rw [abs_of_nonneg (sub_nonneg.mpr (h x).2)]
    exact (sub_le_self _ (h x).1).trans hB
  · intro x y
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact hg.lip x y
  · intro x y z
    rw [show (1 - g x - (1 - g (x - z))) - (1 - g y - (1 - g (y - z))) =
      -((g x - g (x - z)) - (g y - g (y - z))) by ring, abs_neg]
    exact hg.mixed x y z

open NetPartition

variable {J : Finset (Point d)} {φ ψ : Point d → Point d → ℝ} {u : Point d}

/-- Outside the doubled ball of `u` the central factor is zero. Inside it every
factor based more than four radii away is identically one. -/
theorem theta_local_prod (hr : 0 < r) (h : NetBumps par J r B φ ψ) (hu : u ∈ J) :
    theta J φ u = fun x =>
      ∏ j ∈ (upTo J u).filter (fun j => gauge (par u j) ≤ 4 * r), factor φ u x j := by
  funext x
  have hu₀ : u ∈ upTo J u := Finset.mem_insert_self _ _
  by_cases hx : φ u x = 0
  · have hz : factor φ u x u = 0 := by simp [factor, hx]
    have huu : gauge (par u u) ≤ 4 * r := by
      rw [par, sub_self, gauge_zero]
      positivity
    unfold theta
    rw [Finset.prod_eq_zero hu₀ hz, Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨hu₀, huu⟩) hz]
  have hux : gauge (par u x) ≤ 2 * r := le_of_not_gt fun hlt => hx (h.vanish u hu x hlt).1
  symm
  refine Finset.prod_subset (Finset.filter_subset _ _) ?_
  intro j hj hfar
  have hj' : 4 * r < gauge (par u j) :=
    lt_of_not_ge fun hle => hfar (Finset.mem_filter.mpr ⟨hj, hle⟩)
  have hne : j ≠ u := by
    rintro rfl
    rw [par, sub_self, gauge_zero] at hj'
    linarith
  have hdist : 2 * r < gauge (par j x) := by
    rw [gauge_par_comm]
    linarith only [par_triangle u x j, hj', hux]
  rw [factor, ite_eq_right hne, (h.vanish j (upTo_subset hu hj) x hdist).1, sub_zero]

/-- The overlap bound at the center controls the entire local product. -/
theorem theta_test (hr : 0 < r) (hB : 1 ≤ B) (h : NetBumps par J r B φ ψ)
    (ht : ∀ j ∈ J, Test r B (φ j))
    (hov : ∀ x, (J.filter fun j => gauge (par x j) ≤ 10 * r).card ≤ N)
    (hu : u ∈ J) : Test r ((4 * B) ^ N) (theta J φ u) := by
  let I := (upTo J u).filter (fun j => gauge (par u j) ≤ 4 * r)
  have hI : I.card ≤ N := by
    refine (Finset.card_le_card ?_).trans (hov u)
    intro j hj
    obtain ⟨hj, hd⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨upTo_subset hu hj, by linarith⟩
  let F (j x : Point d) := factor φ u x j
  have hf (j) (hj : j ∈ I) : Test r B (F j) := by
    have hjJ := upTo_subset hu (Finset.mem_filter.mp hj).1
    by_cases he : j = u
    · simpa only [F, factor, ite_eq_left he] using ht j hjJ
    · simpa only [F, factor, ite_eq_right he] using (ht j hjJ).one_sub hB (h.range j hjJ)
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  rw [theta_local_prod hr h hu]
  exact (test_prod I hr hB₀ hf).mono hr le_rfl (by positivity)
    (pow_le_pow_right₀ (by linarith) hI)

private theorem enlarge_bump_bound {C : ℝ} (h : NetBumps par J r B φ ψ)
    (hr : 0 < r) (hle : B ≤ C) : NetBumps par J r C φ ψ := by
  have hscale (x y : Point d) : B / r * gauge (par x y) ≤ C / r * gauge (par x y) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle hr.le) (gauge_nonneg _)
  exact ⟨h.range, h.one, h.vanish, h.time, fun j hj x => (h.size j hj x).trans hle,
    fun j hj x y => (h.lip j hj x y).trans (hscale x y),
    fun j hj x y => (h.lip_time j hj x y).trans (hscale x y)⟩

/-- Separated nets carrying a time partition whose individual functions
satisfy the mixed difference test with a dimension-dependent constant. -/
theorem odd_partition (d : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∃ N : ℕ, ∀ (E : Set (Point d)) (p : Point d), p ∈ E →
      ∀ R r : ℝ, 0 < R → 0 < r →
      ∃ (J : Finset (Point d)) (θ τ : Point d → Point d → ℝ),
        (↑J : Set (Point d)) ⊆ E ∩ closedBall par p R ∧
        (↑J : Set (Point d)).Pairwise (fun x y => r ≤ gauge (par x y)) ∧
        (∀ x, (J.filter (fun U => x ∈ closedBall par U (10 * r))).card ≤ N) ∧
        TimePartition par J (E ∩ closedBall par p R) r B N θ τ ∧
        ∀ U ∈ J, Test r B (θ U) := by
  obtain ⟨N, hnet⟩ := (par_homogeneous (d := d)).finite_net gauge_par_comm
  obtain ⟨A, hA, hcut⟩ := parCut_uniform d
  have hA₀ := zero_lt_one.trans_le hA
  let B := max A ((4 * A) ^ N)
  have hAB : A ≤ B := le_max_left _ _
  have hB := hA₀.trans_le hAB
  refine ⟨B, hB, N, ?_⟩
  intro E p hp R r hR hr
  obtain ⟨J, _, hJ, hsep, hcov, hov⟩ := hnet E p hp R r hR hr
  obtain ⟨hb, ht⟩ := hcut r hr
  have hpart := (enlarge_bump_bound (hb J) hr hAB).partition_of_net
    par_homogeneous gauge_par_comm hr hB.le hcov hov
  refine ⟨J, _, _, hJ, hsep, ?_, hpart, ?_⟩
  · intro x
    refine (Finset.card_le_card ?_).trans (hov x)
    intro U hU
    obtain ⟨hU, hx⟩ := Finset.mem_filter.mp hU
    exact Finset.mem_filter.mpr ⟨hU, by rw [gauge_par_comm]; exact hx⟩
  · intro U hU
    exact (theta_test hr hA (hb J) (fun j _ => ht j) hov hU).mono hr le_rfl
      (by positivity) (le_max_right _ _)

end Parabolic.Odd
