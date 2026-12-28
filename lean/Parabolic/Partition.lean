-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Net

@[expose] public section
open Set Filter
open scoped Topology ContDiff
noncomputable section
namespace Parabolic

variable {d : ℕ} {δ : Diff d} {r B : ℝ} {N : ℕ}
variable {J : Finset (Point d)} {E : Set (Point d)}
variable {φ ψ : Point d → Point d → ℝ}

/-- Data for the bumps and their scaled time derivatives at a single scale. -/
structure NetBumps (δ : Diff d) (J : Finset (Point d)) (r B : ℝ)
    (φ ψ : Point d → Point d → ℝ) : Prop where
  range : ∀ u ∈ J, ∀ x, φ u x ∈ Icc (0:ℝ) 1
  one : ∀ u ∈ J, ∀ x ∈ ball δ u r, φ u x = 1
  vanish : ∀ u ∈ J, ∀ x, 2*r < gauge (δ u x) → φ u x = 0 ∧ ψ u x = 0
  time : ∀ u ∈ J, ∀ x : Point d,
    HasDerivAt (fun t => φ u (x.1,t)) (ψ u x / r^2) x.2
  size : ∀ u ∈ J, ∀ x, |ψ u x| ≤ B
  lip : ∀ u ∈ J, ∀ x y, |φ u x - φ u y| ≤ B/r * gauge (δ x y)
  lip_time : ∀ u ∈ J, ∀ x y, |ψ u x - ψ u y| ≤ B/r * gauge (δ x y)

namespace NetPartition

section Products

variable {ι : Type} {A I : Finset ι} {f g : ι → ℝ}

theorem prod_range (h : ∀ i ∈ A, f i ∈ Icc (0:ℝ) 1) :
    (∏ i ∈ A, f i) ∈ Icc (0:ℝ) 1 :=
  ⟨Finset.prod_nonneg fun i hi => (h i hi).1,
    Finset.prod_le_one₀ (fun i hi => (h i hi).1) fun i hi => (h i hi).2⟩

theorem mul_diff {x y u v C D a b : ℝ} (hx : |x| ≤ C) (hv : |v| ≤ D)
    (hxy : |x-y| ≤ a) (huv : |u-v| ≤ b) :
    |x*u - y*v| ≤ C*b + a*D := by
  rw [show x*u - y*v = x*(u-v) + (x-y)*v by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul hx huv (abs_nonneg _) ((abs_nonneg _).trans hx))
    (mul_le_mul hxy hv (abs_nonneg _) ((abs_nonneg _).trans hxy))

theorem prod_diff (hf : ∀ i ∈ A, f i ∈ Icc (0:ℝ) 1)
    (hg : ∀ i ∈ A, g i ∈ Icc (0:ℝ) 1) :
    |(∏ i ∈ A, f i) - ∏ i ∈ A, g i| ≤ ∑ i ∈ A, |f i - g i| := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    have hf' : ∀ j ∈ A, f j ∈ Icc (0:ℝ) 1 := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hg' : ∀ j ∈ A, g j ∈ Icc (0:ℝ) 1 := fun j hj => hg j (Finset.mem_insert_of_mem hj)
    have h₁ := hf i (Finset.mem_insert_self _ _)
    have h₂ := prod_range hg'
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi, add_comm]
    simpa only [one_mul, mul_one] using
      mul_diff (by rw [abs_of_nonneg h₁.1]; exact h₁.2 : |f i| ≤ 1)
        (by rw [abs_of_nonneg h₂.1]; exact h₂.2 : |∏ j ∈ A, g j| ≤ 1)
        le_rfl (ih hf' hg')

/-- Only indices in I count, even when the sum runs over a much larger set. -/
theorem sparse_sum {C H : ℝ} (hc : 0 ≤ C) (hI : (I.card : ℝ) ≤ H)
    (hb : ∀ i ∈ A, |f i| ≤ C) (hz : ∀ i ∈ A, i ∉ I → f i = 0) :
    |∑ i ∈ A, f i| ≤ H*C := by
  classical
  have he : ∑ i ∈ A ∩ I, f i = ∑ i ∈ A, f i :=
    Finset.sum_subset Finset.inter_subset_left fun i hi hn =>
      hz i hi fun h => hn (Finset.mem_inter.mpr ⟨hi,h⟩)
  rw [← he]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ A ∩ I, C :=
      Finset.sum_le_sum fun i hi => hb i (Finset.mem_inter.mp hi).1
    _ = ((A ∩ I).card : ℝ)*C := by simp
    _ ≤ H*C := mul_le_mul_of_nonneg_right (le_trans
      (by exact_mod_cast Finset.card_le_card (Finset.inter_subset_right (s₁ := A) (s₂ := I))) hI) hc

theorem sparse_prod_diff {C H : ℝ} (hc : 0 ≤ C) (hI : (I.card : ℝ) ≤ H)
    (hf : ∀ i ∈ A, f i ∈ Icc (0:ℝ) 1) (hg : ∀ i ∈ A, g i ∈ Icc (0:ℝ) 1)
    (hb : ∀ i ∈ A, |f i - g i| ≤ C) (hz : ∀ i ∈ A, i ∉ I → f i = g i) :
    |(∏ i ∈ A, f i) - ∏ i ∈ A, g i| ≤ H*C := by
  refine (prod_diff hf hg).trans ((le_abs_self _).trans ?_)
  exact sparse_sum (f := fun i => |f i - g i|) hc hI
    (fun i hi => by rw [abs_abs]; exact hb i hi)
    (fun i hi h => by simp [hz i hi h])

variable [DecidableEq ι]

/-- The product rule with the scaling already included in v. -/
def tangent (A : Finset ι) (f v : ι → ℝ) : ℝ :=
  ∑ i ∈ A, v i * ∏ j ∈ A.erase i, f j

theorem tangent_bound {v : ι → ℝ} (hB : 0 ≤ B) (hI : I.card ≤ N)
    (hf : ∀ i ∈ A, f i ∈ Icc (0:ℝ) 1)
    (hv : ∀ i ∈ A, |v i| ≤ B) (hz : ∀ i ∈ A, i ∉ I → v i = 0) :
    |tangent A f v| ≤ N*B := by
  unfold tangent
  refine sparse_sum hB (I := I) (by exact_mod_cast hI) ?_ ?_
  · intro i hi
    have h := prod_range (A := A.erase i) (f := f)
      (fun j hj => hf j (Finset.mem_of_mem_erase hj))
    rw [abs_mul, abs_of_nonneg h.1]
    exact (mul_le_of_le_one_right (abs_nonneg _) h.2).trans (hv i hi)
  · intro i hi h
    rw [hz i hi h, zero_mul]

theorem tangent_diff {v w : ι → ℝ} {C H : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ C)
    (hI : (I.card : ℝ) ≤ H)
    (hf : ∀ i ∈ A, f i ∈ Icc (0:ℝ) 1) (hg : ∀ i ∈ A, g i ∈ Icc (0:ℝ) 1)
    (hv : ∀ i ∈ A, |v i| ≤ B)
    (hfg : ∀ i ∈ A, |f i - g i| ≤ C) (hvw : ∀ i ∈ A, |v i - w i| ≤ C)
    (hz : ∀ i ∈ A, i ∉ I → f i = g i ∧ v i = 0 ∧ w i = 0) :
    |tangent A f v - tangent A g w| ≤ H * (B * (H*C) + C) := by
  have hH : 0 ≤ H := le_trans (Nat.cast_nonneg _) hI
  unfold tangent
  rw [← Finset.sum_sub_distrib]
  refine sparse_sum (by positivity) hI ?_ ?_
  · intro i hi
    have hsub := Finset.erase_subset i A
    have hf' : ∀ j ∈ A.erase i, f j ∈ Icc (0:ℝ) 1 := fun j hj => hf j (hsub hj)
    have hg' : ∀ j ∈ A.erase i, g j ∈ Icc (0:ℝ) 1 := fun j hj => hg j (hsub hj)
    have hprod := sparse_prod_diff hc hI hf' hg' (fun j hj => hfg j (hsub hj))
      (fun j hj hn => (hz j (hsub hj) hn).1)
    have h := prod_range hg'
    have hg1 : |∏ j ∈ A.erase i, g j| ≤ 1 := by rw [abs_of_nonneg h.1]; exact h.2
    simpa only [mul_one] using mul_diff (hv i hi) hg1 (hvw i hi) hprod
  · intro i hi hn
    obtain ⟨_,hv',hw'⟩ := hz i hi hn
    rw [hv',hw',zero_mul,zero_mul,sub_self]

end Products

/-- A fixed enumeration order. No geometric property of this order is used. -/
def earlier (j u : Point d) : Prop := WellOrderingRel j u

open scoped Classical

def upTo (J : Finset (Point d)) (u : Point d) :=
  insert u (J.filter fun j => earlier j u)

def factor (φ : Point d → Point d → ℝ) (u x j : Point d) : ℝ :=
  if j = u then φ j x else 1 - φ j x

def velocity (ψ : Point d → Point d → ℝ) (u x j : Point d) : ℝ :=
  if j = u then ψ j x else -ψ j x

def theta (J : Finset (Point d)) (φ : Point d → Point d → ℝ) (u x : Point d) : ℝ :=
  ∏ j ∈ upTo J u, factor φ u x j

def tau (J : Finset (Point d)) (φ ψ : Point d → Point d → ℝ) (u x : Point d) : ℝ :=
  tangent (upTo J u) (factor φ u x) (velocity ψ u x)

variable {u : Point d}

theorem upTo_subset (hu : u ∈ J) : upTo J u ⊆ J :=
  Finset.insert_subset hu (Finset.filter_subset _ _)

theorem theta_eq (J : Finset (Point d)) (φ : Point d → Point d → ℝ) (u x : Point d) :
    theta J φ u x = φ u x * ∏ j ∈ J with earlier j u, (1 - φ j x) := by
  have hn : u ∉ J.filter (fun j => earlier j u) := by
    intro h
    exact irrefl u (show WellOrderingRel u u from (Finset.mem_filter.mp h).2)
  rw [theta, upTo, Finset.prod_insert hn, factor, ite_eq_left rfl]
  congr 1
  refine Finset.prod_congr rfl fun j hj => ?_
  have h : WellOrderingRel j u := (Finset.mem_filter.mp hj).2
  rw [factor, ite_eq_right (show j ≠ u from fun e => irrefl _ (e ▸ h : WellOrderingRel u u))]

theorem sum_eq (J : Finset (Point d)) (φ : Point d → Point d → ℝ) (x : Point d) :
    ∑ u ∈ J, theta J φ u x = 1 - ∏ u ∈ J, (1 - φ u x) := by
  simp_rw [theta_eq]
  let : LinearOrder (Point d) := linearOrderOfSTO WellOrderingRel
  rw [Finset.prod_one_sub_ordered J (fun u => φ u x), sub_sub_cancel]
  refine Finset.sum_congr rfl fun u _ => congrArg (φ u x * ·) ?_
  refine Finset.prod_congr ?_ (fun _ _ => rfl)
  ext j
  rw [Finset.mem_filter, Finset.mem_filter]
  exact Iff.rfl

theorem sum_one (h : NetBumps δ J r B φ ψ) {x : Point d}
    (hx : ∃ u ∈ J, x ∈ ball δ u r) : ∑ u ∈ J, theta J φ u x = 1 := by
  obtain ⟨u,hu,hx⟩ := hx
  rw [sum_eq, Finset.prod_eq_zero hu (by rw [h.one u hu x hx, sub_self]), sub_zero]

theorem factor_range (h : NetBumps δ J r B φ ψ) (u x : Point d) :
    ∀ j ∈ J, factor φ u x j ∈ Icc (0:ℝ) 1 := by
  intro j hj
  obtain ⟨h₁,h₂⟩ := h.range j hj x
  unfold factor
  split
  · exact ⟨h₁,h₂⟩
  · exact ⟨sub_nonneg.mpr h₂, sub_le_self _ h₁⟩

theorem theta_range (h : NetBumps δ J r B φ ψ) (hu : u ∈ J) (x : Point d) :
    theta J φ u x ∈ Icc (0:ℝ) 1 :=
  prod_range fun j hj => factor_range h u x j (upTo_subset hu hj)

theorem theta_time (h : NetBumps δ J r B φ ψ) (hu : u ∈ J) (x : Point d) :
    HasDerivAt (fun t => theta J φ u (x.1,t)) (tau J φ ψ u x / r^2) x.2 := by
  have hd (j) (hj : j ∈ upTo J u) :
      HasDerivAt (fun t => factor φ u (x.1,t) j) (velocity ψ u x j / r^2) x.2 := by
    have ht := h.time j (upTo_subset hu hj) x
    by_cases he : j = u
    · simpa only [factor, velocity, ite_eq_left he] using ht
    · simpa only [factor, velocity, ite_eq_right he, neg_div] using ht.const_sub 1
  have hp := HasDerivAt.fun_finsetProd
    (f := fun j t => factor φ u (x.1,t) j) (f' := fun j => velocity ψ u x j / r^2) hd
  unfold theta tau tangent
  rw [Finset.sum_div]
  simp only [Prod.mk.eta, smul_eq_mul, ← mul_div_assoc] at hp
  convert hp using 1
  exact Finset.sum_congr rfl fun j _ => by rw [mul_comm]

theorem tau_eq (hr : 0 < r) (h : NetBumps δ J r B φ ψ) (hu : u ∈ J) (x : Point d) :
    tau J φ ψ u x = r^2 * deriv (fun t => theta J φ u (x.1,t)) x.2 := by
  rw [(theta_time h hu x).deriv, mul_div_cancel₀ _ (by positivity)]

theorem vanish_of_zero (hr : 0 < r) (h : NetBumps δ J r B φ ψ)
    (hu : u ∈ J) {x : Point d} (hx : φ u x = 0) :
    theta J φ u x = 0 ∧ tau J φ ψ u x = 0 := by
  have he : theta J φ u x = 0 := by rw [theta_eq, hx, zero_mul]
  have hm : IsLocalMin (fun t => theta J φ u (x.1,t)) x.2 := by
    exact Eventually.of_forall fun t => he.le.trans (theta_range h hu (x.1,t)).1
  rw [tau_eq hr h hu x, hm.deriv_eq_zero, mul_zero]
  exact ⟨he,rfl⟩

theorem sum_tau_zero (hr : 0 < r) (h : NetBumps δ J r B φ ψ) {x : Point d}
    (hx : ∃ u ∈ J, x ∈ ball δ u r) : ∑ u ∈ J, tau J φ ψ u x = 0 := by
  have hm : IsLocalMax (fun t => ∑ u ∈ J, theta J φ u (x.1,t)) x.2 := by
    refine Eventually.of_forall fun t => ?_
    change ∑ u ∈ J, theta J φ u (x.1,t) ≤ ∑ u ∈ J, theta J φ u x
    rw [sum_one h hx, sum_eq]
    exact sub_le_self _ (Finset.prod_nonneg fun u hu => sub_nonneg.mpr (h.range u hu _).2)
  have hd := HasDerivAt.fun_sum (u := J)
    (A := fun u t => theta J φ u (x.1,t)) (A' := fun u => tau J φ ψ u x / r^2)
    (fun _ hu => theta_time h hu x)
  have hz := hm.hasDerivAt_eq_zero hd
  rw [← Finset.sum_div] at hz
  exact (div_eq_zero_iff.mp hz).resolve_right (by positivity)

/-- Centers whose closed doubled balls contain x. -/
def active (δ : Diff d) (J : Finset (Point d)) (r : ℝ) (x : Point d) :=
  J.filter fun j => gauge (δ j x) ≤ 2*r

theorem active_card (hov : ∀ z, (active δ J r z).card ≤ N) (x y : Point d) :
    ((active δ J r x ∪ active δ J r y).card : ℝ) ≤ 2*(N : ℝ) := by
  have h := (Finset.card_union_le (active δ J r x) (active δ J r y)).trans
    (Nat.add_le_add (hov x) (hov y))
  rw [two_mul]
  exact_mod_cast h

theorem off_active (h : NetBumps δ J r B φ ψ) {j x : Point d}
    (hj : j ∈ J) (hx : j ∉ active δ J r x) :
    φ j x = 0 ∧ ψ j x = 0 :=
  h.vanish j hj x (lt_of_not_ge fun he => hx (Finset.mem_filter.mpr ⟨hj,he⟩))

theorem off_both (h : NetBumps δ J r B φ ψ) (u : Point d) {j x y : Point d}
    (hj : j ∈ J) (hn : j ∉ active δ J r x ∪ active δ J r y) :
    factor φ u x j = factor φ u y j ∧ velocity ψ u x j = 0 ∧ velocity ψ u y j = 0 := by
  obtain ⟨hx,hy⟩ := not_or.mp (mt Finset.mem_union.mpr hn)
  obtain ⟨hx₁,hx₂⟩ := off_active h hj hx
  obtain ⟨hy₁,hy₂⟩ := off_active h hj hy
  simp [factor, velocity, hx₁,hx₂,hy₁,hy₂]

theorem velocity_bound (h : NetBumps δ J r B φ ψ) (u x : Point d) (j) (hj : j ∈ J) :
    |velocity ψ u x j| ≤ B := by
  unfold velocity
  split <;> simpa only [abs_neg] using h.size j hj x

theorem factor_diff (h : NetBumps δ J r B φ ψ) (u x y : Point d) (j) (hj : j ∈ J) :
    |factor φ u x j - factor φ u y j| ≤ B/r * gauge (δ x y) := by
  by_cases he : j = u
  · simp only [factor, ite_eq_left he]
    exact h.lip j hj x y
  · simp only [factor, ite_eq_right he]
    rw [show 1 - φ j x - (1 - φ j y) = -(φ j x - φ j y) by ring, abs_neg]
    exact h.lip j hj x y

theorem velocity_diff (h : NetBumps δ J r B φ ψ) (u x y : Point d) (j) (hj : j ∈ J) :
    |velocity ψ u x j - velocity ψ u y j| ≤ B/r * gauge (δ x y) := by
  by_cases he : j = u
  · simp only [velocity, ite_eq_left he]
    exact h.lip_time j hj x y
  · simp only [velocity, ite_eq_right he]
    rw [show -ψ j x - -ψ j y = -(ψ j x - ψ j y) by ring, abs_neg]
    exact h.lip_time j hj x y

theorem tau_size (hB : 0 ≤ B) (h : NetBumps δ J r B φ ψ)
    (hov : ∀ z, (active δ J r z).card ≤ N) (hu : u ∈ J) (x : Point d) :
    |tau J φ ψ u x| ≤ (N : ℝ)*B := by
  refine tangent_bound hB (hov x) (fun j hj => factor_range h u x j (upTo_subset hu hj))
    (fun j hj => velocity_bound h u x j (upTo_subset hu hj)) ?_
  intro j hj hn
  have he := (off_active h (upTo_subset hu hj) hn).2
  simp [velocity, he]

theorem theta_lip (hr : 0 < r) (hB : 0 ≤ B) (h : NetBumps δ J r B φ ψ)
    (hov : ∀ z, (active δ J r z).card ≤ N) (hu : u ∈ J) (x y : Point d) :
    |theta J φ u x - theta J φ u y| ≤ 2*(N : ℝ)*B/r * gauge (δ x y) := by
  have hc : 0 ≤ B/r * gauge (δ x y) := mul_nonneg (div_nonneg hB hr.le) (Real.sqrt_nonneg _)
  rw [show 2*(N : ℝ)*B/r * gauge (δ x y) = 2*(N : ℝ)*(B/r * gauge (δ x y)) by ring]
  exact sparse_prod_diff hc (active_card hov x y)
    (fun j hj => factor_range h u x j (upTo_subset hu hj))
    (fun j hj => factor_range h u y j (upTo_subset hu hj))
    (fun j hj => factor_diff h u x y j (upTo_subset hu hj))
    (fun j hj hn => (off_both h u (upTo_subset hu hj) hn).1)

theorem tau_lip (hr : 0 < r) (hB : 0 ≤ B) (h : NetBumps δ J r B φ ψ)
    (hov : ∀ z, (active δ J r z).card ≤ N) (hu : u ∈ J) (x y : Point d) :
    |tau J φ ψ u x - tau J φ ψ u y| ≤ 2*(N : ℝ)*(1 + 2*(N : ℝ)*B)*B/r * gauge (δ x y) := by
  have hc : 0 ≤ B/r * gauge (δ x y) := mul_nonneg (div_nonneg hB hr.le) (Real.sqrt_nonneg _)
  refine (tangent_diff hB hc (active_card hov x y)
    (fun j hj => factor_range h u x j (upTo_subset hu hj))
    (fun j hj => factor_range h u y j (upTo_subset hu hj))
    (fun j hj => velocity_bound h u x j (upTo_subset hu hj))
    (fun j hj => factor_diff h u x y j (upTo_subset hu hj))
    (fun j hj => velocity_diff h u x y j (upTo_subset hu hj))
    (fun j hj hn => off_both h u (upTo_subset hu hj) hn)).trans ?_
  exact le_of_eq (by ring)

/-- Finite products preserve every available order of time regularity. -/
theorem theta_smooth {n : ℕ∞ω} (hu : u ∈ J)
    (hc : ∀ j ∈ J, ∀ a : Space d, ContDiff ℝ n (fun t : ℝ => φ j (a,t)))
    (a : Space d) : ContDiff ℝ n (fun t : ℝ => theta J φ u (a,t)) := by
  unfold theta
  refine contDiff_prod (f := fun j t => factor φ u (a,t) j) ?_
  intro j hj
  have ht := hc j (upTo_subset hu hj) a
  by_cases he : j = u
  · simpa only [factor, ite_eq_left he] using ht
  · simp only [factor, ite_eq_right he]
    exact contDiff_const.sub ht

theorem continuous_of_gauge_lip (hδ : Homogeneous δ) {f : Point d → ℝ} {C : ℝ}
    (hl : ∀ x y, |f x - f y| ≤ C * gauge (δ x y)) : Continuous f := by
  apply continuous_iff_continuousAt.mpr
  intro x
  have hc : Continuous (fun y => C * gauge (δ y x)) :=
    continuous_const.mul (continuous_gauge.comp
      (hδ.continuous.comp (continuous_id.prodMk continuous_const)))
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (g := fun y => C * gauge (δ y x)) (fun _ => norm_nonneg _) (fun y => ?_) ?_
  · rw [Real.norm_eq_abs]
    exact hl y x
  · simpa only [hδ.diag, show gauge (0 : Point d) = 0 by simp [gauge], mul_zero]
      using hc.tendsto x

theorem theta_C1 (hδ : Homogeneous δ) (h : NetBumps δ J r B φ ψ) (hu : u ∈ J)
    (a : Space d) : ContDiff ℝ 1 (fun t : ℝ => theta J φ u (a,t)) := by
  refine theta_smooth hu ?_ a
  intro j hj b
  have hd (t : ℝ) : HasDerivAt (fun v => φ j (b,v)) (ψ j (b,t) / r^2) t := h.time j hj (b,t)
  refine contDiff_one_iff_deriv.mpr ⟨fun t => (hd t).differentiableAt,?_⟩
  rw [show deriv (fun t : ℝ => φ j (b,t)) = fun t => ψ j (b,t) / r^2 from funext
    (fun t => (hd t).deriv)]
  exact ((continuous_of_gauge_lip hδ (h.lip_time j hj)).comp
    (continuous_const.prodMk continuous_id)).div_const _

theorem tau_smooth (hr : 0 < r) (h : NetBumps δ J r B φ ψ) (hu : u ∈ J)
    (hc : ∀ j ∈ J, ∀ a : Space d, ContDiff ℝ ∞ (fun t : ℝ => φ j (a,t)))
    (a : Space d) : ContDiff ℝ ∞ (fun t : ℝ => tau J φ ψ u (a,t)) := by
  have he : (fun t : ℝ => tau J φ ψ u (a,t)) =
      fun t => r^2 * deriv (fun v : ℝ => theta J φ u (a,v)) t :=
    funext (fun t => tau_eq hr h hu (a,t))
  rw [he]
  exact contDiff_const.mul (contDiff_infty_iff_deriv.mp (theta_smooth hu hc a)).2

/-- In particular a stricter support condition on the original bumps
also holds for the partition and its scaled derivative. -/
theorem supports_subset (hr : 0 < r) (h : NetBumps δ J r B φ ψ) (hu : u ∈ J) :
    tsupport (theta J φ u) ⊆ tsupport (φ u) ∧ tsupport (tau J φ ψ u) ⊆ tsupport (φ u) :=
  ⟨closure_mono (fun _ hx hz => hx (vanish_of_zero hr h hu hz).1),
   closure_mono (fun _ hx hz => hx (vanish_of_zero hr h hu hz).2)⟩

theorem supports (hδ : Homogeneous δ) (hr : 0 < r) (h : NetBumps δ J r B φ ψ) (hu : u ∈ J) :
    tsupport (theta J φ u) ⊆ closedBall δ u (2*r) ∧
    tsupport (tau J φ ψ u) ⊆ closedBall δ u (2*r) := by
  have hc : IsClosed (closedBall δ u (2*r)) :=
    isClosed_Iic.preimage (continuous_gauge.comp
      (hδ.continuous.comp (continuous_const.prodMk continuous_id)))
  have hs : tsupport (φ u) ⊆ closedBall δ u (2*r) :=
    closure_minimal (fun x hx => le_of_not_gt fun hlt => hx (h.vanish u hu x hlt).1) hc
  obtain ⟨h₁,h₂⟩ := supports_subset hr h hu
  exact ⟨h₁.trans hs,h₂.trans hs⟩

end NetPartition
/-- Quantitative time partition. The scaled derivative is defined globally,
including outside the covered set and at the boundaries of the balls. -/
structure TimePartition (δ : Diff d) (J : Finset (Point d)) (E : Set (Point d))
    (r B : ℝ) (N : ℕ) (θ τ : Point d → Point d → ℝ) : Prop where
  sum_one : ∀ x ∈ E, ∑ u ∈ J, θ u x = 1
  sum_zero : ∀ x ∈ E, ∑ u ∈ J, τ u x = 0
  support : ∀ u ∈ J, tsupport (θ u) ⊆ closedBall δ u (2*r) ∧
    tsupport (τ u) ⊆ closedBall δ u (2*r)
  range : ∀ u ∈ J, ∀ x, θ u x ∈ Icc (0:ℝ) 1
  size : ∀ u ∈ J, ∀ x, |τ u x| ≤ (N : ℝ)*B
  time : ∀ u ∈ J, ∀ x : Point d, HasDerivAt (fun t => θ u (x.1,t)) (τ u x / r^2) x.2
  scaled : ∀ u ∈ J, ∀ x : Point d, τ u x = r^2 * deriv (fun t => θ u (x.1,t)) x.2
  regular : ∀ u ∈ J, ∀ a : Space d, ContDiff ℝ 1 (fun t : ℝ => θ u (a,t))
  lip : ∀ u ∈ J, ∀ x y, |θ u x - θ u y| ≤ 2*(N : ℝ)*B/r * gauge (δ x y)
  lip_time : ∀ u ∈ J, ∀ x y,
    |τ u x - τ u y| ≤ 2*(N : ℝ)*(1 + 2*(N : ℝ)*B)*B/r * gauge (δ x y)

open NetPartition

/-- Partition from a covering with overlap at most N on the closed doubled balls. -/
theorem NetBumps.partition (h : NetBumps δ J r B φ ψ) (hδ : Homogeneous δ)
    (hr : 0 < r) (hB : 0 ≤ B) (hcov : E ⊆ ⋃ u ∈ J, ball δ u r)
    (hov : ∀ x, (J.filter fun u => gauge (δ u x) ≤ 2*r).card ≤ N) :
    TimePartition δ J E r B N (theta J φ) (tau J φ ψ) := by
  have hc (x) (hx : x ∈ E) : ∃ u ∈ J, x ∈ ball δ u r := by
    obtain ⟨u,hu,hx'⟩ := mem_iUnion₂.mp (hcov hx)
    exact ⟨u,hu,hx'⟩
  exact {
    sum_one := fun x hx => sum_one h (hc x hx)
    sum_zero := fun x hx => sum_tau_zero hr h (hc x hx)
    support := fun _ hu => supports hδ hr h hu
    range := fun _ hu => theta_range h hu
    size := fun _ hu => tau_size hB h hov hu
    time := fun _ hu => theta_time h hu
    scaled := fun _ hu => tau_eq hr h hu
    regular := fun _ hu => theta_C1 hδ h hu
    lip := fun _ hu => theta_lip hr hB h hov hu
    lip_time := fun _ hu => tau_lip hr hB h hov hu }

/-- Direct interface with the coverage and tenfold overlap of
`Homogeneous.finite_net`. -/
theorem NetBumps.partition_of_net (h : NetBumps δ J r B φ ψ) (hδ : Homogeneous δ)
    (hsym : ∀ x y, gauge (δ x y) = gauge (δ y x))
    (hr : 0 < r) (hB : 0 ≤ B) (hcov : E ⊆ ⋃ u ∈ J, ball δ u r)
    (hov : ∀ x, (J.filter fun u => gauge (δ x u) ≤ 10*r).card ≤ N) :
    TimePartition δ J E r B N (theta J φ) (tau J φ ψ) := by
  apply h.partition hδ hr hB hcov
  intro x
  refine le_trans (Finset.card_le_card ?_) (hov x)
  intro u hu
  obtain ⟨hJ,hg⟩ := Finset.mem_filter.mp hu
  rw [hsym u x] at hg
  exact Finset.mem_filter.mpr ⟨hJ,by linarith⟩

/-- The same N controls tenfold overlap and the quantitative partition
for every choice of bump data on the patch. -/
theorem Homogeneous.finite_net_partition (hδ : Homogeneous δ)
    (hsym : ∀ x y, gauge (δ x y) = gauge (δ y x)) :
    ∃ N : ℕ, ∀ (E : Set (Point d)) (p : Point d), p ∈ E →
      ∀ R r : ℝ, 0 < R → 0 < r →
      ∃ J : Finset (Point d), p ∈ J ∧ (↑J : Set (Point d)) ⊆ E ∩ closedBall δ p R ∧
        (↑J : Set (Point d)).Pairwise (fun y z => r ≤ gauge (δ y z)) ∧
        E ∩ closedBall δ p R ⊆ ⋃ y ∈ J, ball δ y r ∧
        (∀ x : Point d, (J.filter fun y => gauge (δ x y) ≤ 10*r).card ≤ N) ∧
        ∀ B : ℝ, 0 ≤ B → ∀ φ ψ : Point d → Point d → ℝ, NetBumps δ J r B φ ψ →
          TimePartition δ J (E ∩ closedBall δ p R) r B N (theta J φ) (tau J φ ψ) := by
  obtain ⟨N,hN⟩ := hδ.finite_net hsym
  refine ⟨N,?_⟩
  intro E p hp R r hR hr
  obtain ⟨J,hpJ,hsub,hsep,hcov,hov⟩ := hN E p hp R r hR hr
  exact ⟨J,hpJ,hsub,hsep,hcov,hov,fun _ hB _ _ h =>
    h.partition_of_net hδ hsym hr hB hcov hov⟩

end Parabolic
