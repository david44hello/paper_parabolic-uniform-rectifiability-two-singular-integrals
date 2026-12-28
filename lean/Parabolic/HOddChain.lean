-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddPairBound
public import Parabolic.OddTransportPartition
public import Parabolic.OddSchur
public import Parabolic.OddPacket
public import Parabolic.HOddPairBound
public import Parabolic.HOddTransportPartition
public import Parabolic.HOddSchur

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic.Odd.Heis

open scoped Classical
variable {s A B C P Q : ℝ}

private theorem telescope_bound {h j : ℤ} {F W : ℤ → ℝ} {D x : ℝ}
    (hhj : h ≤ j) (hD : 0 ≤ D) (hf : F j = 2 * x)
    (hw : ∀ l ∈ Finset.Icc h j, 0 ≤ W l)
    (h₀ : |F h| ≤ D * W h)
    (h₁ : ∀ l ∈ Finset.Ico h j, |F (l+1) - F l| ≤ D * W l) :
    |x| ≤ D * ∑ l ∈ Finset.Icc h j, W l := by
  have he : F j = F h + ∑ l ∈ Finset.Ico h j, (F (l+1)-F l) := by
    rw [Retained.telescope F hhj]
    ring
  have hu : W h ≤ ∑ l ∈ Finset.Icc h j, W l :=
    Finset.single_le_sum hw (Finset.mem_Icc.mpr ⟨le_rfl,hhj⟩)
  have hv : (∑ l ∈ Finset.Ico h j, W l) ≤ ∑ l ∈ Finset.Icc h j, W l :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self (fun i hi _ => hw i hi)
  have hb := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum h₁)
  rw [← Finset.mul_sum] at hb
  have hin := (abs_add_le _ _).trans (add_le_add
    (h₀.trans (mul_le_mul_of_nonneg_left hu hD))
    (hb.trans (mul_le_mul_of_nonneg_left hv hD)))
  rw [← he, hf, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hin
  linarith only [hin]

/-- A fine convolution paired against a coarser localized test. At each
intermediate level compare the *difference* with a single vertical model,
whose integral cancels before estimating the discrepancy. -/
theorem paired_charge (n k N : ℕ) (hs : s = (k:ℝ)+2)
    (hC : 0 < C) (hA : 0 < A) (hB : 0 < B) (hP : 0 < P) (hQ : 0 < Q) :
    ∃ D : ℝ, 0 < D ∧ ∀ μ : Measure (Point (n+n)), ADR (groupDiff n) s C μ →
    ∀ (p : Point (n+n)) (R : ℝ) (a b : ℤ) (G : LocalGrid μ k s A B N p R (Finset.Ico a b)),
    ∀ h ∈ Finset.Ico a b, ∀ U ∈ G.J h, gauge ((groupDiff n) p U) ≤ R/2 →
    ∀ j ∈ Finset.Ico h b, ∀ H : Point (n+n) → ℝ,
    Response k s P H → (∀ z, H (-z) = -H z) →
    ∀ g : Point (n+n) → ℝ, Test (dyadicRadius h) Q g →
    Function.support g ⊆ closedBall (groupDiff n) U (2*dyadicRadius h) →
    |∫ x, g x * conv μ (dilated s (dyadicRadius j) H) x ∂μ| ≤
      D * charge s G.J G.e h j U := by
  let M := B + P + Q
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨D,hD,hpair⟩ := pair_estimates k n hs hC hA hM
  refine ⟨D,hD,?_⟩
  intro μ hμ p R a b G h hh U hu hU j hj H hH ho g hg hsub
  have : μ.Regular := hμ.regular
  have hjh := (Finset.mem_Ico.mp hj).1
  have ht := dyadic_pos j
  have hr := dyadic_pos h
  have hle := Retained.radius_anti hjh
  have hc := hH.block.smooth.continuous
  have hK := compact_of_gauge_support hH.vanish
  have hk := HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall_group _ _) hsub
  have htest := hpair μ hμ H (hH.block.mono (by unfold M; linarith)) hH.odd hH.vanish ho
    _ _ ht hle g (hg.mono hr le_rfl hQ.le (by unfold M; linarith))
  let W (l : ℤ) := ∑ V ∈ near G.J h l U, dyadicRadius l ^ s * G.e l V
  let F (l : ℤ) := ∫ x, ∫ y, transport s (dyadicRadius l) (dyadicRadius j) g H x y ∂μ ∂μ
  have hmem (l) (hl : l ∈ Finset.Icc h j) : l ∈ Finset.Ico a b := by
    simp only [Finset.mem_Ico, Finset.mem_Icc] at hh hj hl ⊢
    omega
  have hnn (l) (hl : l ∈ Finset.Ico a b) (V) (hv : V ∈ near G.J h l U) :
      0 ≤ dyadicRadius l ^ s * G.e l V :=
    mul_nonneg (Real.rpow_nonneg (dyadic_pos l).le _) (G.nonneg l hl V (Finset.mem_filter.mp hv).1)
  unfold charge
  rw [← mul_assoc]
  refine telescope_bound (F := F) (W := W) hjh (by positivity)
    (transport_diagonal μ ht hc hK ho hg.continuous hk)
    (fun l hl => Finset.sum_nonneg (hnn l (hmem l hl))) ?_ ?_
  · have hbase := (htest U (G.centers h hh U hu).1 _ hr _ (G.nonneg h hh U hu)
      (G.fits h hh U hu)).1 rfl hsub
    have hm : U ∈ near G.J h h U :=
      Finset.mem_filter.mpr ⟨hu, by rw [(group_homogeneous n).diag, gauge_zero]; positivity⟩
    exact hbase.trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (hnn h hh) hm) (by positivity))
  · intro l hl
    have hl' := hmem l (Finset.Ico_subset_Icc_self hl)
    obtain ⟨hhl, hlj⟩ := Finset.mem_Ico.mp hl
    have ht' : dyadicRadius j ≤ dyadicRadius l / 2 := by
      rw [← odd_radius_half]
      exact Retained.radius_anti (by omega)
    unfold F W
    rw [odd_radius_half, transport_partition G hμ hh hl' hhl ht ht' hu hU hg hsub hc hH.vanish,
      Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
    intro V hv
    have hv' : V ∈ G.J l := (Finset.mem_filter.mp hv).1
    exact (htest V (G.centers l hl' V hv').1 _ (dyadic_pos l) _ (G.nonneg l hl' V hv')
      (G.fits l hl' V hv')).2 ht' (Retained.radius_anti hhl) (G.θ l V)
      ((G.test l hl' V hv').mono (dyadic_pos l) le_rfl hB.le (by unfold M; linarith))
      (G.slice hl' hv')


end Parabolic.Odd.Heis
