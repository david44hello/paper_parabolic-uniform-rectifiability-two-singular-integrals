-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.GroupScalar

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic
open scoped Classical
/-- The primitive and its central derivative both cancel on each time fiber. -/
structure FiberPair (d : ℕ) where
  P : Point d → ℝ
  H : Point d → ℝ
  prim : FiberProfile P
  part : FiberProfile H
  deriv : ∀ x t, HasDerivAt (fun u => P (x,u)) (H (x,t)) t

namespace FiberPair
variable {d n k N : ℕ} {s r B A e C : ℝ} {J : Finset (Point (n+n))}
  {θ τ : Point (n+n) → Point (n+n) → ℝ} {U y : Point (n+n)}
  {E : Set (Point (n+n))} {μ : Measure (Point (n+n))}

theorem piece_deriv (D : FiberPair d) (s : ℝ) (r : ℝ) (x : Space d) (t : ℝ) :
    HasDerivAt (fun u => dilated s r D.P (x,u))
      (dilated s r D.H (x,t) / r^2) t := by
  have h := ((D.deriv (r⁻¹ • x) (r⁻¹ ^ 2 * t)).comp t
    ((hasDerivAt_id' t).const_mul (r⁻¹ ^ 2))).const_mul (r^(-s))
  simpa only [Function.comp_def, dilated, scale, div_eq_mul_inv,
    inv_pow, mul_one, mul_assoc] using h

/-- The central derivative acts on the entire annular primitive,
including the cutoff. Both sides are convolutions against the same measure. -/
theorem conv_deriv (D : FiberPair (n+n)) {μ : Measure (Point (n+n))} [IsLocallyFiniteMeasure μ]
    (s : ℝ) (hr : 0 < r) (x : Space (n+n)) (t : ℝ) :
    HasDerivAt (fun u => groupConv μ (dilated s r D.P) (x,u))
      (groupConv μ (dilated s r D.H) (x,t) / r^2) t := by
  have hp := D.prim
  have hq := D.part
  have h := derivative_groupConv (μ := μ) (G := fun z => dilated s r D.H z / r^2)
    (hp.continuous s r) (hp.compact s hr) ((hq.continuous s r).div_const _)
    ((hq.compact s hr).comp_left (g := fun a : ℝ => a / r^2) (zero_div _))
    (D.piece_deriv s r) x t
  simpa only [groupConv, integral_div] using h

def localized (D : FiberPair (n+n)) (μ : Measure (Point (n+n))) (s r : ℝ)
    (θ τ : Point (n+n) → Point (n+n) → ℝ) (U x : Point (n+n)) : ℝ :=
  θ U x * groupConv μ (dilated s r D.H) x +
  τ U x * groupConv μ (dilated s r D.P) x

theorem fiber_support (D : FiberPair (n+n)) (h : TimePartition (groupDiff n) J E r B N θ τ)
    (hu : U ∈ J) (μ : Measure (Point (n+n))) (s : ℝ) :
    tsupport (D.localized μ s r θ τ U) ⊆ closedBall (groupDiff n) U (2*r) :=
  h.multiply_support hu _ _

theorem fiber_plane_zero (D : FiberPair (n+n)) [IsLocallyFiniteMeasure μ]
    (h : TimePartition (groupDiff n) J E r B N θ τ) (hu : U ∈ J) (s : ℝ) (hr : 0 < r)
    (hc : Continuous (D.localized μ s r θ τ U))
    (a : Space (n+n)) (L : Space k →ₗᵢ[ℝ] Space (n+n)) :
    (∫ p, D.localized μ s r θ τ U p ∂verticalVolume a L) = 0 := by
  let F := groupConv μ (dilated s r D.P)
  let G := groupConv μ (dilated s r D.H)
  let g := fun p => θ U p * F p * r^2
  have hcb := compact_group_ball U (show 0 < 2*r by positivity)
  have hs : HasCompactSupport (D.localized μ s r θ τ U) :=
    hcb.of_isClosed_subset (isClosed_tsupport _) (D.fiber_support h hu μ s)
  have hg : HasCompactSupport g := by
    refine HasCompactSupport.of_support_subset_isCompact hcb ?_
    intro x hx
    have ht : θ U x ≠ 0 := by
      intro hzero
      apply hx
      simp [g,hzero]
    exact (h.support U hu).1 (subset_tsupport _ ht)
  apply vertical_derivative_zero a L hc hs hg
  intro x t
  have hd := ((h.time U hu (x,t)).mul (D.conv_deriv (μ := μ) s hr x t)).mul_const (r^2)
  have he : (τ U (x,t) / r^2 * F (x,t) + θ U (x,t) * (G (x,t) / r^2)) * r^2 =
      D.localized μ s r θ τ U (x,t) := by
    change _ = θ U (x,t) * G (x,t) + τ U (x,t) * F (x,t)
    field_simp
    ring
  rw [← he]
  exact hd

/-- Use the same point and plane a second time. The derivative integrates
to zero on that plane, and its Lipschitz bound already contains one
factor of the fitting error. -/
theorem fiber_mean (D : FiberPair (n+n)) [IsLocallyFiniteMeasure μ]
    (h : TimePartition (groupDiff n) J E r B N θ τ) (hu : U ∈ J)
    (hr : 0 < r) (hy : y ∈ ball (groupDiff n) U r)
    (hfit : Inputs.PlaneFit (groupDiff n) μ k s y r e)
    (ha : 0 ≤ A) (he : 0 ≤ e)
    (hl : ∀ x y, |D.localized μ s r θ τ U x - D.localized μ s r θ τ U y| ≤
      A * e / r * gauge (groupDiff n x y)) :
    |∫ p, D.localized μ s r θ τ U p ∂μ| ≤ A * r^s * e^2 := by
  have hc := NetPartition.continuous_of_gauge_lip (group_homogeneous n) hl
  have hsub := D.fiber_support h hu μ s
  have hs : HasCompactSupport (D.localized μ s r θ τ U) :=
    (compact_group_ball U (by positivity : 0 < 2*r)).of_isClosed_subset (isClosed_tsupport _) hsub
  have hsub' : tsupport (D.localized μ s r θ τ U) ⊆ ball (groupDiff n) y (100*r) := by
    intro x hx
    have hu' : gauge (groupDiff n U x) ≤ 2*r := hsub hx
    have hy' : gauge (groupDiff n U y) < r := hy
    refine (group_triangle n y U x).trans_lt ?_
    rw [gauge_groupDiff_comm y U]
    linarith
  refine (hfit.integral_le (by positivity) hc hs hsub' hl
    (D.fiber_plane_zero h hu s hr hc)).trans_eq ?_
  rw [Real.rpow_add_one hr.ne']
  field_simp

/-- Simultaneous single-ball estimates for a piece and its primitive. -/
theorem compare (pair : FiberPair (n+n)) (s : ℝ) (B : ℝ) (N : ℕ) :
    let δ := groupDiff n
    ∃ D : ℝ, 0 < D ∧ ∀ (μ : Measure (Point (n+n))) [IsLocallyFiniteMeasure μ]
      (k : ℕ) (r e : ℝ), 0 < r → 0 ≤ e → ∀ U y, y ∈ ball δ U r →
      Inputs.PlaneFit δ μ k s y r e →
      ∀ (J : Finset (Point (n+n))) (E : Set (Point (n+n))) (θ τ : Point (n+n) → Point (n+n) → ℝ),
        TimePartition δ J E r B N θ τ → U ∈ J →
        let H := pair.localized μ s r θ τ U
        (∀ x, |H x| ≤ D * e) ∧
        (∀ x y, |H x - H y| ≤ D * e / r * gauge (δ x y)) ∧
        |∫ x, H x ∂μ| ≤ D * r^s * e^2 := by
  intro δ
  obtain ⟨A,hA,ha⟩ := (pair.prim).compare s
  obtain ⟨A',hA',ha'⟩ := (pair.part).compare s
  have hmax := add_pos hA hA'
  have hd := TimePartition.multiplyConstant_pos hmax B N
  refine ⟨_,hd,?_⟩
  intro μ _ k r e hr he U y hy hfit J E θ τ h hu H
  obtain ⟨hf,hfl⟩ := ha μ k r e hr U y hy hfit
  obtain ⟨hg,hgl⟩ := ha' μ k r e hr U y hy hfit
  have h₁ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (a := A) hA'.le) he
  have h₂ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (a := A') hA.le) he
  obtain ⟨_,hsize,hlip⟩ := h.local_multiply hu hr hmax he
    (F := groupConv μ (dilated s r pair.P))
    (G := groupConv μ (dilated s r pair.H))
    (fun x hx => (hf x hx).trans h₁) (fun x hx => (hg x hx).trans h₂)
    (fun x hx z hz => (hfl x hx z hz).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right h₁ hr.le) (gauge_nonneg _)))
    (fun x hx z hz => (hgl x hx z hz).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right h₂ hr.le) (gauge_nonneg _)))
  exact ⟨hsize,hlip,pair.fiber_mean h hu hr hy hfit hd.le he hlip⟩

/-- The coefficient is capped before centering. The cap uses the trivial
zero-density competitor and the actual growth constant of the measure. -/
theorem prepare (pair : FiberPair (n+n)) (hs : 0 < s) (hC : 0 < C) (B : ℝ) (N : ℕ) :
    let δ := groupDiff n
    ∃ W : ℝ, 0 < W ∧ ∀ W' ≥ W, ∀ μ : Measure (Point (n+n)), ADR δ s C μ →
      ∀ (k : ℕ) (r e : ℝ), 0 < r → Below δ μ r → 0 ≤ e →
      ∀ U ∈ μ.support, ∀ y ∈ μ.support ∩ ball δ U r,
      Inputs.PlaneFit δ μ k s y r e →
      ∀ (J : Finset (Point (n+n))) (E : Set (Point (n+n))) (θ τ : Point (n+n) → Point (n+n) → ℝ),
        TimePartition δ J E r B N θ τ → U ∈ J →
        let H := pair.localized μ s r θ τ U
        RecenterData δ μ U (closedBall δ U (2*r)) s W' r (min e 1)
          (∫ x, H x ∂μ) H (normalizedZeta δ μ U r) := by
  intro δ
  obtain ⟨T,hT,hcap⟩ := exists_planeFit_cap_of_adr n hs.le hC
  obtain ⟨D,hD,hbound⟩ := pair.compare s B N
  obtain ⟨W,hW,hZ⟩ := (group_homogeneous n).exists_recenterData (group_triangle n)
    gauge_groupDiff_comm hs.le hC (D * T^2)
  refine ⟨W,hW,?_⟩
  intro W' hW' μ hμ k r e hr hb he U hu y hy hfit J E θ τ h hU H
  have := hμ.regular
  have ht := zero_lt_one.trans_le hT
  have hm := le_min he zero_le_one
  have hf := hcap μ hμ y hy.1 r hr e he k hfit
  obtain ⟨hsize,hlip,hmean⟩ := hbound μ k r _ hr (mul_nonneg ht.le hm) U y hy.2 hf J E θ τ h hU
  have hc : Continuous H := NetPartition.continuous_of_gauge_lip (group_homogeneous n) hlip
  have hle : D * (T * min e 1) ≤ D * T^2 * min e 1 := by
    rw [← mul_assoc, sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right ht.le hT) hD.le) hm
  refine hZ W' hW' μ hμ U hu r hr hb _ ⟨hm,min_le_right _ _⟩ H hc.measurable
    (fun _ hx => (pair.fiber_support h hU μ s) (subset_tsupport H hx))
    (fun x => (hsize x).trans hle)
    (fun x z => (hlip x z).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hle hr.le) (gauge_nonneg _))) ?_
  exact hmean.trans_eq (by ring)

/-- Section 3 local testing for the time derivative of a fiberwise cancelling primitive.
This includes the endpoint k = 0. -/
theorem retained (pair : FiberPair (n+n)) (cuts : ℤ → Point (n+n) → ℝ)
    (step : ∀ i, dilated s (dyadicRadius i) pair.H = cuts (i+1) - cuts i) {S : Set (Measure (Point (n+n)))} {M : ℝ}
    (hc : Inputs.Cao43_44On n k S) (hn : 0 < n) (hk : k < n+n)
    (hs : s = (k:ℝ)+2) (hC : 0 < C) (hM : 0 < M) :
    ∃ L W : ℝ, 1000 ≤ L ∧ 0 < W ∧ ∀ μ ∈ S, ADR (groupDiff n) s C μ →
      Square (groupDiff n) μ s k M → RetainedTest (groupDiff n) μ cuts s L W := by
  have hp : 0 < s := by rw [hs]; positivity
  obtain ⟨L,A,B,N,hL,hA,_,hfit⟩ := group_fitted_partition hc hn hk hs hC hM
  obtain ⟨D,hD,hdata⟩ := pair.prepare hp hC B N
  obtain ⟨G,_,hg⟩ := (group_homogeneous n).upper_growth hp.le hC
  let Q := max D (max A G)
  have hd : D ≤ Q := le_max_left _ _
  have hq : 0 < Q := hD.trans_le hd
  have ha : A ≤ Q := le_trans (le_max_left _ _) (le_max_right _ _)
  have hG : G ≤ Q := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨L, recenterConstant Q N,hL,by unfold recenterConstant; positivity,?_⟩
  intro μ hmem hμ hS p hcenter R hR hdiam I hI
  obtain ⟨J,θ,τ,a,haU,hov,ht,hcost⟩ := hfit μ hmem hμ hS p hcenter R hR hdiam I
    (fun i hi => ⟨(hI i hi).1.trans (by linarith),(hI i hi).2⟩)
  let δ := groupDiff n
  let T := fun i U => closedBall δ U (2 * dyadicRadius i)
  let F := fun i => pair.localized μ s (dyadicRadius i) (θ i) (τ i)
  let E := fun i U => ∫ x, F i U x ∂μ
  let Z := fun i U => normalizedZeta δ μ U (dyadicRadius i)
  let b := fun i U => min (a i U) 1
  have h (i : ℤ) (hi : i ∈ I) (U) (hu : U ∈ J i) :
      RecenterData δ μ U (T i U) s Q (dyadicRadius i) (b i U) (E i U) (F i U) (Z i U) := by
    obtain ⟨hU,hpos,y,hy,hf⟩ := haU i hi U hu
    have hb := (hI i hi).2.mono (le_mul_of_one_le_left (dyadic_pos i).le (by linarith))
    exact hdata Q hd μ hμ k _ _ (dyadic_pos i) hb hpos U hU.1 y hy hf _ _ _ _ (ht i hi) hu
  have henergy : (∑ i ∈ I, ∑ U ∈ J i, (dyadicRadius i)^s * (b i U)^2) ≤ Q * R^s := by
    refine le_trans ?_ (hcost.trans (mul_le_mul_of_nonneg_right ha (by positivity)))
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun U hU => ?_
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (le_min (haU i hi U hU).2.1 zero_le_one) (min_le_left _ _) 2)
      (Real.rpow_nonneg (dyadic_pos i).le _)
  have hmass := (hg μ hμ p hcenter R hR).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hG (Real.rpow_nonneg hR.le s)))
  have hj := recenter_local_test (T := T) (F := F) (N := N) hq.le
    (Real.rpow_pos_of_pos hR s) h hov henergy hmass
  refine le_trans (le_of_eq (integral_congr_ae ?_)) hj
  have hmeas : MeasurableSet (ball δ p R) :=
    measurableSet_gauge_mem (measurable_uncurry_groupDiff n) measurableSet_Iio p
  filter_upwards [ae_restrict_mem hmeas, ae_restrict_of_ae (Measure.support_mem_ae (μ := μ))]
    with x hx hx'
  apply congrArg abs
  refine Finset.sum_congr rfl fun i hi => ?_
  have hmem : x ∈ μ.support ∩ closedBall δ p R :=
    ⟨hx',(show gauge (δ p x) < R from hx).le⟩
  rw [← step i]
  exact ((ht i hi).sum_multiply
    (groupConv μ (dilated s (dyadicRadius i) pair.P))
    (groupConv μ (dilated s (dyadicRadius i) pair.H)) hmem).symm


end FiberPair

end Parabolic
