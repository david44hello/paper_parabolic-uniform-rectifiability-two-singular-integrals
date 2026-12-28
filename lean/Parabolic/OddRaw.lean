-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddBlock
public import Parabolic.CutPrimitive
public import Parabolic.HeatRadial

@[expose] public section
open Set Filter
open scoped ContDiff Topology
noncomputable section
namespace Parabolic.Odd

variable {d : ℕ} {s r : ℝ} {B : ℕ → ℝ} {K : Point d → ℝ}

theorem raw_zero (s r : ℝ) (K : Point d → ℝ) (z : Point d)
    (hz : gauge z ≤ 1/2 ∨ 2 ≤ gauge z) : raw s r K z = 0 := by
  let H := fun w => r ^ s * K (scale r w)
  rcases hz with hin | hout
  · exact CutPrimitive.piece_inside H z hin
  · exact CutPrimitive.piece_outside H z hout

theorem raw_tsupport (s r : ℝ) (K : Point d → ℝ) :
    tsupport (raw s r K) ⊆ {z | gauge z ∈ Icc (1/2) 2} := by
  refine closure_minimal ?_ (isCompact_odd_annulus d).isClosed
  intro z hz
  exact ⟨le_of_not_gt fun h => hz (raw_zero s r K z (.inl h.le)),
    le_of_not_gt fun h => hz (raw_zero s r K z (.inr h.le))⟩

private theorem scale_ne_zero (hr : 0 < r) {z : Point d} (hz : z ≠ 0) : scale r z ≠ 0 := by
  intro he
  have h := scale_inv_scale hr z
  rw [he] at h
  exact hz (h.symm.trans (by simp [scale]))

theorem raw_spatialOdd (hK : OddClass s B K) (hr : 0 < r) : spatialOdd (raw s r K) := by
  intro x t
  have hg : gauge (-x, t) = gauge (x, t) := by simp [gauge]
  by_cases h : (x,t) = (0 : Point d)
  · have h0 : gauge (x,t) ≤ 1/2 := by rw [h, gauge_zero]; norm_num
    rw [raw_zero s r K _ (.inl (hg.trans_le h0)), raw_zero s r K _ (.inl h0), neg_zero]
  have he := hK.1 (r • x) (r ^ 2 * t) (scale_ne_zero hr h)
  simp only [raw, hg, scale, smul_neg, he, mul_neg]

private theorem smooth_scaled_kernel (hK : OddClass s B K) (hr : 0 < r) :
    ContDiffOn ℝ ∞ (fun w => r ^ s * K (scale r w)) ({0}ᶜ : Set (Point d)) := by
  have hsc : ContDiff ℝ ∞ (scale r : Point d → Point d) := by unfold scale; fun_prop
  have hm : MapsTo (scale r) ({0}ᶜ : Set (Point d)) {0}ᶜ := fun _ hz => scale_ne_zero hr hz
  exact contDiffOn_const.mul (hK.2.1.comp hsc.contDiffOn hm)

private theorem smooth_shellCut (d : ℕ) :
    ContDiffOn ℝ ∞ (fun z : Point d => shellCut (gauge z)) ({0}ᶜ : Set (Point d)) := by
  intro z hz
  have hpos := (gauge_nonneg z).lt_of_ne (Ne.symm (mt (gauge_eq_zero_iff z).mp hz))
  have hg := CutPrimitive.smooth_gauge hpos
  exact ((contDiff_χ.contDiffAt.comp z (contDiffAt_const.mul hg)).sub
    (contDiff_χ.contDiffAt.comp z hg)).contDiffWithinAt

theorem raw_smooth (hK : OddClass s B K) (hr : 0 < r) : ContDiff ℝ ∞ (raw s r K) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z = 0
  · subst z
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_gauge.tendsto (0 : Point d)).eventually_lt_const
      (show gauge (0 : Point d) < 1/2 by rw [gauge_zero]; norm_num)] with w hw
    exact raw_zero s r K w (.inl hw.le)
  have hc := (smooth_shellCut d).mul (smooth_scaled_kernel hK hr)
  exact hc.contDiffAt (isOpen_compl_singleton.mem_nhds hz)

private theorem annulus_ne_zero {z : Point d} (hz : gauge z ∈ Icc (1 / 2) 2) :
    z ∈ ({0}ᶜ : Set (Point d)) := by
  change z ≠ 0
  rintro rfl
  have h := hz.1
  norm_num [gauge_zero] at h

/-- Each derivative of the cut block has a bound uniform in the kernel and scale. -/
theorem raw_derivative_bound (d : ℕ) (s : ℝ) (B : ℕ → ℝ) (j : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : Point d → ℝ, OddClass s B K → ∀ r : ℝ, 0 < r →
      ∀ z, ‖iteratedFDeriv ℝ j (raw s r K) z‖ ≤ C := by
  choose C hC using fun i : ℕ => odd_annulus_derivative_bound (smooth_shellCut d) i
  let M := ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * |C i| * |B (j-i)|
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => by positivity
  refine ⟨M + 1, by positivity, ?_⟩
  intro K hK r hr z
  by_cases hz : gauge z ∈ Icc (1 / 2) 2
  · have h₀ := annulus_ne_zero hz
    have hopen : IsOpen ({0}ᶜ : Set (Point d)) := isOpen_compl_singleton
    have hmul := norm_iteratedFDerivWithin_mul_le (smooth_shellCut d)
      (smooth_scaled_kernel hK hr) hopen.uniqueDiffOn h₀ (n := j) (by simp)
    have he (i : ℕ) (f : Point d → ℝ) :
        iteratedFDerivWithin ℝ i f {0}ᶜ z = iteratedFDeriv ℝ i f z :=
      iteratedFDerivWithin_of_isOpen i hopen h₀
    simp_rw [he] at hmul
    refine hmul.trans (le_trans ?_ (le_add_of_nonneg_right zero_le_one : M ≤ M + 1))
    refine Finset.sum_le_sum fun i _ => ?_
    have hc := (hC i z hz).trans (le_abs_self _)
    have hb := (hK.2.2 (j-i) r hr z hz).trans (le_abs_self _)
    exact mul_le_mul (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)) hb
      (norm_nonneg _) (by positivity)
  · have hzero : iteratedFDeriv ℝ j (raw s r K) z = 0 := by
      by_contra hn
      exact hz (raw_tsupport s r K
        (support_iteratedFDeriv_subset (𝕜 := ℝ) (f := raw s r K) j hn))
    rw [hzero, norm_zero]
    positivity

theorem raw_bounds (d : ℕ) (s : ℝ) (B : ℕ → ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ K : Point d → ℝ, OddClass s B K → ∀ r : ℝ, 0 < r →
      SmoothBlock A (raw s r K) ∧ spatialOdd (raw s r K) ∧
      (∀ z, gauge z ≤ 1 / 2 ∨ 2 ≤ gauge z → raw s r K z = 0) := by
  obtain ⟨A₀, h₀, H₀⟩ := raw_derivative_bound d s B 0
  obtain ⟨A₁, h₁, H₁⟩ := raw_derivative_bound d s B 1
  obtain ⟨A₂, h₂, H₂⟩ := raw_derivative_bound d s B 2
  refine ⟨A₀ + A₁ + A₂, by positivity, ?_⟩
  intro K hK r hr
  refine ⟨⟨raw_smooth hK hr, ?_, ?_, ?_⟩, raw_spatialOdd hK hr, raw_zero s r K⟩
  · intro z
    have h := H₀ K hK r hr z
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    exact h.trans (by linarith)
  · intro z
    rw [← norm_iteratedFDeriv_one]
    exact (H₁ K hK r hr z).trans (by linarith)
  · intro z
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact (H₂ K hK r hr z).trans (by linarith)

/-! The standard kernel bounds follow from orders zero and one alone. -/

private theorem gauge_smul_le (z : Point d) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    gauge (t • z) ≤ gauge z := by
  unfold gauge
  apply Real.sqrt_le_sqrt
  apply Real.sqrt_le_sqrt
  change ‖t • z.1‖ ^ 4 + 16 * (t * z.2) ^ 2 ≤ _
  rw [norm_smul, Real.norm_of_nonneg ht]
  refine add_le_add (pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_left (norm_nonneg _) ht') 4) ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ ht ht')) (by norm_num)

/-- Ordinary straight segments from the unit sphere of parabolic length at
most one half stay inside the annulus on which the derivative bounds hold. -/
private theorem segment_annulus {x y : Point d} (hx : gauge x = 1)
    (hy : gauge (par x y) ≤ 1 / 2) {z : Point d} (hz : z ∈ segment ℝ x y) :
    gauge z ∈ Icc (1 / 2) 2 := by
  have hdist : gauge (par x z) ≤ 1 / 2 := by
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
    have hax : x - a • x = b • x := by
      rw [sub_eq_iff_eq_add, ← add_smul, add_comm b a, hab, one_smul]
    have he : par x (a • x + b • y) = b • par x y := by
      rw [par, sub_add_eq_sub_sub, hax, par, smul_sub]
    rw [he]
    exact (gauge_smul_le _ hb (by linarith only [ha, hab])).trans hy
  have hl := par_triangle x z 0
  have hu := par_triangle z x 0
  rw [gauge_par_comm z x] at hu
  simp only [par, sub_zero] at hl hu hdist
  constructor <;> linarith only [hx, hdist, hl, hu]

private theorem scaled_pair_bound (hK : OddClass s B K) (hr : 0 < r)
    {x y : Point d} (hx : gauge x = 1) (hy : gauge (par x y) ≤ 1 / 2) :
    let F := fun w => r ^ s * K (scale r w)
    ‖F x‖ ≤ B 0 ∧ ‖F x - F y‖ ≤ B 1 * gauge (par x y) := by
  intro F
  have hz := hK.2.2 0 r hr x (by rw [hx]; norm_num)
  rw [norm_iteratedFDeriv_zero] at hz
  refine ⟨hz, ?_⟩
  have hd (z) (hz : z ∈ segment ℝ x y) : DifferentiableAt ℝ F z :=
    ((smooth_scaled_kernel hK hr).contDiffAt
      (isOpen_compl_singleton.mem_nhds (annulus_ne_zero (segment_annulus hx hy hz)))).differentiableAt
        (by simp)
  have hb (z) (hz : z ∈ segment ℝ x y) : ‖fderiv ℝ F z‖ ≤ B 1 := by
    rw [← norm_iteratedFDeriv_one]
    exact hK.2.2 1 r hr z (segment_annulus hx hy hz)
  have hB : 0 ≤ B 1 := (norm_nonneg _).trans (hb x (left_mem_segment ℝ x y))
  have hmv := (convex_segment x y).norm_image_sub_le_of_norm_fderiv_le hd hb
    (right_mem_segment ℝ x y) (left_mem_segment ℝ x y)
  exact hmv.trans (mul_le_mul_of_nonneg_left
    (HeatRadial.norm_le_gauge (par x y) (hy.trans (by norm_num))) hB)

private theorem kernel_pair_bound (hK : OddClass s B K) {A : ℝ}
    (h₀ : B 0 ≤ A) (h₁ : B 1 ≤ A) (u v : Point d) (hu : 0 < gauge u)
    (hv : gauge (par u v) ≤ gauge u / 2) :
    ‖K u‖ ≤ A * gauge u ^ (-s) ∧
    ‖K u - K v‖ ≤ A * gauge (par u v) * gauge u ^ (-s - 1) := by
  let R := gauge u
  let F := fun w => R ^ s * K (scale R w)
  have hR : 0 < R := hu
  have hx : gauge (scale R⁻¹ u) = 1 := by
    rw [gauge_scale (inv_pos.mpr hR)]
    exact inv_mul_cancel₀ hR.ne'
  have hd : gauge (par (scale R⁻¹ u) (scale R⁻¹ v)) = R⁻¹ * gauge (par u v) := by
    rw [par_homogeneous.dilate, gauge_scale (inv_pos.mpr hR)]
  have hy : gauge (par (scale R⁻¹ u) (scale R⁻¹ v)) ≤ 1 / 2 := by
    rw [hd, inv_mul_le_iff₀ hR, mul_one_div]
    exact hv
  obtain ⟨hsize, hdiff⟩ := scaled_pair_bound hK hR hx hy
  have recover (w : Point d) : K w = R ^ (-s) * F (scale R⁻¹ w) := by
    unfold F
    rw [scale_scale_inv hR, ← mul_assoc, ← Real.rpow_add hR, neg_add_cancel,
      Real.rpow_zero, one_mul]
  have hp : 0 < R ^ (-s) := Real.rpow_pos_of_pos hR _
  constructor
  · rw [recover u, norm_mul, Real.norm_of_nonneg hp.le, mul_comm]
    exact mul_le_mul_of_nonneg_right (hsize.trans h₀) hp.le
  · rw [recover u, recover v, ← mul_sub, norm_mul, Real.norm_of_nonneg hp.le]
    calc
      _ ≤ R ^ (-s) * (A * gauge (par (scale R⁻¹ u) (scale R⁻¹ v))) :=
        mul_le_mul_of_nonneg_left (hdiff.trans
          (mul_le_mul_of_nonneg_right h₁ (gauge_nonneg _))) hp.le
      _ = A * gauge (par u v) * R ^ (-s - 1) := by
        rw [hd, Real.rpow_sub_one hR.ne']
        ring

/-- A common bound for the first two entries of the class suffices for
the size estimate and both differences of the two-point kernel. -/
theorem standardKernel_of_le (hK : OddClass s B K) {A : ℝ}
    (h₀ : B 0 ≤ A) (h₁ : B 1 ≤ A) : Inputs.StandardKernel par s A K := by
  refine ⟨hK.measurable, ?_⟩
  intro x y z hxy hxz
  have hl := par_homogeneous.translate x z y
  have hr : gauge (par (par y x) (par y z)) = gauge (par x z) := by
    rw [show par (par y x) (par y z) = par z x by unfold par; abel, gauge_par_comm]
  have h := kernel_pair_bound hK h₀ h₁ (par x y) (par z y) hxy (by rwa [hl])
  rw [hl] at h
  have h' := kernel_pair_bound hK h₀ h₁ (par y x) (par y z)
    (by rwa [gauge_par_comm y x]) (by rwa [hr, gauge_par_comm y x])
  rw [hr, gauge_par_comm y x] at h'
  exact ⟨h.1, h.2, h'.2⟩

theorem standardKernel (d : ℕ) (s : ℝ) (B : ℕ → ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ K : Point d → ℝ, OddClass s B K → Inputs.StandardKernel par s A K := by
  refine ⟨max 1 (max (B 0) (B 1)), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro K hK
  exact standardKernel_of_le hK ((le_max_left _ _).trans (le_max_right _ _))
    ((le_max_right _ _).trans (le_max_right _ _))

end Parabolic.Odd
