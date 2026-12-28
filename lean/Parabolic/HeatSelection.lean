-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeatMax
public import Parabolic.HeatWindow
public import Parabolic.GoodSet
public import Parabolic.GoodCenters
public import Parabolic.DensityBalls
public import Parabolic.Descent

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section
namespace Parabolic
variable {d : ℕ} {s M C : ℝ} {μ : Measure (Point d)}

/-- A positive compact part of the initial ball on which one constant
controls every small continuous annular test. -/
theorem good_heat_set (hh : Inputs.HLYY11i (groupDiff d)) (hd : 0 < d)
    (hs : 0 < s) (hM : 0 < M) (hμ : ADR par s C μ) (hz : 0 ∈ μ.support)
    (h : Annular par μ (evenHeat s) M) :
    ∃ (D : ℝ) (K : Set (Point d)), 0 < D ∧ IsCompact K ∧
      K ⊆ μ.support ∩ ball par 0 (1/4) ∧ 0 < μ K ∧
      ∀ x ∈ K, ∀ a b : ℝ, 0 < a → a < b → b ≤ 1/2 → ∀ e : Space d,
        |∫ q, heatTest s a b e (par q x) ∂μ| ≤ D * ‖e‖ := by
  obtain ⟨_,_,hmax⟩ := evenHeat_maximal hh hd hs hM hμ h
  obtain ⟨N,_,K,hK,hsub,hpos,ht⟩ := evenHeat_good_set hμ.regular hz hmax
  obtain ⟨A,hA,hg⟩ := par_homogeneous.growth_all (d := d) gauge_par_comm par_triangle
    hs.le hμ.positive
  obtain ⟨D,hD,hbound⟩ := heatTest_bound_of_Ioc hs hA (hg μ hμ) (2*N)
  exact ⟨D,K,hD,hK,hsub,hpos,fun x hx =>
    hbound x (fun a b ha _ hb => (ht x hx).2 a b ha hb)⟩

/-- Blow up balls filled by good centers. Their complement tends to zero
in mass on each compact region, so every support point of the limit is
approximated by good centers. -/
theorem select_heat_limit (hh : Inputs.HLYY11i (groupDiff d)) (hd : 0 < d)
    (hs : 0 < s) (hM : 0 < M) (hμ : ADR par s C μ) (hz : 0 ∈ μ.support)
    (h : Annular par μ (evenHeat s) M) :
    ∃ (p : ℕ → Point d) (r : ℕ → ℝ) (ν : Measure (Point d)) (D : ℝ),
      (∀ j, p j ∈ μ.support ∩ ball par 0 (1/4)) ∧ (∀ j, 0 < r j) ∧ Tendsto r atTop (𝓝 0) ∧
      Inputs.WeakOn (fun j => normalizeMeasure par s μ (p j) (r j)) ν univ ∧
      ADR par s C ν ∧ 0 ∈ ν.support ∧ (∀ R, Below par ν R) ∧ 0 < D ∧ HeatControl ν s D := by
  obtain ⟨D,K,hD,hK,hsub,hpos,hgood⟩ := good_heat_set hh hd hs hM hμ hz h
  obtain ⟨p,r,hp,hr,ht,hbad⟩ := hμ.density_balls hs hK hpos
  let ρ := fun j => normalizeMeasure par s μ (p j) (r j)
  have ha (j : ℕ) : ADR par s C (ρ j) := hμ.normalize par_homogeneous _ (hr j)
  have hzero (j : ℕ) : 0 ∈ (ρ j).support :=
    par_homogeneous.zero_mem_support_normalizeMeasure (hr j) s (hsub (hp j)).1
  obtain ⟨ν,φ,hφ,hw,hν,hz',hdiam,_⟩ :=
    global_normalized_subsequence hs ha hzero (hμ.diameters_grow p hr ht)
  refine ⟨p ∘ φ,r ∘ φ,ν,D,fun i => hsub (hp (φ i)),fun i => hr (φ i),
    ht.comp hφ.tendsto_atTop,hw,hν,hz',hdiam,hD,?_⟩
  let G := fun i => normalizeMap par (p (φ i)) (r (φ i)) '' K
  refine HeatControl.weak_limit_good_centers (G := G) hs
    (fun i => ha (φ i)) hν.regular hw ?_ ?_ ?_ ?_
  · intro i
    exact hK.image (par_homogeneous.continuous_normalizeMap _ _)
  · intro i
    exact ⟨_,mem_image_of_mem _ (hp (φ i))⟩
  · intro R hR
    exact (hbad R hR).comp hφ.tendsto_atTop
  intro a b ha' hab e
  have hsmall : Tendsto (fun i => r (φ i)*b) atTop (𝓝 0) := by
    simpa using (ht.comp hφ.tendsto_atTop).mul_const b
  filter_upwards [hsmall.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)] with i hi
  rintro _ ⟨x,hx,rfl⟩
  have he := heatTest_normalize hs ha' b e μ (hr (φ i)) (p (φ i)) x
  exact (congrArg abs he).trans_le (hgood x hx _ _ (mul_pos (hr _) ha')
    (mul_lt_mul_of_pos_left hab (hr _)) hi.le e)

end Parabolic
