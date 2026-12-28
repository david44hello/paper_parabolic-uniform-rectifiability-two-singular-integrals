-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Normalize
public import Parabolic.Contact

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology Pointwise
noncomputable section
namespace Parabolic

variable {d k : ℕ} {s C ε r R e e' t : ℝ} {μ ν : Measure (Point d)}
  {ρ : ℕ → Measure (Point d)} {p y : Point d} {a : Space d} {V : Submodule ℝ (Space d)}

/-- A single strict flatness witness on a closed support ball. -/
def HasFlat (μ : Measure (Point d)) (k : ℕ) (ε : ℝ) : Prop :=
  ∃ y ∈ μ.support, ∃ r : ℝ, 0 < r ∧
    ∃ (a : Space d) (V : Submodule ℝ (Space d)), Module.finrank ℝ V = k ∧
      ∃ e : ℝ, e < ε * r ∧ ∀ q ∈ μ.support ∩ closedBall par y r, spatialDistance a V q ≤ e

/-- Compactness rules out violations on the moving closed balls. Passing
the center and the offending point to the limit together preserves the radius. -/
theorem eventually_flat_closedBall
    (hlim : ∀ σ : ℕ → ℕ, StrictMono σ → ∀ (q : ℕ → Point d) (z : Point d),
      (∀ j, q j ∈ (ρ (σ j)).support) → Tendsto q atTop (𝓝 z) → z ∈ ν.support)
    {x : ℕ → Point d} (hx : Tendsto x atTop (𝓝 p))
    (he : e < e')
    (hflat : ∀ q ∈ ν.support ∩ closedBall par p r, spatialDistance a V q ≤ e) :
    ∀ᶠ i in atTop, ∀ q ∈ (ρ i).support ∩ closedBall par (x i) r,
      spatialDistance a V q ≤ e' := by
  by_contra h
  have hb := eventually_closedBall_par_subset hx (lt_add_one r)
  obtain ⟨σ,hσ,hbad⟩ := extraction_of_frequently_atTop ((not_eventually.mp h).and_eventually hb)
  have hq (j : ℕ) : ∃ q ∈ (ρ (σ j)).support ∩ closedBall par (x (σ j)) r,
      e' < spatialDistance a V q := by
    obtain ⟨q,hq⟩ := not_forall.mp (hbad j).1
    obtain ⟨hb,hv⟩ := not_imp.mp hq
    exact ⟨q,hb,lt_of_not_ge hv⟩
  choose q hq hviol using hq
  have hK (j) : q j ∈ closedBall par p (r+1) := (hbad j).2 (hq j).2
  obtain ⟨z,_,τ,hτ,ht⟩ := (isCompact_closedBall_par p (r+1)).isSeqCompact hK
  have hz := hlim (σ ∘ τ) (hσ.comp hτ) (q ∘ τ) z (fun j => (hq (τ j)).1) ht
  have hc := hx.comp (hσ.comp hτ).tendsto_atTop
  have hball : z ∈ closedBall par p r := by
    change gauge (p-z) ≤ r
    exact le_of_tendsto ((continuous_gauge.tendsto _).comp (hc.sub ht))
      (Eventually.of_forall fun j => (hq (τ j)).2)
  have hd : Continuous (spatialDistance a V) :=
    (Metric.continuous_infDist_pt _).comp (continuous_fst.sub continuous_const)
  have hge : e' ≤ spatialDistance a V z :=
    ge_of_tendsto ((hd.tendsto z).comp ht) (Eventually.of_forall fun j => (hviol (τ j)).le)
  exact he.not_ge (hge.trans (hflat z ⟨hz,hball⟩))

/-- One error, one radius and the original plane work simultaneously
for all sufficiently late measures, with centers converging to p. -/
theorem weakOn_flat_witness (hρ : ∀ i, ADR par s C (ρ i))
    (hd : ∀ R : ℝ, ∀ᶠ i in atTop, Below par (ρ i) R) (hν : ν.Regular)
    (hw : Inputs.WeakOn ρ ν univ) (hp : p ∈ ν.support) (he : e < ε*r)
    (hflat : ∀ q ∈ ν.support ∩ closedBall par p r, spatialDistance a V q ≤ e) :
    ∃ x : ℕ → Point d, (∀ i, x i ∈ (ρ i).support) ∧ Tendsto x atTop (𝓝 p) ∧
      ∃ e' : ℝ, e < e' ∧ e' < ε*r ∧
        ∀ᶠ i in atTop, ∀ q ∈ (ρ i).support ∩ closedBall par (x i) r,
          spatialDistance a V q ≤ e' := by
  obtain ⟨x,hx,ht⟩ := weakOn_support_approx_global hρ hν hw p hp
  obtain ⟨e',hle,hlt⟩ := exists_between he
  exact ⟨x,hx,ht,e',hle,hlt,eventually_flat_closedBall
    (weakOn_support_limit_global hρ hd hν hw) ht hle hflat⟩

/-- For a fixed tolerance, even the radius can be kept unchanged. -/
theorem HasFlat.eventually (hf : HasFlat ν k ε)
    (hρ : ∀ i, ADR par s C (ρ i))
    (hd : ∀ R : ℝ, ∀ᶠ i in atTop, Below par (ρ i) R) (hν : ν.Regular)
    (hw : Inputs.WeakOn ρ ν univ) :
    ∀ᶠ i in atTop, HasFlat (ρ i) k ε := by
  obtain ⟨p,hp,r,hr,a,V,hk,e,he,hflat⟩ := hf
  obtain ⟨x,hx,_,e',_,he',h⟩ := weakOn_flat_witness hρ hd hν hw hp he hflat
  filter_upwards [h] with i hi
  exact ⟨x i,hx i,r,hr,a,V,hk,e',he',hi⟩

/-- Half-radius transfer with the original and approximating centers, a
common plane and a single error. The doubled balls stay in a fixed box
in the gauge, independently of the approximation index. -/
theorem HasFlat.transfer (hf : HasFlat ν k ε)
    (hρ : ∀ i, ADR par s C (ρ i))
    (hd : ∀ R : ℝ, ∀ᶠ i in atTop, Below par (ρ i) R) (hν : ν.Regular)
    (hw : Inputs.WeakOn ρ ν univ) :
    ∃ p ∈ ν.support, ∃ r : ℝ, 0 < r ∧
      ∃ (a : Space d) (V : Submodule ℝ (Space d)), Module.finrank ℝ V = k ∧
        ∃ e : ℝ, e < ε*r ∧
          (∀ q ∈ ν.support ∩ closedBall par p r, spatialDistance a V q ≤ e) ∧
          ∃ x : ℕ → Point d, (∀ i, x i ∈ (ρ i).support) ∧ Tendsto x atTop (𝓝 p) ∧
            ∃ e' : ℝ, e' < 2*ε*(r/2) ∧
              ∀ᶠ i in atTop, closedBall par (x i) (2*(r/2)) ⊆ closedBall par p (2*r) ∧
                ∀ q ∈ (ρ i).support ∩ closedBall par (x i) (r/2), spatialDistance a V q ≤ e' := by
  obtain ⟨p,hp,r,hr,a,V,hk,e,he,hflat⟩ := hf
  obtain ⟨x,hx,ht,e',_,he',h⟩ := weakOn_flat_witness hρ hd hν hw hp he hflat
  refine ⟨p,hp,r,hr,a,V,hk,e,he,hflat,x,hx,ht,e',by linarith,?_⟩
  filter_upwards [h, eventually_closedBall_par_subset ht (show 2*(r/2) < 2*r by linarith)]
    with i hi hsub
  exact ⟨hsub,fun q hq => hi q ⟨hq.1,le_trans hq.2 (half_lt_self hr).le⟩⟩

/-- Spatial distance scales exactly, with no change to the direction
subspace. The base point of the affine plane is translated and dilated. -/
theorem spatialDistance_denormalizeMap (ht : 0 < t) (y : Point d)
    (a : Space d) (V : Submodule ℝ (Space d)) (q : Point d) :
    spatialDistance (y.1 + t • a) V (denormalizeMap par y t q) =
      t * spatialDistance a V q := by
  have hV : t • (V : Set (Space d)) = (V : Set (Space d)) := by
    ext v
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact V.smul_mem t hw
    · intro hv
      exact ⟨t⁻¹ • v,V.smul_mem _ hv,smul_inv_smul₀ ht.ne' v⟩
  have he : (denormalizeMap par y t q).1 - (y.1 + t • a) = t • (q.1 - a) := by
    simp only [denormalizeMap,par,scale,Prod.fst_sub,Prod.fst_neg,smul_sub]
    abel
  have hi := infDist_smul₀ t (V : Set (Space d)) (q.1-a)
  rw [hV,Real.norm_of_nonneg ht.le] at hi
  unfold spatialDistance
  rw [he]
  exact hi

/-- Pull a prescribed closed-ball witness through one normalization. -/
theorem pull_flat_witness (ht : 0 < t)
    (hp : p ∈ (normalizeMeasure par s μ y t).support)
    (hflat : ∀ q ∈ (normalizeMeasure par s μ y t).support ∩ closedBall par p r,
      spatialDistance a V q ≤ e) :
    denormalizeMap par y t p ∈ μ.support ∧
      ∀ q ∈ μ.support ∩ closedBall par (denormalizeMap par y t p) (t*r),
        spatialDistance (y.1 + t • a) V q ≤ t*e := by
  refine ⟨(par_homogeneous.mem_support_normalizeMeasure_iff par_invertibleTranslations
    ht s μ y p).mp hp,?_⟩
  rintro q ⟨hq,hb⟩
  have hb' : normalizeMap par y t q ∈ closedBall par p r := by
    have he := par_homogeneous.preimage_closedBall_normalizeMap ht y (denormalizeMap par y t p) r
    rw [par_invertibleTranslations.normalize_denormalize ht] at he
    rw [← he] at hb
    exact hb
  have h := hflat _ ⟨par_homogeneous.normalizeMap_mem_support ht s y hq,hb'⟩
  have hd := spatialDistance_denormalizeMap ht y a V (normalizeMap par y t q)
  rw [par_invertibleTranslations.denormalize_normalize ht] at hd
  rw [hd]
  exact mul_le_mul_of_nonneg_left h ht.le

theorem flat_closedBall_subset (h : gauge (par y p) + 2*r < R) :
    closedBall par p (2*r) ⊆ ball par y R := by
  intro q hq
  exact (par_triangle y p q).trans_lt ((add_le_add le_rfl hq).trans_lt h)

/-- For the final weak limit in the descent, strict clearance in the ambient
ball gives a common positive radius and one fixed affine plane. -/
theorem weakOn_flat_witness_inside (hρ : ∀ i, ADR par s C (ρ i))
    (hd : ∀ R : ℝ, ∀ᶠ i in atTop, Below par (ρ i) R) (hν : ν.Regular)
    (hw : Inputs.WeakOn ρ ν univ) (hp : p ∈ ν.support)
    (hin : gauge (par y p) + 2*r < R) (he : e < ε*r)
    (hflat : ∀ q ∈ ν.support ∩ closedBall par p r, spatialDistance a V q ≤ e) :
    ∃ x : ℕ → Point d, (∀ i, x i ∈ (ρ i).support) ∧ Tendsto x atTop (𝓝 p) ∧
      ∃ e' : ℝ, e' < ε*r ∧ ∀ᶠ i in atTop,
        gauge (par y (x i)) + 2*r < R ∧ closedBall par (x i) (2*r) ⊆ ball par y R ∧
        ∀ q ∈ (ρ i).support ∩ closedBall par (x i) r, spatialDistance a V q ≤ e' := by
  obtain ⟨x,hx,ht,e',_,he',h⟩ := weakOn_flat_witness hρ hd hν hw hp he hflat
  refine ⟨x,hx,ht,e',he',?_⟩
  have hc : Continuous (fun z : Point d => gauge (par y z) + 2*r) :=
    (continuous_gauge.comp (continuous_const.sub continuous_id)).add continuous_const
  filter_upwards [h, ((hc.tendsto p).comp ht).eventually_lt_const hin] with i hi hi'
  exact ⟨hi',flat_closedBall_subset hi',hi⟩

/-- The exact radii and centers after undoing the normalizations. The plane
direction remains fixed, and the error scales by the same factor as the radius. -/
theorem pull_flat_sequence (hμ : ADR par s C μ) (hν : ν.Regular)
    {u : ℕ → ℝ} (hu : ∀ i, 0 < u i) (ht : Tendsto u atTop (𝓝 0))
    (hw : Inputs.WeakOn (fun i => normalizeMeasure par s μ y (u i)) ν univ)
    (hp : p ∈ ν.support) (he : e < ε*r)
    (hflat : ∀ q ∈ ν.support ∩ closedBall par p r, spatialDistance a V q ≤ e) :
    ∃ x : ℕ → Point d, Tendsto x atTop (𝓝 p) ∧
      Tendsto (fun i => denormalizeMap par y (u i) (x i)) atTop (𝓝 y) ∧
      ∃ e' : ℝ, e' < ε*r ∧ ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
        let z := denormalizeMap par y (u i) (x i)
        z ∈ μ.support ∧ gauge (par y z) + 2*(u i*r) < R ∧
        closedBall par z (2*(u i*r)) ⊆ ball par y R ∧ u i*e' < ε*(u i*r) ∧
        ∀ q ∈ μ.support ∩ closedBall par z (u i*r),
          spatialDistance (y.1 + u i • a) V q ≤ u i*e' := by
  have ha := fun i => hμ.normalize par_homogeneous y (hu i)
  have hd (b : ℝ) : ∀ᶠ i in atTop, Below par (normalizeMeasure par s μ y (u i)) b := by
    obtain ⟨v,hv,w,hw',hpos⟩ := hμ.diameter
    have ht' : Tendsto (fun i => u i*b) atTop (𝓝 0) := by simpa using ht.mul_const b
    filter_upwards [ht'.eventually_lt_const hpos] with i hi
    exact (par_homogeneous.below_normalizeMeasure_iff (hu i) s μ y b).mpr ⟨v,hv,w,hw',hi⟩
  obtain ⟨x,hx,hxp,e',_,he',h⟩ := weakOn_flat_witness ha hd hν hw hp he hflat
  let z := fun i => denormalizeMap par y (u i) (x i)
  have hz : Tendsto z atTop (𝓝 y) := by
    let F := fun w : ℝ × Point d => denormalizeMap par y w.1 w.2
    have hc : Continuous F := by unfold F denormalizeMap par scale; fun_prop
    have h0 : F (0,p) = y := by simp [F,denormalizeMap,par,scale]
    have hlim := (hc.tendsto (0,p)).comp (ht.prodMk_nhds hxp)
    rw [h0] at hlim
    exact hlim
  refine ⟨x,hxp,hz,e',he',?_⟩
  intro R hR
  have hc : Tendsto (fun i => gauge (par y (z i)) + 2*(u i*r)) atTop (𝓝 0) := by
    have hlim := ((continuous_gauge.tendsto (y-y)).comp (tendsto_const_nhds.sub hz)).add
      ((ht.mul_const r).const_mul 2)
    simpa only [sub_self,show gauge (0 : Point d) = 0 by simp [gauge],zero_mul,mul_zero,
      add_zero] using! hlim
  filter_upwards [h,hc.eventually_lt_const hR] with i hi hin
  obtain ⟨hzi,hh⟩ := pull_flat_witness (hu i) (hx i) hi
  refine ⟨hzi,hin,flat_closedBall_subset hin,?_,hh⟩
  rw [mul_left_comm ε]
  exact mul_lt_mul_of_pos_left he' (hu i)

/-- A support contained in an affine vertical plane supplies the initial
witness at every positive tolerance. -/
theorem HasFlat.of_plane (hp : p ∈ μ.support) (hk : Module.finrank ℝ V = k)
    (hV : ∀ q ∈ μ.support, q.1 - a ∈ V) (hε : 0 < ε) : HasFlat μ k ε := by
  refine ⟨p,hp,1,one_pos,a,V,hk,0,by simpa using hε,?_⟩
  intro q hq
  exact (Metric.infDist_zero_of_mem (s := (V : Set (Space d))) (hV q hq.1)).le

/-- A normalized witness inside the unit ball gives the corresponding
relative radius in the original testing ball, with doubled-ball containment. -/
theorem pull_flat_inside_unit (ht : 0 < t)
    (hp : p ∈ (normalizeMeasure par s μ y t).support)
    (hin : closedBall par p (2*r) ⊆ ball par 0 1)
    (hk : Module.finrank ℝ V = k) (he : e < ε*r)
    (hflat : ∀ q ∈ (normalizeMeasure par s μ y t).support ∩ closedBall par p r,
      spatialDistance a V q ≤ e) :
    ∃ z ∈ μ.support, ∃ b : ℝ, r*t ≤ b ∧ ball par z (2*b) ⊆ ball par y t ∧
      ∃ (a' : Space d) (W : Submodule ℝ (Space d)), Module.finrank ℝ W = k ∧
        ∃ e' : ℝ, e' < ε*b ∧ ∀ q ∈ μ.support ∩ ball par z b, spatialDistance a' W q ≤ e' := by
  obtain ⟨hz,hfit⟩ := pull_flat_witness ht hp hflat
  refine ⟨_,hz,t*r,(mul_comm r t).le,?_,y.1 + t • a,V,hk,t*e,?_,?_⟩
  · intro q hq
    have hq' : normalizeMap par y t q ∈ ball par p (2*r) := by
      change q ∈ normalizeMap par y t ⁻¹' ball par p (2*r)
      rw [par_homogeneous.preimage_ball_denormalizeCenter par_invertibleTranslations ht,
        mul_left_comm t 2]
      exact hq
    rw [← par_homogeneous.preimage_unit_ball ht y]
    exact hin (show gauge (par p (normalizeMap par y t q)) ≤ 2*r from le_of_lt hq')
  · rw [mul_left_comm ε]
    exact mul_lt_mul_of_pos_left he ht
  · intro q hq
    have hq' : gauge (par (denormalizeMap par y t p) q) < t*r := hq.2
    exact hfit q ⟨hq.1,hq'.le⟩

section Tangent

variable (h : TangentAt s μ y ν)
include h

/-- Pull one witness from a tangent into an arbitrarily small neighborhood
of its base point. The tolerance does not deteriorate. -/
theorem TangentAt.pull_flat (hμ : ADR par s C μ) (hf : HasFlat ν k ε) (hR : 0 < R) :
    ∃ z ∈ μ.support, ∃ b : ℝ, 0 < b ∧ gauge (par y z) + 2*b < R ∧
      closedBall par z (2*b) ⊆ ball par y R ∧
      ∃ (a : Space d) (V : Submodule ℝ (Space d)), Module.finrank ℝ V = k ∧
        ∃ e : ℝ, e < ε*b ∧ ∀ q ∈ μ.support ∩ closedBall par z b, spatialDistance a V q ≤ e := by
  obtain ⟨_,hν,u,hu,ht,hw⟩ := h
  obtain ⟨p,hp,r,hr,a,V,hk,e,he,hflat⟩ := hf
  obtain ⟨x,_,_,e',_,hh⟩ := pull_flat_sequence hμ hν hu ht hw hp he hflat
  obtain ⟨i,hi⟩ := (hh R hR).exists
  exact ⟨_,hi.1,u i*r,mul_pos (hu i) hr,hi.2.1,hi.2.2.1,_,V,hk,u i*e',hi.2.2.2⟩

/-- Iterate the pullback through an arbitrary finite chain of tangents. -/
theorem TangentAt.hasFlat (hμ : ADR par s C μ) (hf : HasFlat ν k ε) :
    HasFlat μ k ε := by
  obtain ⟨z,hz,b,hb,_,_,hfit⟩ := TangentAt.pull_flat h hμ hf one_pos
  exact ⟨z,hz,b,hb,hfit⟩

theorem TangentAt.flat_subball (hμ : ADR par s C μ)
    (hf : ∀ ε : ℝ, 0 < ε → HasFlat ν k ε) (hε : 0 < ε) (hR : 0 < R) :
    ∃ z ∈ μ.support, ∃ b : ℝ, 0 < b ∧ ball par z (2*b) ⊆ ball par y R ∧
      ∃ (a : Space d) (V : Submodule ℝ (Space d)), Module.finrank ℝ V = k ∧
        ∃ e : ℝ, e < ε*b ∧ ∀ q ∈ μ.support ∩ closedBall par z b, spatialDistance a V q ≤ e := by
  obtain ⟨z,hz,b,hb,_,hin,hfit⟩ := TangentAt.pull_flat h hμ (hf ε hε) hR
  exact ⟨z,hz,b,hb,fun q hq => hin (show gauge (par z q) ≤ 2*b from le_of_lt hq),hfit⟩

/-- For the last weak-limit step, one positive radius and one affine plane
work for the entire tail of the approximating sequence. The tangent center
can be anywhere strictly inside the target ball. -/
theorem TangentAt.uniform_flat_subballs (hμ : ADR par s C μ) (hf : HasFlat ν k ε)
    (hρ : ∀ i, ADR par s C (ρ i))
    (hd : ∀ R : ℝ, ∀ᶠ i in atTop, Below par (ρ i) R)
    (hw : Inputs.WeakOn ρ μ univ) (hy : y ∈ ball par p R) :
    ∃ b : ℝ, 0 < b ∧ ∃ (a : Space d) (V : Submodule ℝ (Space d)), Module.finrank ℝ V = k ∧
      ∃ e : ℝ, e < ε*b ∧ ∃ z ∈ μ.support, ∃ x : ℕ → Point d,
        (∀ i, x i ∈ (ρ i).support) ∧ Tendsto x atTop (𝓝 z) ∧
        ∀ᶠ i in atTop, gauge (par p (x i)) + 2*b < R ∧
          closedBall par (x i) (2*b) ⊆ ball par p R ∧
          ∀ q ∈ (ρ i).support ∩ closedBall par (x i) b, spatialDistance a V q ≤ e := by
  have hR : 0 < R - gauge (par p y) := sub_pos.mpr hy
  obtain ⟨z,hz,b,hb,hgap,_,a,V,hk,e,he,hflat⟩ := TangentAt.pull_flat h hμ hf hR
  have hin : gauge (par p z) + 2*b < R := by linarith [par_triangle p y z]
  obtain ⟨x,hx,ht,e',he',hh⟩ := weakOn_flat_witness_inside hρ hd hμ.regular hw hz hin he hflat
  exact ⟨b,hb,a,V,hk,e',he',z,hz,x,hx,ht,hh⟩

end Tangent

end Parabolic
