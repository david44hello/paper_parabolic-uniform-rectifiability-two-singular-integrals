-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Axis
public import Parabolic.Geometry
public import Parabolic.Projection
public import Parabolic.Targets

@[expose] public section
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Parabolic
variable {d : ℕ}

/-- No truncation picks up the diagonal, even on a measure with atoms. -/
theorem zero_on_pairs_of_diag {δ : Diff d} {μ : Measure (Point d)} {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Point d → F}
    (diag : ∀ p ∈ μ.support, gauge (δ p p) = 0)
    (h : ∀ p ∈ μ.support, ∀ q ∈ μ.support, p ≠ q → K (δ p q) = 0) (M : ℝ) :
    Annular δ μ K M ∧ MaxBound δ μ K M := by
  have he (f : Point d → ℝ) (I : Set ℝ) (hI : 0 ∉ I) (p : Point d) (hp : p ∈ μ.support) :
      (fun q => f q • K (δ p q)) =ᵐ[μ.restrict {q | gauge (δ p q) ∈ I}] 0 := by
    filter_upwards [ae_restrict_of_ae (Measure.support_mem_ae (μ := μ)),
      ae_restrict_of_ae_restrict_of_subset
        (show {q | gauge (δ p q) ∈ I} ⊆ ({p}ᶜ : Set (Point d)) by
          intro q hq heq
          have heqp : q = p := heq
          subst q
          apply hI
          rw [← diag p hp]
          exact hq)
        (ae_restrict_mem (measurableSet_singleton p).compl)] with q hq hmem
    have hne : p ≠ q := Ne.symm (show q ≠ p from hmem)
    simp [h p hp q hq hne]
  have hconv (f : Point d → ℝ) (I : Set ℝ) (hI : 0 ∉ I) : Converges δ μ K f I := by
    filter_upwards [Measure.support_mem_ae (μ := μ)] with p hp
    exact (integrable_zero _ _ _).congr (he f I hI p hp).symm
  have hz (f : Point d → ℝ) (I : Set ℝ) (hI : 0 ∉ I) (p : Point d) (hp : p ∈ μ.support) :
      integralOn δ μ K f I p = 0 := integral_eq_zero_of_ae (he f I hI p hp)
  constructor
  · intro a b ha _ f _
    have hI : 0 ∉ Ioo a b := fun h0 => ha.not_gt h0.1
    have hzero : integralOn δ μ K f (Ioo a b) =ᵐ[μ] 0 := by
      filter_upwards [Measure.support_mem_ae (μ := μ)] with p hp
      exact hz f _ hI p hp
    refine ⟨hconv f _ hI, MemLp.ae_eq hzero.symm MemLp.zero, ?_⟩
    rw [eLpNorm_congr_ae hzero, eLpNorm_zero]
    exact zero_le
  · intro f _
    have hI (a : ℝ) (ha : 0 < a) : 0 ∉ Ioi a := fun h0 => ha.not_gt h0
    have hzero : maximal δ μ K f =ᵐ[μ] 0 := by
      filter_upwards [Measure.support_mem_ae (μ := μ)] with p hp
      refine le_antisymm (iSup_le fun a => iSup_le fun ha => ?_) zero_le
      simp [hz f _ (hI a ha) p hp]
    refine ⟨fun a ha => hconv f _ (hI a ha), MemLp.ae_eq hzero.symm MemLp.zero, ?_⟩
    rw [eLpNorm_congr_ae hzero, eLpNorm_zero]
    exact zero_le

theorem zero_on_pairs {μ : Measure (Point d)} {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Point d → F}
    (h : ∀ p ∈ μ.support, ∀ q ∈ μ.support, p ≠ q → K (par p q) = 0) (M : ℝ) :
    Annular par μ K M ∧ MaxBound par μ K M :=
  zero_on_pairs_of_diag (fun _ _ => by simp [par, gauge]) h M

/-- The vertical axis satisfies the exact time-marginal estimate with exponent one. -/
theorem axis_power (d : ℕ) : Power (axis d) 2 1 1 := by
  intro p _ r hr _ U hU
  have hr' : ENNReal.ofReal (r^2) ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  rw [one_mul, Real.rpow_two, ENNReal.rpow_one, ENNReal.mul_div_cancel hr' ENNReal.ofReal_ne_top]
  refine le_trans (measure_mono inter_subset_right) ?_
  rw [axis, Measure.map_apply (by fun_prop) (measurable_snd hU)]
  exact le_rfl

theorem axis_model (d : ℕ) (hd : 0 < d) :
    ADR par 2 2 (axis d) ∧ Geometric (axis d) 2 1 ∧
    Annular par (axis d) (forwardHeat 2) 1 ∧ Annular par (axis d) (evenHeat 2) 1 ∧
    Annular par (axis d) (scalar 2) 1 ∧ MaxBound par (axis d) (scalar 2) 1 ∧
    Power (axis d) 2 1 1 ∧ Projection (axis d) (1/2) := by
  have hproj := projection_of_power (axis_regular d) (by norm_num) (by norm_num) (axis_power d)
  norm_num at hproj
  refine ⟨axis_regular d, ⟨0,hd,by norm_num,axis_square d⟩, ?_, ?_, ?_, ?_, axis_power d, hproj⟩
  · apply (zero_on_pairs _ _).1
    intro p hp q hq _
    simp [par, forwardHeat, evenHeat, axis_fst_eq_zero hp, axis_fst_eq_zero hq]
  · apply (zero_on_pairs _ _).1
    intro p hp q hq _
    simp [par, evenHeat, axis_fst_eq_zero hp, axis_fst_eq_zero hq]
  all_goals
    have hK : ∀ p ∈ (axis d).support, ∀ q ∈ (axis d).support,
        p ≠ q → scalar 2 (par p q) = 0 := by
      intro p hp q hq _
      have he : par p q = ((0 : Space d),p.2 - q.2) :=
        Prod.ext (by simp [par, axis_fst_eq_zero hp, axis_fst_eq_zero hq]) rfl
      rw [he, scalar_on_axis]
    first | exact (zero_on_pairs hK 1).1 | exact (zero_on_pairs hK 1).2

/-- A nonzero Heisenberg example in the k = 0 branch, in every group dimension. -/
theorem group_axis_model (n : ℕ) :
    let μ := axis (n+n)
    let δ := groupDiff n
    ADR δ 2 2 μ ∧ Square δ μ 2 0 1 ∧
      (Annular δ μ (horizontal 2) 1 ∧ MaxBound δ μ (horizontal 2) 1) ∧
      (Annular δ μ (scalar 2) 1 ∧ MaxBound δ μ (scalar 2) 1) := by
  intro μ δ
  have hδ (p : Point (n+n)) (hp : p ∈ μ.support) (q : Point (n+n)) :
      δ p q = par p q := by
    refine Prod.ext rfl ?_
    simp [δ, groupDiff, par, axis_fst_eq_zero hp]
  have diag (p : Point (n+n)) (hp : p ∈ μ.support) : gauge (δ p p) = 0 := by
    simp [hδ p hp, par, gauge]
  have hax := axis_regular (n+n)
  have hd (r : ℝ) : Below δ μ r ↔ Below par μ r := by
    constructor <;> rintro ⟨p,hp,q,hq,h⟩ <;> refine ⟨p,hp,q,hq,?_⟩ <;>
      simpa only [hδ p hp q] using h
  refine ⟨⟨hax.regular, (hd _).mpr hax.diameter, hax.positive, ?_⟩, ?_, ?_, ?_⟩
  · intro p hp r hr hD
    have hb : ball δ p r = ball par p r := by simp only [ball, hδ p hp]
    rw [hb]
    exact hax.bounds p hp r hr ((hd _).mp hD)
  · intro p _ R _
    simp [μ, betaSq_axis_eq_zero]
  · apply zero_on_pairs_of_diag diag
    intro p hp q hq _
    rw [hδ p hp]
    have hrot : rotate (0 : Space (n+n)) = 0 := by
      ext i
      refine Fin.addCases ?_ ?_ i <;> intro j
      · change Fin.addCases (fun l : Fin n => -((0 : Space (n+n)) (Fin.natAdd n l)))
          (fun l : Fin n => (0 : Space (n+n)) (Fin.castAdd n l)) (Fin.castAdd n j) = (0 : ℝ)
        rw [Fin.addCases_left]
        simp
      · change Fin.addCases (fun l : Fin n => -((0 : Space (n+n)) (Fin.natAdd n l)))
          (fun l : Fin n => (0 : Space (n+n)) (Fin.castAdd n l)) (Fin.natAdd n j) = (0 : ℝ)
        rw [Fin.addCases_right]
        rfl
    simp [par, horizontal, axis_fst_eq_zero hp, axis_fst_eq_zero hq, hrot]
  · apply zero_on_pairs_of_diag diag
    intro p hp q hq _
    have he : par p q = ((0 : Space (n+n)),p.2 - q.2) :=
      Prod.ext (by simp [par, axis_fst_eq_zero hp, axis_fst_eq_zero hq]) rfl
    rw [hδ p hp, he, scalar_on_axis]

end Parabolic
