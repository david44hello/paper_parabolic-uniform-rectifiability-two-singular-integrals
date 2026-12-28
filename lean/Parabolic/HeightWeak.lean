-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeightWeightBound
public import Parabolic.HeightFunctional
public import Parabolic.HeightRiesz
public import Parabolic.HeightUnweight
public import Parabolic.HeightSelection

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

open scoped CompactlySupported
variable {d : ℕ} {s A B C E : ℝ} {δ : ℕ → ℝ} {ν : Measure (Point d)}
  {μ : ℕ → Measure (Point d)} {v : ℕ → Point d → ℝ}

theorem height_memLp {m : Measure (Point d)} {f : Point d → ℝ}
    (hm : Measurable f) (hE : 0 < E)
    (hb : (∫⁻ p, ENNReal.ofReal ((f p)^2) ∂m) ≤ ENNReal.ofReal (E^2)) :
    MemLp f 2 m ∧ eLpNorm f 2 m ≤ ENNReal.ofReal E := by
  have hn : eLpNorm f 2 m ≤ ENNReal.ofReal E := by
    apply ennreal_le_of_sq_le_sq
    rw [eLpNorm_two_sq_eq_lintegral hm.aestronglyMeasurable, ← ENNReal.ofReal_pow hE.le]
    simpa only [Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_pow (abs_nonneg _),sq_abs] using hb
  exact ⟨(memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr
    (hn.trans_lt ENNReal.ofReal_lt_top),hn⟩

/-- Represent the simultaneous weak limits of the weighted pairings.
A single ultrafilter works on all compact sets and for every test. -/
theorem weighted_height_limit (hμ : ∀ j, (μ j).Regular) (hν : ν.Regular)
    (hw : Inputs.WeakOn μ ν univ) (hv : ∀ j, Measurable (v j)) (hE : 0 < E)
    (hb : ∀ j, (∫⁻ p, ENNReal.ofReal ((v j p)^2) ∂μ j) ≤ ENNReal.ofReal (E^2))
    (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    ∃ w : Point d → ℝ, Measurable w ∧ MemLp w 2 ν ∧ eLpNorm w 2 ν ≤ ENNReal.ofReal E ∧
      ∀ f : C_c(Point d, ℝ), Tendsto (fun j => ∫ p, f p * v j p ∂μ j)
        (u : Filter ℕ) (𝓝 (∫ p, f p * w p ∂ν)) := by
  have hnorm (j) := height_memLp (hv j) hE (hb j)
  obtain ⟨F,hF,ht⟩ := height_functional hμ hν hw (fun j => (hnorm j).1) hE
    (fun j => (hnorm j).2) u hu
  obtain ⟨w,hm,hi,hh,hrep⟩ := height_riesz hν F hE hF
  exact ⟨w,hm,hi,hh,fun f => by rw [← hrep f]; exact ht f⟩

/-- Multiplication by the reciprocal of the weight preserves compactly
supported continuous tests. -/
theorem unweight_pairings {l : Filter ℕ} {w : Point d → ℝ} {a : ℝ}
    (ht : ∀ f : C_c(Point d, ℝ), Tendsto
      (fun j => ∫ p, f p * (v j p * (1+gauge p)^(-a)) ∂μ j) l
      (𝓝 (∫ p, f p * w p ∂ν))) :
    ∀ f : Point d → ℝ, Continuous f → HasCompactSupport f → Tendsto
      (fun j => ∫ p, f p * v j p ∂μ j) l
      (𝓝 (∫ p, f p * (w p * (1+gauge p)^a) ∂ν)) := by
  intro f hf hc
  have hp (p : Point d) : 0 < 1 + gauge p := add_pos_of_pos_of_nonneg one_pos (gauge_nonneg _)
  let g := fun p : Point d => (1 + gauge p)^a
  have hg : Continuous g := (continuous_const.add continuous_gauge).rpow_const
    (fun p => Or.inl (hp p).ne')
  let F : C_c(Point d, ℝ) := ⟨⟨fun p => f p * g p,hf.mul hg⟩,hc.mul_right⟩
  have he (p) (z : ℝ) : F p * (z * (1+gauge p)^(-a)) = f p * z := by
    change f p * (1+gauge p)^a * _ = _
    rw [mul_mul_mul_comm, ← Real.rpow_add (hp p),add_neg_cancel,Real.rpow_zero,mul_one]
  have he' (p) : F p * w p = f p * (w p * (1+gauge p)^a) := by
    change f p * (1+gauge p)^a * w p = _
    ring
  simpa only [he,he'] using ht F

/-- Weak compactness with varying underlying measures. A loss from exponent
one quarter to three quarters leaves strictly subquadratic height growth,
which suffices for plane rigidity. -/
theorem height_weak_limit (hs : 0 < s) (hC : 0 < C) (hA : 0 < A)
    (hμ : ∀ j, ADR par s C (μ j)) (hν : ν.Regular) (hw : Inputs.WeakOn μ ν univ)
    (hv : ∀ j, HeightBounds (μ j) s (δ j) A B (v j))
    (hδ : ∀ j, 0 < δ j) (hδ' : ∀ j, δ j ≤ 1)
    (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) :
    ∃ (w : Point d → ℝ) (K : ℝ), Measurable w ∧ 0 < K ∧
      (∀ R : ℝ, 1 ≤ R → MemLp w 2 (ν.restrict (ball par 0 R)) ∧
        eLpNorm w 2 (ν.restrict (ball par 0 R)) ≤ ENNReal.ofReal (K*R^(s/2+1+3/4))) ∧
      ∀ f : Point d → ℝ, Continuous f → HasCompactSupport f →
        Tendsto (fun j => ∫ p, f p * v j p ∂μ j) (u : Filter ℕ)
          (𝓝 (∫ p, f p * w p ∂ν)) := by
  obtain ⟨G,hG,hupper⟩ := par_upper_growth_all_centers d hs hC
  obtain ⟨D,hD,hd⟩ := height_weight_bound d hs hA hG
  let a := s/2+1+3/4
  let z := fun (j : ℕ) (p : Point d) => v j p * (1+gauge p)^(-a)
  have hm (j) : Measurable (z j) :=
    (hv j).cont.measurable.mul ((measurable_const.add measurable_gauge).pow_const (-a))
  have hb (j) : (∫⁻ p, ENNReal.ofReal ((z j p)^2) ∂μ j) ≤ ENNReal.ofReal (D^2) :=
    hd _ (hupper _ (hμ j) 0) _ (hδ j) (hδ' j) _ (hv j).coarse (hv j).growth
  obtain ⟨w,hw',hw2,hwn,ht⟩ := weighted_height_limit (fun j => (hμ j).regular)
    hν hw hm hD hb u hu
  obtain ⟨hwm,hwg⟩ := height_unweight hs hD hw' hw2 hwn
  exact ⟨_,D*2^a,hwm,by positivity,hwg,unweight_pairings (a := a) (v := v) ht⟩


/-- A fixed ball eventually lies inside the range of normalized growth. -/
theorem eventually_height_radius {l : Filter ℕ} (hδ : ∀ j, 0 < δ j)
    (ht : Tendsto δ l (𝓝 0)) (R : ℝ) :
    ∀ᶠ j in l, R ≤ ((δ j)⁻¹)^2 := by
  have hp : 0 < |R|+1 := by positivity
  filter_upwards [ht.eventually_lt_const (inv_pos.mpr hp)] with j hj
  have hle : |R|+1 ≤ (δ j)⁻¹ := by
    simpa only [inv_inv] using inv_anti₀ (hδ j) hj.le
  exact (le_abs_self R).trans (by nlinarith [abs_nonneg R])

/-- Uniform L² control at a fixed radius, before passing to the limit. -/
theorem height_local_norm {l : Filter ℕ} (hA : 0 < A)
    (hv : ∀ j, HeightBounds (μ j) s (δ j) A B (v j))
    (hδ : ∀ j, 0 < δ j) (ht : Tendsto δ l (𝓝 0)) {R : ℝ} (hR : 1 ≤ R) :
    ∀ᶠ j in l, MemLp (v j) 2 ((μ j).restrict (ball par 0 R)) ∧
      eLpNorm (v j) 2 ((μ j).restrict (ball par 0 R)) ≤
        ENNReal.ofReal (Real.sqrt (A * R^(s+2+1/2))) := by
  have hr := zero_lt_one.trans_le hR
  filter_upwards [eventually_height_radius hδ ht R] with j hj
  exact height_memLp (hv j).cont.measurable (by positivity)
    (by rw [Real.sq_sqrt (by positivity)]; exact (hv j).growth R hR hj)

end Parabolic
