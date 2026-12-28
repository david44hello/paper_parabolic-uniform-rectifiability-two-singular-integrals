-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.CenteredBulk
public import Parabolic.Normalize
public import Parabolic.HeightOrthogonal

@[expose] public section
open MeasureTheory Set
open scoped ENNReal RealInnerProductSpace
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ : Measure (Point d)} {r : ℝ}

/-- Restrict before mapping by the two copies of the normalization chart.
The product chart is a measurable embedding, so F is arbitrary. -/
theorem integral_normalize_prod_ball (hμ : μ.Regular) (s : ℝ) (hr : 0 < r)
    (x : Point d) (R : ℝ) (F : Point d × Point d → ℝ) :
    let N := normalizeMap par x r
    let ρ := μ.restrict (ball par x (r*R))
    let σ := (normalizeMeasure par s μ x r).restrict (ball par 0 R)
    (∫ z, F z ∂σ.prod σ) = (r^(-s))^2 * ∫ z, F (N z.1, N z.2) ∂ρ.prod ρ := by
  let N := normalizeMap par x r
  have hN : MeasurableEmbedding N :=
    (par_homogeneous.normalizeHomeomorph par_invertibleTranslations x hr).measurableEmbedding
  have hpre : N ⁻¹' ball par 0 R = ball par x (r*R) := by
    simpa only [par_homogeneous.normalizeMap_center] using
      par_homogeneous.preimage_ball_normalizeMap hr x x R
  have hres : (normalizeMeasure par s μ x r).restrict (ball par 0 R) =
      ENNReal.ofReal (r^(-s)) • (μ.restrict (ball par x (r*R))).map N := by
    unfold normalizeMeasure
    rw [Measure.restrict_smul, hN.restrict_map, hpre]
  dsimp only
  rw [hres, Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.map_prod_map _ _ hN.measurable hN.measurable,
    integral_smul_measure, integral_smul_measure, (hN.prodMap hN).integral_map,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, smul_eq_mul, sq, mul_assoc]
  rfl

/-- Homogeneity of the heat kernel under simultaneous normalization of
the two points, including the time-zero slice. -/
theorem heat_normalize_pair (s : ℝ) (hr : 0 < r) (x p q : Point d) :
    heat s (par (normalizeMap par x r p) (normalizeMap par x r q)) =
      r^s * r * heat s (par p q) := by
  rw [normalizeMap, normalizeMap, par_homogeneous.dilate, par_homogeneous.translate,
    heat_scale s (inv_pos.mpr hr), Real.inv_rpow hr.le, Real.rpow_neg hr.le,
    inv_inv, Real.rpow_add_one hr.ne']

/-- The factor r restores the affine height; the normal direction is unchanged. -/
theorem heightComponent_normalize (hr : 0 < r) (x : Point d) (δ : ℝ)
    (a : Space d) (V : Submodule ℝ (Space d)) (e : Space d) (p : Point d) :
    r * heightComponent δ a V e (normalizeMap par x r p) =
      heightComponent δ (x.1 + r • a) V e p := by
  have he : r • ((normalizeMap par x r p).1 - a) = p.1 - (x.1 + r • a) := by
    change r • (r⁻¹ • (p.1 - x.1) - a) = _
    rw [smul_sub,smul_inv_smul₀ hr.ne']
    abel
  rw [heightComponent, heightComponent, ← he, map_smul, real_inner_smul_right, mul_div_assoc]

/-- The two measure factors give r^(-2s) and the normalized heat kernel
gives r^(s+1). Restoring the height by r leaves the factor r^s below. -/
theorem bulkPairAt_scale (hμ : μ.Regular) (s : ℝ) (hr : 0 < r)
    (x : Point d) (R : ℝ) (g v : Point d → ℝ) :
    let ν := normalizeMeasure par s μ x r
    let N := normalizeMap par x r
    bulkPairAt μ s (g ∘ N) (fun p => r * v (N p)) x (r*R) =
      r^s * bulkPair ν s g v R := by
  let N := normalizeMap par x r
  let ρ := μ.restrict (ball par x (r*R))
  let σ := (normalizeMeasure par s μ x r).restrict (ball par 0 R)
  let F := fun z : Point d × Point d =>
    (v z.1 - v z.2) * (g z.1 - g z.2) * heat s (par z.1 z.2)
  let G := fun z : Point d × Point d =>
    (r * v (N z.1) - r * v (N z.2)) * (g (N z.1) - g (N z.2)) * heat s (par z.1 z.2)
  have he : (fun z : Point d × Point d => F (N z.1, N z.2)) =
      fun z => r^s * G z := by
    funext z
    simp only [F, G, N, heat_normalize_pair s hr]
    ring
  have hi : (∫ z, F z ∂σ.prod σ) = (r^(-s))^2 * ∫ z, F (N z.1, N z.2) ∂ρ.prod ρ :=
    integral_normalize_prod_ball hμ s hr x R F
  rw [he, integral_const_mul] at hi
  dsimp only
  rw [← bulkPairAt_zero]
  change (∫ z, G z ∂ρ.prod ρ) / 2 = r^s * ((∫ z, F z ∂σ.prod σ) / 2)
  rw [hi, Real.rpow_neg hr.le]
  have hpos := Real.rpow_pos_of_pos hr s
  field_simp

/-- Specialization to the affine height component on the original ball. -/
theorem bulkPairAt_heightComponent (hμ : μ.Regular) (s : ℝ) (hr : 0 < r)
    (x : Point d) (R : ℝ) (g : Point d → ℝ) (δ : ℝ)
    (a : Space d) (V : Submodule ℝ (Space d)) (e : Space d) :
    bulkPairAt μ s (g ∘ normalizeMap par x r) (heightComponent δ (x.1 + r • a) V e) x (r*R) =
      r^s * bulkPair (normalizeMeasure par s μ x r) s g (heightComponent δ a V e) R := by
  have he : (fun p => r * heightComponent δ a V e (normalizeMap par x r p)) =
      heightComponent δ (x.1 + r • a) V e :=
    funext (heightComponent_normalize hr x δ a V e)
  rw [← he]
  exact bulkPairAt_scale hμ s hr x R g (heightComponent δ a V e)

end Parabolic
