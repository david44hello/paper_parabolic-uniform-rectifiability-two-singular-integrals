-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.WOT
public import Parabolic.VectorMax
public import Parabolic.Inputs.Published

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ : Measure (Point d)} {s M : ℝ}

/-- The operator is obtained from the specified common sequence of annular
truncations along the fixed ultrafilter, simultaneously for all test pairs. -/
def Canonical (μ : Measure (Point d)) (K : Point d → ℝ)
    (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) : Prop :=
  ∀ (f g : Point d → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ),
    Tendsto (fun n : ℕ => ∫ p, g p *
      integralOn par μ K f (Ioo (1 / ((n:ℝ)+1)) ((n:ℝ)+2)) p ∂μ)
      (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)
      (𝓝 (inner ℝ (T (hf.toLp f)) (hg.toLp g)))

/-- On separated tests the canonical pairings eventually coincide with
any fixed annular pairing containing all contributing distances. -/
theorem Canonical.associated {K : Point d → ℝ} {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (h : Canonical μ K T) : Inputs.Associated par μ K T := by
  intro f g hf hg a b ha _ hsep
  rw [annular_pairing_eq_full hsep]
  refine tendsto_nhds_unique (h f g hf hg) (tendsto_nhds_of_eventually_eq ?_)
  refine Eventually.filter_mono (Ultrafilter.of_le (atTop : Filter ℕ)) ?_
  have hlo := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const ha
  have hhi : ∀ᶠ n : ℕ in atTop, b < (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop b)
  filter_upwards [hlo,hhi] with n hn hn'
  apply annular_pairing_eq_full
  intro p q hp hq
  obtain ⟨hl,hu⟩ := hsep p q hp hq
  exact ⟨hn.trans hl,hu.trans (by linarith)⟩

/-- Every coordinate operator uses the same cutoffs and ultrafilter. -/
theorem Annular.exists_canonical_heat (h : Annular par μ (evenHeat s) M) (hM : 0 < M) :
    ∃ T : Fin d → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ,
      ∀ i, ‖T i‖ ≤ M ∧ Canonical μ (fun z => evenHeat s z i) (T i) := by
  have hex (i : Fin d) : ∃ U : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ,
      ‖U‖ ≤ M ∧ Canonical μ (fun z => evenHeat s z i) U :=
    (h.coord i).weak_operator_limit hM
  choose T hT using hex
  exact ⟨T,hT⟩

/-- Linearity in the scalar kernels on one annulus. Almost-everywhere
section integrability justifies the inner sum, and L² controls the outer sum. -/
theorem annular_pairing_sum {ι : Type*} [Fintype ι] {K : ι → Point d → ℝ}
    (hK : ∀ i, Annular par μ (K i) M) (c : ι → ℝ)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) {f g : Point d → ℝ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ p, g p * integralOn par μ (fun z => ∑ i, c i * K i z) f (Ioo a b) p ∂μ) =
      ∑ i, c i * (∫ p, g p * integralOn par μ (K i) f (Ioo a b) p ∂μ) := by
  have hc (i) := (hK i a b ha hab f hf).1
  have hi (i) : Integrable (fun p => g p * integralOn par μ (K i) f (Ioo a b) p) μ :=
    hg.integrable_mul (hK i a b ha hab f hf).2.1
  have he : ∀ᵐ p ∂μ, integralOn par μ (fun z => ∑ i, c i * K i z) f (Ioo a b) p =
      ∑ i, c i * integralOn par μ (K i) f (Ioo a b) p := by
    unfold Converges at hc
    filter_upwards [ae_all_iff.mpr hc] with p hp
    let B := {q | gauge (par p q) ∈ Ioo a b}
    let G := fun i q => f q • K i (par p q)
    have hG (i) : Integrable (G i) (μ.restrict B) := hp i
    have hsum (q) : f q • (∑ i, c i * K i (par p q)) = ∑ i, c i * G i q := by
      simp only [G, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    change (∫ q in B, f q • (∑ i, c i * K i (par p q)) ∂μ) =
      ∑ i, c i * (∫ q in B, G i q ∂μ)
    simp_rw [hsum]
    rw [integral_finsetSum Finset.univ (fun i _ => (hG i).const_mul (c i))]
    exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  calc
    _ = ∫ p, ∑ i, c i * (g p * integralOn par μ (K i) f (Ioo a b) p) ∂μ := by
      apply integral_congr_ae
      filter_upwards [he] with p hp
      simp only [hp, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
    _ = _ := by
      rw [integral_finsetSum Finset.univ (fun i _ => (hi i).const_mul (c i))]
      exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _

/-- The canonical pairing limit commutes with finite scalar combinations
of kernels having a common annular estimate. -/
theorem Canonical.tendsto_sum {ι : Type*} [Fintype ι] {K : ι → Point d → ℝ}
    {T : ι → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hK : ∀ i, Annular par μ (K i) M) (hT : ∀ i, Canonical μ (K i) (T i))
    (c : ι → ℝ) (f g : Point d → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Tendsto (fun n : ℕ => ∫ p, g p *
      integralOn par μ (fun z => ∑ i, c i * K i z) f
        (Ioo (1 / ((n:ℝ)+1)) ((n:ℝ)+2)) p ∂μ)
      (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)
      (𝓝 (∑ i, c i * inner ℝ (T i (hf.toLp f)) (hg.toLp g))) := by
  have hlim := tendsto_finsetSum Finset.univ fun i _ => (hT i f g hf hg).const_mul (c i)
  refine hlim.congr' (Eventually.of_forall fun n => ?_)
  have hab : 1 / ((n:ℝ)+1) < (n:ℝ)+2 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact (annular_pairing_sum hK c (by positivity) hab hf hg).symm

/-- In particular the sum of the selected operators is canonical for the
same combination of their scalar kernels. -/
theorem Canonical.sum {ι : Type*} [Fintype ι] {K : ι → Point d → ℝ}
    {T : ι → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hK : ∀ i, Annular par μ (K i) M) (hT : ∀ i, Canonical μ (K i) (T i))
    (c : ι → ℝ) :
    Canonical μ (fun z => ∑ i, c i * K i z) (∑ i, c i • T i) := by
  intro f g hf hg
  rw [← ContinuousLinearMap.apply_apply (hf.toLp f), map_sum, sum_inner]
  simp only [map_smul, real_inner_smul_left]
  simp only [ContinuousLinearMap.apply_apply]
  exact Canonical.tendsto_sum hK hT c f g hf hg

/-- All linear combinations of the time-even heat coordinates have a common
pairing limit for the selected family of operators. -/
theorem Canonical.tendsto_heat_sum {T : Fin d → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (h : Annular par μ (evenHeat s) M)
    (hT : ∀ i, Canonical μ (fun z => evenHeat s z i) (T i))
    (c : Fin d → ℝ) (f g : Point d → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Tendsto (fun n : ℕ => ∫ p, g p *
      integralOn par μ (fun z => ∑ i, c i * evenHeat s z i) f
        (Ioo (1 / ((n:ℝ)+1)) ((n:ℝ)+2)) p ∂μ)
      (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)
      (𝓝 (∑ i, c i * inner ℝ (T i (hf.toLp f)) (hg.toLp g))) :=
  Canonical.tendsto_sum (K := fun i z => evenHeat s z i) h.coord hT c f g hf hg

end Parabolic
