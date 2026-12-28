-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HeatFromOdd
public import Parabolic.HorizontalOdd
public import Parabolic.PlaneFitReduction
public import Parabolic.OddThree
public import Parabolic.LowCodimension

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

/-- Theorem 1.1 using the smooth odd estimates for heat. The minimizing-plane estimate
supplies the fitting bounds. The geometric implication separately uses Cao31. -/
theorem direct_main (hh : ∀ d, 0 < d → Inputs.HLYY11i (groupDiff d))
    (hj : ∀ d, 0 < d → Inputs.ProductLimit (par : Diff d))
    (hg : ∀ d k, k < d → Inputs.Cao31 d k)
    (ha : ∀ d, 0 < d → Inputs.AH123On d (range (lifted (d := d))))
    (hf : ∀ d k, k < d → Inputs.CaoBestOn d k (range (lifted (d := d))))
    (ht : ∀ d, 0 < d → Inputs.AHPar d)
    (hu : ∀ d, 0 < d → Inputs.HLYYUniform d) : MainTarget := by
  intro d hd s hs hs' C M hC hM
  obtain ⟨G,hG,hgeom⟩ :=
    criterion_geometric (hh d hd) (hj d hd) (hg d) hd hs hs' hC hM
  by_cases hex : ∃ k : ℕ, k < d ∧ s = (k:ℝ)+2
  · obtain ⟨k,hk,rfl⟩ := hex
    have hc := fitted_lifts hk (hf d k hk)
    obtain ⟨H,hH,hheat⟩ := heat_from_odd (ht d hd) (hf d k hk) (hu d hd) hk hC hG
    obtain ⟨S,hS,hscalar⟩ := square_to_scalar hc (ha d hd) hk hC hG
    obtain ⟨L,hL,hmax⟩ := square_to_scalar_max hc (ha d hd) (hh d hd) hk hC hG
    obtain ⟨W,θ,hW,hθ,hpower⟩ := square_to_power hc hk hC hG
    let N := G + H + S + L + W
    have hsq (μ : Measure (Point d)) (hμ : ADR par ((k:ℝ)+2) C μ)
        (h : Criterion μ ((k:ℝ)+2) M) : Square par μ ((k:ℝ)+2) k G := by
      obtain ⟨j,_,hj',hSq⟩ := hgeom μ hμ h
      have hjk : j = k := by exact_mod_cast (by linarith : (j:ℝ) = k)
      exact hjk ▸ hSq
    refine ⟨N,(C*W)⁻¹ ^ θ⁻¹,θ,by unfold N; positivity,
      projection_constant_pos hC hW,hθ,?_,?_⟩
    · intro μ hμ h
      have hSq := hsq μ hμ h
      obtain ⟨f,e,ff,ee⟩ := hheat μ hμ hSq
      have hp := hpower μ hμ hSq
      have hhN : H ≤ N := by unfold N; linarith
      exact ⟨⟨k,hk,rfl,hSq.increase (by unfold N; linarith)⟩,f.increase hhN,e.increase hhN,
        (hscalar μ hμ hSq).increase (by unfold N; linarith),projection_of_power hμ hW hθ hp,
        (hmax μ hμ hSq).mono (by unfold N; linarith),ff.mono hhN,ee.mono hhN,
        hp.increase (by unfold N; linarith)⟩
    · intro B
      obtain ⟨D,hD,hodd⟩ := square_to_odd (ht d hd) (hf d k hk) (hu d hd) hk hC hG B
      exact ⟨D,hD,fun μ hμ h => hodd μ hμ (hsq μ hμ h)⟩
  have hn (μ : Measure (Point d)) (hμ : ADR par s C μ) (h : Criterion μ s M) : False :=
    hex (criterion_dimension (hh d hd) (hj d hd) hd hs hs' hM hμ h)
  exact ⟨1,1,1,one_pos,one_pos,one_pos,fun μ hμ h => (hn μ hμ h).elim,
    fun _ => ⟨1,one_pos,fun μ hμ h => (hn μ hμ h).elim⟩⟩

/-- The forward horizontal implication used by the group corollary
follows from the general theorem in the full group metric. -/
theorem horizontal_implication
    (ha : ∀ n, 0 < n → Inputs.AH123On n univ)
    (hb : ∀ n, 0 < n → Inputs.AH123AntiOn n univ)
    (hc : ∀ n k, k < n+n → Inputs.CaoFits n k)
    (hu : ∀ n, 0 < n → Inputs.HLYYGroup n) : Inputs.CaoForward := by
  intro n k hn hk δ s μ C hμ H
  obtain ⟨M,hM,hS⟩ := H
  obtain ⟨P,hP,h⟩ := horizontal_from_odd (ha n hn) (hb n hn) (hc n k hk) (hu n hn)
    hk hμ.positive hM
  exact ⟨P,hP,(h μ hμ hS).1⟩

theorem Inputs.HLYYGroup.single {n : ℕ} (hu : Inputs.HLYYGroup n) :
    Inputs.HLYY11i (groupDiff n) := by
  intro N hN s A B M hs hA hB hM μ hμ hatom hg K hk T ht hpair
  obtain ⟨L,hL,h⟩ := hu N hN s A B M hs hA hB hM
  exact ⟨L,hL,h μ hμ hatom hg K hk T ht hpair⟩

/-- Corollary 7.1 with the forward implication derived from Theorem 3.1. -/
theorem direct_group (hr : Inputs.CaoReverse)
    (ha : ∀ n, 0 < n → Inputs.AH123On n univ)
    (hb : ∀ n, 0 < n → Inputs.AH123AntiOn n univ)
    (hc : ∀ n k, k < n+n → Inputs.CaoFits n k)
    (hu : ∀ n, 0 < n → Inputs.HLYYGroup n)
    (hj : ∀ n, 0 < n → Inputs.ProductLimit (groupDiff n)) : GroupTarget := by
  apply (group_iff_scalar_estimate (horizontal_implication ha hb hc hu) hr hj
    (fun n hn => (hu n hn).single)).mpr
  intro n k hn hk δ s μ C hμ H
  obtain ⟨M,hM,hS⟩ := H
  obtain ⟨P,hP,h⟩ := uniform_group_scalar (fitted_group (hc n k hk)) (ha n hn)
    hn hk rfl hμ.positive hM
  exact ⟨P,hP,h μ (mem_univ _) hμ hS⟩


/-- Theorem 1.2 in low codimensions, using spatial oddness for heat
and a single family of minimizing-plane estimates for all plane fits. -/
theorem direct_low (hh : ∀ d, 0 < d → Inputs.HLYY11i (groupDiff d))
    (hj : ∀ d, 0 < d → Inputs.ProductLimit (par : Diff d))
    (hg : ∀ d k, k < d → d ≤ k+2 → Inputs.Cao31 d k)
    (ha : ∀ d, 0 < d → Inputs.AH123On d (range (lifted (d := d))))
    (hf : ∀ d k, k < d → d ≤ k+2 → Inputs.CaoBestOn d k (range (lifted (d := d))))
    (ht : ∀ d, 0 < d → Inputs.AHPar d)
    (hu : ∀ d, 0 < d → Inputs.HLYYUniform d) : LowCodimTarget := by
  intro d k hk hd s C M hC hM
  have hp : 0 < d := by omega
  constructor
  · obtain ⟨ε,G,hε,hG,h⟩ := square_to_hsdc (fitted_lifts hk (hf d k hk hd))
      (ha d hp) (hj d hp) hk hC hM
    obtain ⟨P,hP,htest⟩ := heat_from_odd (ht d hp) (hf d k hk hd) (hu d hp) hk hC hM
    refine ⟨max G P,ε,lt_max_of_lt_left hG,hε,?_⟩
    intro μ hμ hS
    obtain ⟨hF,hE,_,_⟩ := htest μ hμ hS
    exact ⟨(h μ hμ hS).increase (le_max_left _ _),hF.increase (le_max_right _ _),
      hE.increase (le_max_right _ _)⟩
  · intro ε hε
    exact low_codimension_square (hh d hp) (hj d hp) (hg d k hk hd) hk hd hC hM hε

end Parabolic
