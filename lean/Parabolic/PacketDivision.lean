-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Packet
public import Parabolic.SymbolPositive

@[expose] public section
open Set Filter
open scoped ContDiff Topology
noncomputable section
namespace Parabolic

variable {k : ℕ}

theorem packetSymbol_pos {y : Point k} (hy : y ≠ 0) : 0 < packetSymbol y := by
  apply heatSymbol_pos
  exact smul_ne_zero (by positivity : (2 : ℝ) * Real.pi ≠ 0) hy

theorem continuous_packetSymbol : Continuous (packetSymbol : Point k → ℝ) := by
  unfold packetSymbol
  simp_rw [heatSymbol_real]
  fun_prop

private def packetFreq (y : Point k) : Point k :=
  ((2 * Real.pi) • y.1, 2 * Real.pi * y.2)

private theorem packetFreq_smooth : ContDiff ℝ ∞ (packetFreq : Point k → Point k) := by
  unfold packetFreq
  fun_prop

private theorem packetFreq_mapsTo :
    MapsTo (packetFreq : Point k → Point k) ({0}ᶜ : Set (Point k)) ({0}ᶜ : Set (Point k)) := by
  intro y hy
  change packetFreq y ≠ 0
  intro he
  have hπ : 2 * Real.pi ≠ 0 := by positivity
  have hx : (2 * Real.pi) • y.1 = 0 := congrArg Prod.fst he
  have ht : 2 * Real.pi * y.2 = 0 := congrArg Prod.snd he
  exact hy (Prod.ext ((smul_eq_zero.mp hx).resolve_left hπ) ((mul_eq_zero.mp ht).resolve_left hπ))

theorem packetSymbol_smooth (k : ℕ) :
    ContDiffOn ℝ ∞ (packetSymbol : Point k → ℝ) ({0}ᶜ : Set (Point k)) := by
  have he : (packetSymbol : Point k → ℝ) =
      (fun z : Point k => heatSymbol z.1 z.2) ∘ packetFreq := by funext y; rfl
  rw [he]
  exact (heatSymbol_smooth k).comp packetFreq_smooth.contDiffOn packetFreq_mapsTo

theorem contDiffAt_packetSymbol {y : Point k} (hy : y ≠ 0) :
    ContDiffAt ℝ ∞ packetSymbol y :=
  (packetSymbol_smooth k).contDiffAt (isOpen_compl_singleton.mem_nhds hy)

/-- Division preserves smooth compactly supported tests away from zero.
The quotient vanishes on the same neighborhood of the origin as the test. -/
theorem packet_division {f : Point k → ℂ} (hf : ContDiff ℝ ∞ f)
    (hc : HasCompactSupport f) (h0 : 0 ∉ tsupport f) :
    ∃ g : Point k → ℂ, ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ 0 ∉ tsupport g ∧
      (fun y => (packetSymbol y : ℂ) * g y) = f := by
  let g := fun y => f y * (packetSymbol y : ℂ)⁻¹
  have hsub : tsupport g ⊆ tsupport f := tsupport_mul_subset_left
  have hg0 : 0 ∉ tsupport g := fun h => h0 (hsub h)
  have hne (y : Point k) (hy : y ≠ 0) : (packetSymbol y : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (packetSymbol_pos hy).ne'
  refine ⟨g, ?_, (show IsCompact (tsupport f) from hc).of_isClosed_subset
    (isClosed_tsupport g) hsub, hg0, ?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro y
    by_cases hy : y = 0
    · subst y
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport g).isOpen_compl.mem_nhds hg0] with z hz
      exact image_eq_zero_of_notMem_tsupport hz
    have hm : ContDiffAt ℝ ∞ (fun z : Point k => (packetSymbol z : ℂ)) y :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp y (contDiffAt_packetSymbol hy)
    exact hf.contDiffAt.mul (hm.inv (hne y hy))
  · funext y
    by_cases hy : y = 0
    · subst y
      simp [image_eq_zero_of_notMem_tsupport hg0, image_eq_zero_of_notMem_tsupport h0]
    · unfold g
      rw [mul_left_comm, mul_inv_cancel₀ (hne y hy), mul_one]

end Parabolic
