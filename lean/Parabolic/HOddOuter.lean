-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.HOddBase
public import Parabolic.OddBlockSum
public import Parabolic.OddRaw
public import Parabolic.OddSharp
public import Parabolic.Sharp
public import Parabolic.Testing
public import Parabolic.AntisymmetricAH

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic.Odd.Heis

variable {n k : ℕ}

theorem group_testing_both {s C B L : ℝ}
    (ha : Inputs.AH123On n univ) (hb : Inputs.AH123AntiOn n univ)
    (hC : 0 < C) (hs : 0 < s) (hB : 0 < B) (hL : 0 < L) :
    ∃ M : ℝ, 0 < M ∧ ∀ μ : Measure (Point (n+n)), ADR (groupDiff n) s C μ →
      ∀ K : Point (n+n) → ℝ, Continuous K → HasCompactSupport K →
      (∀ᶠ z in 𝓝 0, K z = 0) →
      ((∀ z, K (-z) = K z) ∨ (∀ z, K (-z) = -K z)) →
      Inputs.StandardKernel (groupDiff n) s B K →
      DoubledBallTest (groupDiff n) μ K L →
      OpBound (groupDiff n) μ K M := by
  obtain ⟨M, hM, he⟩ := group_testing ha hC hs hB hL
  obtain ⟨N, hN, ho⟩ := group_testing_odd hb hC hs hB hL
  refine ⟨max M N, hM.trans_le (le_max_left M N), ?_⟩
  intro μ hμ K hc hcs hz hpar hK ht
  have hk : GroupKernelBounds n s K B := hK.2
  rcases hpar with heven | hodd
  · exact (he μ (mem_univ μ) hμ K hc hcs hz heven hk ht).mono (le_max_left M N)
  · exact (ho μ (mem_univ μ) hμ K hc hcs hz hodd hk ht).mono (le_max_right M N)

def IntervalBounds (n k : ℕ) (s C M : ℝ) : Prop :=
  ∀ A : ℝ, 0 < A → ∃ N : ℝ, 0 < N ∧
    ∀ μ : Measure (Point (n+n)), ADR (groupDiff n) s C μ →
      Square (groupDiff n) μ s k M →
    ∀ (a b : ℤ) (H : ℤ → Point (n+n) → ℝ),
      (∀ i ∈ Finset.Ico a b, SmoothBlock A (H i) ∧ spatialOdd (H i) ∧
        ∀ z, gauge z ≤ 1 / 2 ∨ 2 ≤ gauge z → H i z = 0) →
      ((∀ i ∈ Finset.Ico a b, ∀ z, H i (-z) = -H i z) ∨
       (∀ i ∈ Finset.Ico a b, ∀ z, H i (-z) = H i z)) →
      OpBound (groupDiff n) μ (Odd.blockSum s (Finset.Ico a b) H) N

variable {s C M A : ℝ} {K : Point (n+n) → ℝ}

theorem blockSum_anti_add_symm (s : ℝ) (J : Finset ℤ) (H : ℤ → Point (n+n) → ℝ) :
    Odd.blockSum s J (fun i => anti (H i)) + Odd.blockSum s J (fun i => symm (H i)) =
      Odd.blockSum s J H :=
  Odd.blockSum_anti_add_symm s J H

theorem IntervalBounds.remove_parity (h : Heis.IntervalBounds n k s C M) (hA : 0 < A) :
    ∃ N : ℝ, 0 < N ∧ ∀ μ : Measure (Point (n+n)), ADR (groupDiff n) s C μ →
      Square (groupDiff n) μ s k M →
      ∀ (a b : ℤ) (H : ℤ → Point (n+n) → ℝ),
        (∀ i ∈ Finset.Ico a b, SmoothBlock A (H i) ∧ spatialOdd (H i) ∧
          ∀ z, gauge z ≤ 1 / 2 ∨ 2 ≤ gauge z → H i z = 0) →
        OpBound (groupDiff n) μ (Odd.blockSum s (Finset.Ico a b) H) N := by
  obtain ⟨N, hN, hop⟩ := h A hA
  refine ⟨N + N, add_pos hN hN, ?_⟩
  intro μ hμ hsq a b H hH
  have hzero (i : ℤ) (hi : i ∈ Finset.Ico a b) (z : Point (n+n))
      (hz : gauge z ≤ 1 / 2 ∨ 2 ≤ gauge z) : H i z = 0 ∧ H i (-z) = 0 :=
    ⟨(hH i hi).2.2 _ hz, (hH i hi).2.2 _ (by rwa [gauge_neg])⟩
  have ha := hop μ hμ hsq a b (fun i => anti (H i)) (by
    intro i hi
    refine ⟨(hH i hi).1.anti, (hH i hi).2.1.anti, ?_⟩
    intro z hz
    obtain ⟨hz₁, hz₂⟩ := hzero i hi z hz
    rw [anti, hz₁, hz₂, sub_zero, zero_div])
    (Or.inl fun i _ => anti_neg (H i))
  have hb := hop μ hμ hsq a b (fun i => symm (H i)) (by
    intro i hi
    refine ⟨(hH i hi).1.symm, (hH i hi).2.1.symm, ?_⟩
    intro z hz
    obtain ⟨hz₁, hz₂⟩ := hzero i hi z hz
    rw [symm, hz₁, hz₂, add_zero, zero_div])
    (Or.inr fun i _ => symm_neg (H i))
  rw [← Odd.blockSum_anti_add_symm]
  exact ha.add hb hN.le hN.le

abbrev rawLower (K : Point (n+n) → ℝ) (i : ℤ) : Point (n+n) → ℝ :=
  Odd.rawLower K i

theorem dilated_raw (s : ℝ) (K : Point (n+n) → ℝ) (i : ℤ) :
    dilated s (dyadicRadius i) (raw s (dyadicRadius i) K) =
      Odd.rawLower K (i + 1) - Odd.rawLower K i :=
  Odd.dilated_raw s K i

theorem blockSum_raw (s : ℝ) (K : Point (n+n) → ℝ) {a b : ℤ} (hab : a ≤ b) :
    Odd.blockSum s (Finset.Ico a b) (fun i => raw s (dyadicRadius i) K) =
      Odd.rawLower K b - Odd.rawLower K a :=
  Odd.blockSum_raw s K hab

private theorem size_of_standard (hK : Inputs.StandardKernel (groupDiff n) s A K)
    (z : Point (n+n)) (hz : z ≠ 0) : |K z| ≤ A * gauge z ^ (-s) := by
  have hk : GroupKernelBounds n s K A := hK.2
  exact group_size hk z hz

theorem rawLower_cut (hs : 0 < s) (hA : 0 < A)
    (hK : Inputs.StandardKernel (groupDiff n) s A K)
    (i : ℤ) : LowerCut s A (dyadicRadius i) K (Odd.rawLower K i) := by
  have hr := dyadic_pos i
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (contDiff_χ.continuous.measurable.comp
      (measurable_const.mul measurable_gauge)).mul hK.1
  · intro z hz
    have hu : (dyadicRadius i)⁻¹ * gauge z ≤ 1 := by
      rwa [inv_mul_le_iff₀ hr, mul_one]
    rw [Odd.rawLower, χ_eq_zero hu, zero_mul]
  · intro z hz
    have hu : 2 ≤ (dyadicRadius i)⁻¹ * gauge z := by
      rwa [le_inv_mul_iff₀ hr, mul_comm (dyadicRadius i)]
    rw [Odd.rawLower, χ_eq_one hu, one_mul]
  · intro z hz _
    have hne : z ≠ 0 := fun he => (hr.trans hz).ne' (by rw [he, gauge_zero])
    rw [Odd.rawLower, abs_mul, abs_of_nonneg (χ_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (χ_le_one _)).trans
      ((size_of_standard hK z hne).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hr hz.le (neg_nonpos.mpr hs.le)) hA.le))

theorem IntervalBounds.annular (h : Heis.IntervalBounds n k s C M)
    (hstd : ∀ B : ℕ → ℝ, ∃ A : ℝ, 0 < A ∧ ∀ K : Point (n+n) → ℝ,
      OddClass s B K → Inputs.StandardKernel (groupDiff n) s A K)
    (hs : 0 < s) (hC : 0 < C) (B : ℕ → ℝ) :
    ∃ N : ℝ, 0 < N ∧ ∀ μ : Measure (Point (n+n)), ADR (groupDiff n) s C μ →
      Square (groupDiff n) μ s k M →
      ∀ K : Point (n+n) → ℝ, OddClass s B K → Annular (groupDiff n) μ K N := by
  obtain ⟨A, hA, hraw⟩ := Odd.raw_bounds (n+n) s B
  obtain ⟨P, hP, hop⟩ := h.remove_parity hA
  obtain ⟨D, hD, hkernel⟩ := hstd B
  obtain ⟨N, hN, hsharp⟩ := (group_homogeneous n).annular_of_dyadic
    gauge_groupDiff_comm hs hC D P
  refine ⟨N, hN, ?_⟩
  intro μ hμ hsq K hK
  have hk := hkernel K hK
  apply hsharp μ hμ K hk.1 (size_of_standard hk) (Odd.rawLower K)
    (Heis.rawLower_cut hs hD hk)
  intro a b hab
  rw [← Odd.blockSum_raw s K hab.le]
  exact hop μ hμ hsq a b _ (fun i _ => hraw K hK _ (dyadic_pos i))

end Parabolic.Odd.Heis
