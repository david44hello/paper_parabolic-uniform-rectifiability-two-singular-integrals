-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Definitions

@[expose] public section
namespace Parabolic
namespace RecordGrowth

variable {β α Θ : ℕ → ℝ} {d0 τ C M ρ a b : ℝ} {I N h i : ℕ}

/-- The first crossing of a threshold t cannot overshoot C*t. When the
exit value exceeds C*t, this crossing is strictly before the exit. -/
private theorem first_crossing {t : ℝ} (ht : 0 < t) (hC : 1 < C)
    (hstart : β 0 ≤ t) (hexit : C * t < β I)
    (hstep : ∀ i < I, β (i+1) ≤ C * β i) :
    ∃ i < I, t < β i ∧ β i ≤ C * t ∧ ∀ j < i, β j ≤ t := by
  classical
  have hx : ∃ i, t < β i := ⟨I, (le_mul_of_one_le_left ht.le hC.le).trans_lt hexit⟩
  let i := Nat.find hx
  have hi : t < β i := Nat.find_spec hx
  have hiI : i ≤ I := Nat.find_min' hx ((le_mul_of_one_le_left ht.le hC.le).trans_lt hexit)
  have hprev (j : ℕ) (hj : j < i) : β j ≤ t := le_of_not_gt (Nat.find_min hx hj)
  have hi0 : i ≠ 0 := fun he => hstart.not_gt (he ▸ hi)
  have hu : β i ≤ C * t := by
    have hs := hstep (i-1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hs
    exact hs.trans (mul_le_mul_of_nonneg_left (hprev _ (by omega)) (zero_le_one.trans hC.le))
  exact ⟨i, lt_of_le_of_ne hiI (fun he => hexit.not_ge (he ▸ hu)), hi, hu, hprev⟩

/-- Mark one strict record in each successive band
`(d0 * C^k, d0 * C^(k+1)]`. Their half-open endpoints make them disjoint. -/
theorem strict_records (hd : 0 < d0) (hC : 1 < C) (hstart : β 0 ≤ d0)
    (hexit : d0 * C^N < β I) (hstep : ∀ i < I, β (i+1) ≤ C * β i) :
    ∃ S : Finset ℕ, S.card = N ∧ ∀ i ∈ S, i < I ∧ d0 < β i ∧ ∀ j < i, β j < β i := by
  have hmono : Monotone (fun k : ℕ => d0 * C^k) :=
    fun _ _ h => mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC.le h) hd.le
  have hbase (k : ℕ) : d0 ≤ d0 * C^k := by simpa using hmono (Nat.zero_le k)
  have hcross (k : ℕ) (hk : k < N) :
      ∃ i < I, d0 * C^k < β i ∧ β i ≤ d0 * C^(k+1) ∧ ∀ j < i, β j ≤ d0 * C^k := by
    have he : C * (d0 * C^k) = d0 * C^(k+1) := by rw [pow_succ]; ring
    rw [← he]
    exact first_crossing (hd.trans_le (hbase k)) hC (hstart.trans (hbase k))
      (he.trans_lt ((hmono hk).trans_lt hexit)) hstep
  choose! idx hlt hlo hup hprev using hcross
  have hinc : StrictMonoOn (fun k => β (idx k)) (↑(Finset.range N) : Set ℕ) := by
    intro k hk l hl hkl
    exact (hup k (Finset.mem_range.mp hk)).trans_lt
      ((hmono hkl).trans_lt (hlo l (Finset.mem_range.mp hl)))
  have hinj : Set.InjOn idx (↑(Finset.range N) : Set ℕ) :=
    fun _ hk _ hl he => hinc.injOn hk hl (congrArg β he)
  refine ⟨(Finset.range N).image idx, ?_, ?_⟩
  · rw [Finset.card_image_iff.mpr hinj, Finset.card_range]
  intro i hi
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
  have hk' := Finset.mem_range.mp hk
  exact ⟨hlt k hk', (hbase k).trans_lt (hlo k hk'),
    fun j hj => (hprev k hk' j hj).trans_lt (hlo k hk')⟩

/-- A strict record above the initial ceiling is deep enough and dominates
every discounted ancestor. No lower bound on earlier values is needed. -/
theorem record_dominates (hd : 0 < d0) (hM : 1 < M) (hρ : 0 < ρ) (hρ' : ρ < 1)
    (hdeep : M * ρ^h < d0) (hinit : ∀ j ≤ h, β j ≤ d0)
    (hi : d0 < β i) (hrec : ∀ j < i, β j < β i) :
    h < i ∧ M * ρ^i ≤ β i ∧ ∀ j ≤ i, ρ^(i-j) * β j ≤ M * β i := by
  have hhi : h < i := lt_of_not_ge fun he => hi.not_ge (hinit i he)
  refine ⟨hhi, ?_, ?_⟩
  · have hp := pow_le_pow_of_le_one hρ.le hρ'.le hhi.le
    exact (mul_le_mul_of_nonneg_left hp (zero_le_one.trans hM.le)).trans (hdeep.trans hi).le
  intro j hj
  have hji : β j ≤ β i := by
    rcases hj.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (hrec j hlt).le
  have hp : ρ^(i-j) ≤ M := (pow_le_one₀ hρ.le hρ'.le).trans hM.le
  exact (mul_le_mul_of_nonneg_left hji (pow_nonneg hρ.le _)).trans
    (mul_le_mul_of_nonneg_right hp (hd.trans hi).le)

section Exit

variable (hd : 0 < d0) (hC : 1 < C) (hM : 1 < M) (hρ : 0 < ρ) (hρ' : ρ < 1)
  (hgap : d0 * C^(N+2) < τ) (hdeep : M * ρ^h < d0)
  (hinit : ∀ i ≤ h, β i ≤ d0) (hexit : τ < β I) (hbefore : ∀ i < I, β i ≤ τ)
  (hstep : ∀ i < I, β (i+1) ≤ C * β i)
include hd hC hM hρ hρ' hgap hdeep hinit hexit hbefore hstep

/-- On an exiting chain choose N distinct strict records, all after the
initial h levels and strictly before the first exit. -/
theorem exit_records :
    ∃ S : Finset ℕ, S.card = N ∧ ∀ i ∈ S,
      h < i ∧ i < I ∧ d0 < β i ∧ β i ≤ τ ∧ M * ρ^i ≤ β i ∧
      (∀ j ≤ i, ρ^(i-j) * β j ≤ M * β i) ∧ ∀ j < i, β j < β i := by
  have ht : d0 * C^N < β I := by
    refine lt_of_le_of_lt ?_ (hgap.trans hexit)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hC.le (by omega)) hd.le
  obtain ⟨S, hS, hs⟩ := strict_records hd hC (hinit 0 (Nat.zero_le h)) ht hstep
  refine ⟨S, hS, ?_⟩
  intro i hi
  obtain ⟨hlt, hβ, hrec⟩ := hs i hi
  obtain ⟨hhi, hfirst, hanc⟩ := record_dominates hd hM hρ hρ' hdeep hinit hβ hrec
  exact ⟨hhi, hlt, hβ, hbefore i hlt, hfirst, hanc, hrec⟩

open scoped Classical in
theorem dominant_count :
    N ≤ ((Finset.range I).filter fun i => d0 < β i ∧ M * ρ^i ≤ β i ∧
      ∀ j ≤ i, ρ^(i-j) * β j ≤ M * β i).card := by
  obtain ⟨S, hS, hs⟩ := exit_records hd hC hM hρ hρ' hgap hdeep hinit hexit hbefore hstep
  refine hS.ge.trans (Finset.card_le_card ?_)
  intro i hi
  obtain ⟨_, hlt, hβ, _, hfirst, hanc, _⟩ := hs i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hβ, hfirst, hanc⟩

/-- If the Θ alternative never fires before exit, every marked record
contributes to the stopping count for α. -/
theorem alpha_count (hb : 0 < b)
    (hdetect : ∀ i < I, d0 < β i → β i ≤ τ → M * ρ^i ≤ β i →
      (∀ j ≤ i, ρ^(i-j) * β j ≤ M * β i) → b * β i ≤ Θ i ∨ a ≤ α i)
    (hΘ : ∀ i < I, Θ i < b * d0) :
    N ≤ ((Finset.range I).filter fun i => a ≤ α i).card := by
  obtain ⟨S, hS, hs⟩ := exit_records hd hC hM hρ hρ' hgap hdeep hinit hexit hbefore hstep
  refine hS.ge.trans (Finset.card_le_card ?_)
  intro i hi
  obtain ⟨_, hlt, hβ, hτ, hfirst, hanc, _⟩ := hs i hi
  have hsmall := (hΘ i hlt).trans (mul_lt_mul_of_pos_left hβ hb)
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt,
    (hdetect i hlt hβ hτ hfirst hanc).resolve_left hsmall.not_ge⟩

/-- Direct dichotomy using detection for positive β up through threshold τ. -/
theorem theta_or_alpha_count (hb : 0 < b)
    (hdetect : ∀ i < I, 0 < β i → β i ≤ τ → M * ρ^i ≤ β i →
      (∀ j ≤ i, ρ^(i-j) * β j ≤ M * β i) → b * β i ≤ Θ i ∨ a ≤ α i) :
    (∃ i < I, b * d0 ≤ Θ i) ∨ N ≤ ((Finset.range I).filter fun i => a ≤ α i).card := by
  by_cases hΘ : ∃ i < I, b * d0 ≤ Θ i
  · exact Or.inl hΘ
  refine Or.inr (alpha_count hd hC hM hρ hρ' hgap hdeep hinit hexit hbefore hstep hb
    (fun i hi hβ => hdetect i hi (hd.trans hβ)) ?_)
  exact fun i hi => lt_of_not_ge fun hle => hΘ ⟨i, hi, hle⟩

end Exit
end RecordGrowth
end Parabolic
