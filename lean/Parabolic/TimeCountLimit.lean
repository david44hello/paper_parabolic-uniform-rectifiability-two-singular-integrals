-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.TimeCard
public import Parabolic.ProjectionLimit

@[expose] public section
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Parabolic

variable {d : ℕ} {μ : ℕ → Measure (Point d)} {ν : Measure (Point d)}
  {α c : ℝ}

theorem timeCount_limit (hcount : ∀ j, TimeCount (μ j) α c)
    (happrox : ∀ p ∈ ν.support, ∃ x : ℕ → Point d,
      (∀ j, x j ∈ (μ j).support) ∧ Tendsto x atTop (𝓝 p))
    (hlim : ∀ σ : ℕ → ℕ, StrictMono σ → ∀ (q : ℕ → Point d) (z : Point d),
      (∀ j, q j ∈ (μ (σ j)).support) → Tendsto q atTop (𝓝 z) → z ∈ ν.support) :
    TimeCount ν α c := by
  classical
  intro p hp r hr hd h hh hh1
  obtain ⟨x, hx, ht⟩ := happrox p hp
  obtain ⟨σ, hσ, hgood⟩ := extraction_of_eventually_atTop
    ((hd.eventually_par_of_support_approx happrox).and
      (eventually_closedBall_par_subset ht (lt_add_one r)))
  let m : ℕ := ⌈c * h ^ (-α)⌉₊
  have hex (j : ℕ) : ∃ f : Fin m → Point d,
      (∀ i, f i ∈ (μ (σ j)).support ∩ closedBall par (x (σ j)) r) ∧
      ∀ i k, i ≠ k → h * r ^ 2 ≤ |(f i).2 - (f k).2| := by
    obtain ⟨S, hsub, hcard, hpair⟩ :=
      hcount (σ j) _ (hx (σ j)) r hr (hgood j).1 h hh hh1
    have hm : m ≤ Fintype.card ↥S := by
      rw [Fintype.card_coe]
      exact Nat.ceil_le.mpr hcard
    let e : Fin m ↪ ↥S :=
      (Fin.castLEEmb hm).trans (Fintype.equivFin ↥S).symm.toEmbedding
    refine ⟨fun i => (e i).val, fun i => hsub (e i).property, ?_⟩
    intro i k hik
    exact hpair (e i).property (e k).property
      (fun he => hik (e.injective (Subtype.ext he)))
  choose q hq hsep using hex
  let K : Fin m → Set (Point d) := fun _ => closedBall par p (r + 1)
  have hK (i : Fin m) : IsCompact (K i) := isCompact_closedBall_par p (r + 1)
  have hmem (j : ℕ) : q j ∈ univ.pi K := by
    intro i _
    exact (hgood j).2 (hq j i).2
  obtain ⟨z, _, τ, hτ, hzt⟩ := (isCompact_univ_pi hK).isSeqCompact hmem
  have hqz (i : Fin m) : Tendsto (fun j => q (τ j) i) atTop (𝓝 (z i)) :=
    tendsto_pi_nhds.mp hzt i
  have hστ := hσ.comp hτ
  have htx := ht.comp hστ.tendsto_atTop
  have hz (i : Fin m) : z i ∈ ν.support ∩ closedBall par p r := by
    refine ⟨hlim (σ ∘ τ) hστ (fun j => q (τ j) i) (z i)
      (fun j => (hq (τ j) i).1) (hqz i), ?_⟩
    change gauge (p - z i) ≤ r
    exact le_of_tendsto ((continuous_gauge.tendsto _).comp (htx.sub (hqz i)))
      (Eventually.of_forall fun j => (hq (τ j) i).2)
  have htime (i : Fin m) : Tendsto (fun j => (q (τ j) i).2) atTop (𝓝 (z i).2) :=
    (continuous_snd.tendsto (z i)).comp (hqz i)
  have hgap (i k : Fin m) (hik : i ≠ k) :
      h * r ^ 2 ≤ |(z i).2 - (z k).2| :=
    ge_of_tendsto ((htime i).sub (htime k)).abs
      (Eventually.of_forall fun j => hsep (τ j) i k hik)
  have hinj : Function.Injective z := by
    intro i k he
    by_contra hik
    have hle := hgap i k hik
    rw [he, sub_self, abs_zero] at hle
    exact (mul_pos hh (sq_pos_of_pos hr)).not_ge hle
  refine ⟨Finset.univ.image z, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact hz i
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    exact Nat.le_ceil _
  · intro y hy w hw hyw
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hw
    exact hgap i k (fun he => hyw (congrArg z he))

end Parabolic
