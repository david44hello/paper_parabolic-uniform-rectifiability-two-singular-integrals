-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.OddResponse
public import Parabolic.OddGeometric

@[expose] public section
noncomputable section
namespace Parabolic.Odd

variable {d k : ℕ} {s A B u : ℝ}

/-- Uniform block bounds and quadratic decay of the convolution with each
vertical plane, in units of the dilation radius. -/
structure Response (k : ℕ) (s B : ℝ) (H : Point d → ℝ) : Prop where
  block : SmoothBlock B H
  odd : spatialOdd H
  vanish : ∀ z, 4 ≤ gauge z → H z = 0
  plane : ∀ r : ℝ, 0 < r → ∀ (a : Space d) (L : Space k →ₗᵢ[ℝ] Space d) (x : Point d),
    |conv (verticalVolume a L) (dilated s r H) x| ≤
      B * (spatialDistance a (LinearMap.range L.toLinearMap) x / r) ^ 2

theorem Response.mono {H : Point d → ℝ} (h : Response k s A H) (hle : A ≤ B) :
    Response k s B H :=
  ⟨h.block.mono hle, h.odd, h.vanish, fun r hr a L x =>
    (h.plane r hr a L x).trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _))⟩

/-- Both cancellation factors use the plane estimate on the original
profile supported in the gauge-two ball. -/
theorem cancel_response (d k : ℕ) (hs : s = (k : ℝ) + 2) (hA : 0 < A) (hu : 1 / 2 ≤ u) :
    ∃ B : ℝ, 0 < B ∧ ∀ H : Point d → ℝ, SmoothBlock A H → spatialOdd H →
      (∀ z, 2 ≤ gauge z → H z = 0) → Response k s B (cancel s u H) := by
  have hu₀ : 0 < u := by linarith
  obtain ⟨C, hC, hblock⟩ := exists_cancel_bound hA s hu₀
  obtain ⟨D, _, hplane⟩ := conv_cancel_bound k d hs hA hu₀
  refine ⟨max C D, hC.trans_le (le_max_left _ _), ?_⟩
  intro H h ho hz
  refine ⟨(hblock h).mono (le_max_left _ _), ho.cancel s u, cancel_vanish hz s hu, ?_⟩
  intro r hr a L x
  exact (hplane H h ho hz r hr a L x).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))

/-- The cancelled coarser-level combinations are odd under inversion. -/
theorem anti_response (d k : ℕ) (hs : s = (k : ℝ) + 2) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ (I : Finset ℤ) (H : ℤ → Point d → ℝ),
      (∀ j ∈ I, SmoothBlock A (H j)) → (∀ j ∈ I, spatialOdd (H j)) →
      (∀ j ∈ I, ∀ z, H j (-z) = -H j z) →
      (∀ j ∈ I, ∀ z, 2 ≤ gauge z → H j z = 0) →
      ∀ i : ℤ, let G := cancel s 2 (antiMix I H i)
        Response k s B G ∧ ∀ z, G (-z) = -G z := by
  obtain ⟨B, hB, hb⟩ := cancel_response d k hs (by positivity : 0 < 2 * A)
    (by norm_num : (1 : ℝ) / 2 ≤ 2)
  refine ⟨B, hB, ?_⟩
  intro I H h ho hp hz i
  exact ⟨hb _ (antiMix_block hA.le h i) (antiMix_spatialOdd ho i)
    (fun z h₂ => antiMix_zero (fun j hj => hz j hj z h₂) i),
    cancel_odd (antiMix_odd hp i) s 2⟩

/-- First mix the component primitives, then cancel at half scale. The
time derivative acquires the two extra powers in the symmetric shift. -/
theorem symm_response (d k : ℕ) (hs : s = (k : ℝ) + 2) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ (I : Finset ℤ) (H : ℤ → Point d → ℝ),
      (∀ j ∈ I, SmoothBlock A (H j)) → (∀ j ∈ I, spatialOdd (H j)) →
      (∀ j ∈ I, ∀ z, H j (-z) = H j z) →
      (∀ j ∈ I, ∀ z, 2 ≤ gauge z → H j z = 0) →
      ∃ F : ℤ → Point d → ℝ, ∀ i : ℤ,
        let G := cancel (s + 2) (1 / 2) (symmMix I H i)
        Response k s B (F i) ∧ SmoothBlock B G ∧ (∀ z, 4 ≤ gauge z → G z = 0) ∧
        ∀ x t, HasDerivAt (fun v => F i (x, v)) (G (x, t)) t := by
  obtain ⟨C, hC, hprim⟩ := odd_primitive d hA
  obtain ⟨D, hD, hresp⟩ := cancel_response d k hs (by positivity : 0 < 2 * C) le_rfl
  obtain ⟨E, _, hderiv⟩ := exists_cancel_bound (by positivity : 0 < 2 * A)
    (s + 2) (by norm_num : (0 : ℝ) < 1 / 2)
  refine ⟨max D E, hD.trans_le (le_max_left _ _), ?_⟩
  intro I H h ho hp hz
  choose! P hb hpo _ hpz hd using
    fun j hj => hprim (H j) (h j hj) (ho j hj) (hp j hj) (hz j hj)
  refine ⟨fun i => cancel s (1 / 2) (symmMix I P i), ?_⟩
  intro i
  have hr := hresp _ (symmMix_block hC.le hb i) (symmMix_spatialOdd hpo i)
    (fun z h₂ => symmMix_zero (fun j hj => hpz j hj z h₂) i)
  exact ⟨hr.mono (le_max_left _ _), (hderiv (symmMix_block hA.le h i)).mono (le_max_right _ _),
    cancel_half_vanish (fun z h₂ => symmMix_zero (fun j hj => hz j hj z h₂) i) (s + 2),
    cancel_symmMix_hasDerivAt s hd i⟩

end Parabolic.Odd
