-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Partition

@[expose] public section
open Set
noncomputable section
namespace Parabolic
namespace TimePartition

variable {d : ℕ} {δ : Diff d} {J : Finset (Point d)} {E : Set (Point d)}
variable {r B A a : ℝ} {N : ℕ} {θ τ : Point d → Point d → ℝ} {U : Point d}

/-- Neither multiplier needs to be continuous for this support inclusion. -/
theorem multiply_support (h : TimePartition δ J E r B N θ τ) (hU : U ∈ J)
    (F G : Point d → ℝ) :
    tsupport (fun x => θ U x * G x + τ U x * F x) ⊆ closedBall δ U (2 * r) := by
  obtain ⟨hθ, hτ⟩ := h.support U hU
  exact (tsupport_add (fun x => θ U x * G x) (fun x => τ U x * F x)).trans
    (union_subset (tsupport_mul_subset_left.trans hθ) (tsupport_mul_subset_left.trans hτ))

/-- The derivative weights cancel and the original partition reproduces G. -/
theorem sum_multiply (h : TimePartition δ J E r B N θ τ) (F G : Point d → ℝ)
    {x : Point d} (hx : x ∈ E) :
    (∑ U ∈ J, (θ U x * G x + τ U x * F x)) = G x := by
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, h.sum_one x hx,
    h.sum_zero x hx, one_mul, zero_mul, add_zero]

/-- A globally Lipschitz weight only needs local data on its support.
Across the boundary, use the weight difference against the one local value. -/
theorem weighted_local_bounds {w f : Point d → ℝ} {S : Set (Point d)} {W L M : ℝ}
    (hr : 0 < r) (hW : 0 ≤ W) (hM : 0 ≤ M) (hs : tsupport w ⊆ S)
    (hw : ∀ x, |w x| ≤ W) (hl : ∀ x y, |w x - w y| ≤ L / r * gauge (δ x y))
    (hf : ∀ x ∈ S, |f x| ≤ M)
    (hd : ∀ x ∈ S, ∀ y ∈ S, |f x - f y| ≤ M / r * gauge (δ x y)) :
    (∀ x, |w x * f x| ≤ W * M) ∧
    ∀ x y, |w x * f x - w y * f y| ≤ (W + L) * M / r * gauge (δ x y) := by
  have hz (x) (hx : x ∉ S) : w x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (hs h)
  constructor
  · intro x
    by_cases hx : x ∈ S
    · rw [abs_mul]
      exact mul_le_mul (hw x) (hf x hx) (abs_nonneg _) hW
    rw [hz x hx, zero_mul, abs_zero]
    exact mul_nonneg hW hM
  intro x y
  let D := gauge (δ x y)
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have he : (W + L) * M / r * D = W * (M / r * D) + L / r * D * M := by ring
  rw [he]
  by_cases hb : x ∈ S ∧ y ∈ S
  · exact NetPartition.mul_diff (hw x) (hf y hb.2) (hl x y) (hd x hb.1 y hb.2)
  refine le_trans ?_ (le_add_of_nonneg_left (show 0 ≤ W * (M / r * D) by positivity))
  have hwd := hl x y
  by_cases hx : x ∈ S
  · have hy : y ∉ S := fun h => hb ⟨hx, h⟩
    rw [hz y hy, sub_zero] at hwd
    rw [hz y hy, zero_mul, sub_zero, abs_mul]
    exact mul_le_mul hwd (hf x hx) (abs_nonneg _) ((abs_nonneg _).trans hwd)
  rw [hz x hx, zero_sub, abs_neg] at hwd
  rw [hz x hx, zero_mul, zero_sub, abs_neg, abs_mul]
  by_cases hy : y ∈ S
  · exact mul_le_mul hwd (hf y hy) (abs_nonneg _) ((abs_nonneg _).trans hwd)
  rw [hz y hy, abs_zero, zero_mul]
  exact mul_nonneg ((abs_nonneg _).trans hwd) hM

/-- One constant for both the size and Lipschitz bounds at every scale. -/
def multiplyConstant (A B : ℝ) (N : ℕ) : ℝ :=
  (1 + |(N : ℝ) * B|) * (1 + 4 * |(N : ℝ) * B|) * A

theorem multiplyConstant_pos (hA : 0 < A) (B : ℝ) (N : ℕ) : 0 < multiplyConstant A B N := by
  unfold multiplyConstant
  positivity

/-- Local data on the triple ball give global estimates on the weighted sum.
The only restrictions on the geometry are those in the given partition. -/
theorem local_multiply (h : TimePartition δ J E r B N θ τ) (hU : U ∈ J)
    (hr : 0 < r) (hA : 0 < A) (ha : 0 ≤ a) {F G : Point d → ℝ}
    (hF : ∀ x ∈ closedBall δ U (3 * r), |F x| ≤ A * a)
    (hG : ∀ x ∈ closedBall δ U (3 * r), |G x| ≤ A * a)
    (hFl : ∀ x ∈ closedBall δ U (3 * r), ∀ y ∈ closedBall δ U (3 * r),
      |F x - F y| ≤ A * a / r * gauge (δ x y))
    (hGl : ∀ x ∈ closedBall δ U (3 * r), ∀ y ∈ closedBall δ U (3 * r),
      |G x - G y| ≤ A * a / r * gauge (δ x y)) :
    let H := fun x => θ U x * G x + τ U x * F x
    tsupport H ⊆ closedBall δ U (2 * r) ∧
    (∀ x, |H x| ≤ multiplyConstant A B N * a) ∧
    ∀ x y, |H x - H y| ≤ multiplyConstant A B N * a / r * gauge (δ x y) := by
  have hsub : closedBall δ U (2 * r) ⊆ closedBall δ U (3 * r) :=
    fun _ hx => le_trans hx (show 2 * r ≤ 3 * r by linarith)
  obtain ⟨hsθ, hsτ⟩ := h.support U hU
  have hθ (x) : |θ U x| ≤ 1 := by
    obtain ⟨h₁, h₂⟩ := h.range U hU x
    rwa [abs_of_nonneg h₁]
  have ht : 0 ≤ (N : ℝ) * B := (abs_nonneg _).trans (h.size U hU U)
  have hM := mul_nonneg hA.le ha
  obtain ⟨bθ, lθ⟩ := weighted_local_bounds hr zero_le_one hM
    (hsθ.trans hsub) hθ (h.lip U hU) hG hGl
  obtain ⟨bτ, lτ⟩ := weighted_local_bounds hr ht hM
    (hsτ.trans hsub) (h.size U hU) (h.lip_time U hU) hF hFl
  refine ⟨h.multiply_support hU F G, ?_, ?_⟩
  · intro x
    refine (abs_add_le _ _).trans ((add_le_add (bθ x) (bτ x)).trans ?_)
    rw [multiplyConstant, abs_of_nonneg ht]
    calc
      _ = (1 + (N : ℝ) * B) * (1 : ℝ) * A * a := by ring
      _ ≤ _ := by gcongr; exact le_add_of_nonneg_right (by positivity)
  · intro x y
    dsimp only
    rw [add_sub_add_comm]
    refine (abs_add_le _ _).trans ((add_le_add (lθ x y) (lτ x y)).trans_eq ?_)
    rw [multiplyConstant, abs_of_nonneg ht]
    ring

/-- The constant is fixed even before choosing the dimension and difference map. -/
theorem exists_local_multiply (hA : 0 < A) (B : ℝ) (N : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ {d : ℕ} {δ : Diff d} {J : Finset (Point d)} {E : Set (Point d)}
      {r a : ℝ} {θ τ : Point d → Point d → ℝ} {U : Point d},
      TimePartition δ J E r B N θ τ → U ∈ J → 0 < r → 0 ≤ a →
      ∀ F G : Point d → ℝ,
      (∀ x ∈ closedBall δ U (3 * r), |F x| ≤ A * a) →
      (∀ x ∈ closedBall δ U (3 * r), |G x| ≤ A * a) →
      (∀ x ∈ closedBall δ U (3 * r), ∀ y ∈ closedBall δ U (3 * r),
        |F x - F y| ≤ A * a / r * gauge (δ x y)) →
      (∀ x ∈ closedBall δ U (3 * r), ∀ y ∈ closedBall δ U (3 * r),
        |G x - G y| ≤ A * a / r * gauge (δ x y)) →
      let H := fun x => θ U x * G x + τ U x * F x
      tsupport H ⊆ closedBall δ U (2 * r) ∧ (∀ x, |H x| ≤ D * a) ∧
        ∀ x y, |H x - H y| ≤ D * a / r * gauge (δ x y) := by
  refine ⟨multiplyConstant A B N, multiplyConstant_pos hA B N, ?_⟩
  intro d δ J E r a θ τ U h hU hr ha F G
  exact h.local_multiply hU hr hA ha

end TimePartition
end Parabolic
