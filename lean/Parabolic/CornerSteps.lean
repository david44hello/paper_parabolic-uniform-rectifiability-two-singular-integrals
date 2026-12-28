-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.CornerProduct
public import Parabolic.Corners

@[expose] public section
open Set GeometricMeasureTheory
noncomputable section
namespace Parabolic

private theorem cantor_endpoint_step {x r : ℝ} (hx : x ∈ symmetricCantorSet (1 / 4))
    (hr : 0 < r) (hr1 : r < 1) :
    ∃ y ∈ symmetricCantorSet (1 / 4), r / 128 ≤ |y - x| ∧ |y - x| ≤ r / 16 := by
  obtain ⟨a, t, ht, ht', ⟨hax, hxa⟩, ha, hb⟩ := cornerScale hx hr hr1
  by_cases h : x ≤ a + t / 2
  · refine ⟨a + t, hb, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr hxa)]
    constructor <;> linarith
  · refine ⟨a, ha, ?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr hax)]
    constructor <;> linarith

private theorem interval_step {x r : ℝ} (hx : x ∈ Icc 0 1) (hr : 0 < r) (hr1 : r < 1) :
    ∃ y ∈ Icc (0 : ℝ) 1, r / 128 ≤ |y - x| ∧ |y - x| ≤ r / 16 := by
  obtain ⟨hx0, hx1⟩ := hx
  by_cases h : x ≤ 1 / 2
  · refine ⟨x + r / 16, ⟨by linarith, by linarith⟩, ?_⟩
    rw [abs_of_nonneg (by linarith : 0 ≤ x + r / 16 - x)]
    constructor <;> linarith
  · refine ⟨x - r / 16, ⟨by linarith, by linarith⟩, ?_⟩
    rw [abs_of_nonpos (by linarith : x - r / 16 - x ≤ 0)]
    constructor <;> linarith

private def cornerFactor (k : ℕ) : Fin (2 + (k + 1)) → Set ℝ :=
  Fin.append (fun _ : Fin 2 => symmetricCantorSet (1 / 4))
    (fun _ : Fin (k + 1) => Icc 0 1)

private theorem corner_factor_step {k : ℕ} (i : Fin (2 + (k + 1))) {x r : ℝ}
    (hx : x ∈ cornerFactor k i) (hr : 0 < r) (hr1 : r < 1) :
    ∃ y ∈ cornerFactor k i, r / 128 ≤ |y - x| ∧ |y - x| ≤ r / 16 := by
  induction i using Fin.addCases
  · rw [cornerFactor, Fin.append_left] at hx ⊢
    exact cantor_endpoint_step hx hr hr1
  · rw [cornerFactor, Fin.append_right] at hx ⊢
    exact interval_step hx hr hr1

private theorem corner_mem_factor {k d : ℕ} (hd : k + 3 ≤ d) {p : Point d}
    (hp : p ∈ (cornerMeasure hd).support) (i : Fin (2 + (k + 1))) :
    p.1 (cornerIndex hd i) ∈ cornerFactor k i := by
  obtain ⟨_, ha, hb, _⟩ := (mem_support_cornerMeasure_iff hd p).mp hp
  induction i using Fin.addCases with
  | left j => rw [cornerFactor, Fin.append_left]; exact ha j
  | right j => rw [cornerFactor, Fin.append_right]; exact hb j

private theorem corner_realize {k d : ℕ} (hd : k + 3 ≤ d) (f : Fin (2 + (k + 1)) → ℝ)
    (hf : ∀ j, f j ∈ cornerFactor k j) :
    ∃ q ∈ (cornerMeasure hd).support, ∀ j, q.1 (cornerIndex hd j) = f j := by
  let a : Space 2 := WithLp.toLp 2 fun j => f (j.castAdd (k + 1))
  let b : Fin (k + 1) → ℝ := fun j => f (j.natAdd 2)
  have ha (j : Fin 2) : a j ∈ symmetricCantorSet (1 / 4) := by
    simpa only [cornerFactor, Fin.append_left] using hf (j.castAdd (k + 1))
  have hb (j : Fin (k + 1)) : b j ∈ Icc (0 : ℝ) 1 := by
    simpa only [cornerFactor, Fin.append_right] using hf (j.natAdd 2)
  have hx : (a, b) ∈ cornerDomain k :=
    ⟨⟨ha 0, ha 1⟩, fun j => (hb j).1, fun j => (hb j).2⟩
  refine ⟨_, cornerPoint_mem_support hd hx, ?_⟩
  intro j
  induction j using Fin.addCases
  · rw [cornerPoint_dust]
  · rw [cornerPoint_cube]

/-- When two support points agree off one active axis, their parabolic distance
is exactly the displacement along that axis. -/
theorem corner_gauge_single {k d : ℕ} (hd : k + 3 ≤ d) {p q : Point d}
    (hp : p ∈ (cornerMeasure hd).support) (hq : q ∈ (cornerMeasure hd).support)
    (i : Fin (2 + (k + 1)))
    (h : ∀ l : Fin (2 + (k + 1)), l ≠ i → q.1 (cornerIndex hd l) = p.1 (cornerIndex hd l)) :
    gauge (par p q) = |q.1 (cornerIndex hd i) - p.1 (cornerIndex hd i)| := by
  have hs : gauge (par p q) ^ 2 =
      ∑ j, dist (q.1 (cornerIndex hd j)) (p.1 (cornerIndex hd j)) ^ 2 := by
    rw [support_cornerMeasure] at hp hq
    obtain ⟨x, _, rfl⟩ := hp
    obtain ⟨y, _, rfl⟩ := hq
    rw [Fin.sum_univ_add, gauge_cornerPoint, dist_comm, cornerPoint_dist_sq,
      PiLp.dist_sq_eq_of_L2]
    simp only [cornerPoint_dust, cornerPoint_cube]
  rw [Finset.sum_eq_single i] at hs
  · rw [Real.dist_eq] at hs
    exact (sq_eq_sq₀ (Real.sqrt_nonneg _) (abs_nonneg _)).mp hs
  · intro j _ hji
    rw [h j hji, dist_self]
    norm_num
  · simp

theorem corner_steps {k d : ℕ} (hd : k + 3 ≤ d) (p : Point d) (hp : p ∈ (cornerMeasure hd).support)
    (r : ℝ) (hr : 0 < r) (hr1 : r < 1) (i : Fin (2 + (k+1))) :
    ∃ q ∈ (cornerMeasure hd).support, q ∈ ball par p (r / 2) ∧
      r / 128 ≤ |q.1 (cornerIndex hd i) - p.1 (cornerIndex hd i)| ∧
      ∀ l : Fin (2+(k+1)), l ≠ i → q.1 (cornerIndex hd l) = p.1 (cornerIndex hd l) := by
  obtain ⟨y, hy, hlo, hhi⟩ := corner_factor_step i (corner_mem_factor hd hp i) hr hr1
  let f := Function.update (fun j => p.1 (cornerIndex hd j)) i y
  have hf (j) : f j ∈ cornerFactor k j := by
    by_cases hj : j = i
    · subst j
      simpa [f] using hy
    · rw [show f j = p.1 (cornerIndex hd j) from Function.update_of_ne hj _ _]
      exact corner_mem_factor hd hp j
  obtain ⟨q, hq, he⟩ := corner_realize hd f hf
  have hi : q.1 (cornerIndex hd i) = y := by simp [he, f]
  have hoff (l) (hl : l ≠ i) : q.1 (cornerIndex hd l) = p.1 (cornerIndex hd l) :=
    (he l).trans (Function.update_of_ne hl _ _)
  refine ⟨q, hq, ?_, by rw [hi]; exact hlo, hoff⟩
  change gauge (par p q) < r / 2
  rw [corner_gauge_single hd hp hq i hoff, hi]
  exact hhi.trans_lt (by linarith)

end Parabolic
