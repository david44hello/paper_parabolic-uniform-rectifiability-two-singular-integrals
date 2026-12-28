-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Shells

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Parabolic

/-- Subtract the far spatial tail and the cost of the nearest times from n
positive time shells. The measure can already be restricted to the test interval. -/
theorem compensated_shells {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {ρ f : X → ℝ} {α C τ R b c E D : ℝ}
    (hρ : Measurable ρ) (hf : Integrable f μ)
    (hα : 0 < α) (hC : 0 < C) (hτ : 0 < τ) (hlt : τ < 1)
    (hcost : C * τ ^ α ≤ 1 / (2*C)) (hR : 0 < R)
    (hb : ∀ r : ℝ, 0 < r → r ≤ R →
       r ^ α / C ≤ μ.real {x | ρ x < r} ∧ μ.real {x | ρ x < r} ≤ C * r ^ α)
    (n : ℕ) (hu : 0 < b) (hu' : b ≤ τ ^ n * R)
    (hc : 0 < c) (hE : 0 ≤ E)
    (hnear : ∀ᵐ x ∂μ, ρ x < b → -D ≤ f x)
    (hfar : ∀ᵐ x ∂μ, b ≤ ρ x → c * ρ x ^ (-α) - E ≤ f x) :
    c * ((n : ℝ) / (4*C)) - E * μ.real univ - D * μ.real {x | ρ x < b} ≤
      ∫ x, f x ∂μ := by
  let S := {x | ρ x < b}
  let g := S.indicator (fun _ => D)
  let F := fun x => (f x + E + g x) / c
  have hm : MeasurableSet S := measurableSet_lt hρ measurable_const
  have hg : Integrable g μ := (integrable_const D).indicator hm
  have hi : Integrable F μ := ((hf.add (integrable_const E)).add hg).div_const c
  have hl : ∀ᵐ x ∂μ, b ≤ ρ x → ρ x ^ (-α) ≤ F x := by
    filter_upwards [hfar] with x hx
    intro ht
    unfold F g
    rw [indicator_of_notMem (show x ∉ S from not_lt.mpr ht), le_div_iff₀ hc]
    linarith [hx ht]
  have hn : 0 ≤ᵐ[μ] F := by
    filter_upwards [hnear,hl] with x hx hy
    change 0 ≤ F x
    rcases lt_or_ge (ρ x) b with h|h
    · unfold F g
      rw [indicator_of_mem (show x ∈ S from h)]
      exact div_nonneg (by linarith [hx h]) hc.le
    · exact (Real.rpow_nonneg (hu.le.trans h) _).trans (hy h)
  have hs : (n : ℝ) / (4*C) ≤ ∫ x in shell ρ (τ^n*R) R, F x ∂μ := by
    apply shell_sum_lower hρ hα hC hτ hlt hcost hR
      (fun r hr hrR => ⟨measure_ne_top μ _,hb r hr hrR⟩) n hi.integrableOn
    filter_upwards [hl] with x hx
    intro h
    have hxb := hu'.trans h.1
    exact le_trans (half_le_self (Real.rpow_nonneg (hu.le.trans hxb) _)) (hx hxb)
  have htot : (n : ℝ) / (4*C) ≤ ∫ x, F x ∂μ := by
    refine hs.trans ?_
    rw [← setIntegral_univ (f := F) (μ := μ)]
    apply setIntegral_mono_set hi.integrableOn (ae_restrict_of_ae hn)
    exact Eventually.of_forall (subset_univ _)
  have hgint : (∫ x, g x ∂μ) = μ.real S * D := by
    unfold g
    rw [integral_indicator hm, setIntegral_const, smul_eq_mul]
  have hfe : Integrable (fun x => f x + E) μ := hf.add (integrable_const E)
  unfold F at htot
  rw [integral_div, integral_add hfe hg, integral_add hf (integrable_const E),
    hgint, integral_const, smul_eq_mul, le_div_iff₀ hc] at htot
  change c * ((n : ℝ) / (4*C)) - E * μ.real univ - D * μ.real S ≤ _
  linarith


/-- The near-cutoff bound is independent of a because 2α = s - j. -/
theorem near_cutoff_cost {s a α A C u : ℝ} {j : ℕ} (ha : 0 < a)
    (hα : 2*α = s - (j:ℝ)) (hA : 0 ≤ A) (hu : u ≤ C * (a^2)^α) :
    (A * a^((j:ℝ)-s)) * u ≤ A*C := by
  have he : a^((j:ℝ)-s) * (a^2)^α = 1 := by
    rw [← Real.rpow_natCast_mul ha.le, ← Real.rpow_add ha]
    norm_num
    rw [show (j:ℝ) - s + 2*α = 0 by linarith, Real.rpow_zero]
  calc
    _ ≤ (A * a^((j:ℝ)-s)) * (C * (a^2)^α) :=
      mul_le_mul_of_nonneg_left hu (by positivity)
    _ = (A*C) * (a^((j:ℝ)-s) * (a^2)^α) := by ring
    _ = A*C := by rw [he, mul_one]

/-- For any desired lower bound L, a single cutoff works simultaneously for
all test integrands with the same growth, far-field and near-field constants. -/
theorem uniform_time_shells {j : ℕ} {s α C R c E A V : ℝ}
    (hα : 0 < α) (hα' : 2*α = s - (j:ℝ)) (hC : 0 < C) (hR : 0 < R)
    (hc : 0 < c) (hE : 0 ≤ E) (hA : 0 ≤ A) (L : ℝ) :
    ∃ a : ℝ, 0 < a ∧ a ^ 2 < R ∧
      ∀ (ν : Measure ℝ) [IsFiniteMeasure ν], ν.real univ ≤ V →
        ∀ (t : ℝ) (f : ℝ → ℝ), Integrable f ν →
        (∀ r : ℝ, 0 < r → r ≤ R → r ^ α / C ≤ ν.real (Ioo (t-r) (t+r)) ∧
          ν.real (Ioo (t-r) (t+r)) ≤ C * r ^ α) →
        (∀ᵐ u ∂ν, |t-u| < a ^ 2 → -(A * a ^ ((j:ℝ)-s)) ≤ f u) →
        (∀ᵐ u ∂ν, a ^ 2 ≤ |t-u| → c * |t-u| ^ (-α) - E ≤ f u) →
        L ≤ ∫ u, f u ∂ν := by
  obtain ⟨τ,hτ,hτ1,hcost⟩ := exists_shell_ratio hα hC
  obtain ⟨n,hn⟩ := exists_nat_gt (((L + E*V + A*C) / c) * (4*C))
  let a := Real.sqrt (τ ^ n * R / 2)
  have ha : 0 < a := by unfold a; positivity
  have hsq : a ^ 2 = τ ^ n * R / 2 := Real.sq_sqrt (by positivity)
  have hsmall : a ^ 2 < τ ^ n * R := by rw [hsq]; exact half_lt_self (by positivity)
  have hr := hsmall.trans_le (mul_le_of_le_one_left hR.le (pow_le_one₀ hτ.le hτ1.le))
  refine ⟨a,ha,hr,?_⟩
  intro ν _ hv t f hf hb hnear hfar
  have he (r : ℝ) : {u | |t-u| < r} = Ioo (t-r) (t+r) := by
    ext u
    simp only [mem_ofPred_eq, mem_Ioo, abs_lt]
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  have grow (r : ℝ) (hr₀ : 0 < r) (hrR : r ≤ R) :
      r ^ α / C ≤ ν.real {u | |t-u| < r} ∧ ν.real {u | |t-u| < r} ≤ C * r ^ α := by
    rw [he]; exact hb r hr₀ hrR
  have h := compensated_shells (ρ := fun u => |t-u|) (by fun_prop) hf hα hC hτ hτ1 hcost
    hR grow n (by positivity) hsmall.le hc hE hnear hfar
  have hnearCost := near_cutoff_cost ha hα' hA (grow _ (by positivity) hr.le).2
  have hbig := (div_lt_iff₀ hc).mp ((lt_div_iff₀ (by positivity : 0 < 4*C)).mpr hn)
  refine le_trans ?_ h
  linarith [mul_le_mul_of_nonneg_left hv hE]

end Parabolic
