-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Definitions

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology RealInnerProductSpace
noncomputable section
namespace Parabolic

/-- A single ultrafilter gives simultaneous scalar limits. Riesz representation
turns the resulting bounded bilinear form into an operator with the same bound. -/
theorem exists_weak_operator_limit {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (A : ℕ → H →L[ℝ] H)
    {M : ℝ} (hM : 0 ≤ M) (hA : ∀ n, ‖A n‖ ≤ M) (u : Ultrafilter ℕ) :
    ∃ T : H →L[ℝ] H, ‖T‖ ≤ M ∧ ∀ x y : H,
      Tendsto (fun n => ⟪A n x, y⟫) (u : Filter ℕ) (𝓝 ⟪T x, y⟫) := by
  have hex (x y : H) : ∃ t : ℝ, ‖t‖ ≤ M * ‖x‖ * ‖y‖ ∧
      Tendsto (fun n => ⟪A n x, y⟫) (u : Filter ℕ) (𝓝 t) := by
    let R := M * ‖x‖ * ‖y‖
    have hb (n : ℕ) : ⟪A n x, y⟫ ∈ Icc (-R) R :=
      abs_le.mp ((abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right ((A n).le_of_opNorm_le (hA n) x) (norm_nonneg y)))
    obtain ⟨t,ht,hl⟩ := (isCompact_Icc (a := -R) (b := R)).ultrafilter_le_nhds'
      (u.map (fun n => ⟪A n x, y⟫)) (Ultrafilter.mem_map.mpr (Eventually.of_forall hb))
    exact ⟨t, by rw [Real.norm_eq_abs]; exact abs_le.mpr ht, hl⟩
  choose B hB ht using hex
  have h₁ (x x' y : H) : B (x+x') y = B x y + B x' y := by
    apply tendsto_nhds_unique (ht (x+x') y)
    simpa only [map_add, inner_add_left] using (ht x y).add (ht x' y)
  have h₂ (c : ℝ) (x y : H) : B (c • x) y = c • B x y := by
    apply tendsto_nhds_unique (ht (c • x) y)
    simpa only [map_smul, real_inner_smul_left, smul_eq_mul] using (ht x y).const_mul c
  have h₃ (x y y' : H) : B x (y+y') = B x y + B x y' := by
    apply tendsto_nhds_unique (ht x (y+y'))
    simpa only [inner_add_right] using (ht x y).add (ht x y')
  have h₄ (c : ℝ) (x y : H) : B x (c • y) = c • B x y := by
    apply tendsto_nhds_unique (ht x (c • y))
    simpa only [real_inner_smul_right, smul_eq_mul] using (ht x y).const_mul c
  let L := LinearMap.mk₂ ℝ B h₁ h₂ h₃ h₄
  let C := L.mkContinuous₂ M hB
  have hC : ‖C‖ ≤ M := L.mkContinuous₂_norm_le hM hB
  refine ⟨InnerProductSpace.continuousLinearMapOfBilin C, ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_bound _ hM
    intro x
    change ‖(InnerProductSpace.toDual ℝ H).symm (C x)‖ ≤ _
    rw [LinearIsometryEquiv.norm_map]
    exact C.le_of_opNorm_le hC x
  · intro x y
    rw [InnerProductSpace.continuousLinearMapOfBilin_apply]
    exact ht x y

variable {d : ℕ} {δ : Diff d} {μ : Measure (Point d)} {K : Point d → ℝ} {M : ℝ}

/-- The sharp annular truncation descends to L². Its action agrees almost
everywhere with the integral for every representative of the input. -/
theorem Annular.truncation_operator (h : Annular δ μ K M) (hM : 0 ≤ M)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∃ A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, ‖A‖ ≤ M ∧
      ∀ (f : Point d → ℝ) (hf : MemLp f 2 μ),
        ⇑(A (hf.toLp f)) =ᵐ[μ] integralOn δ μ K f (Ioo a b) := by
  have ht (x : Lp ℝ 2 μ) := h a b ha hab x (Lp.memLp x)
  let A := fun x : Lp ℝ 2 μ => (ht x).2.1.toLp (integralOn δ μ K x (Ioo a b))
  have hA (x : Lp ℝ 2 μ) : ⇑(A x) =ᵐ[μ] integralOn δ μ K x (Ioo a b) :=
    (ht x).2.1.coeFn_toLp
  have hrep (x : Lp ℝ 2 μ) {f : Point d → ℝ} (hx : ⇑x =ᵐ[μ] f) :
      ⇑(A x) =ᵐ[μ] integralOn δ μ K f (Ioo a b) := by
    refine (hA x).trans (Eventually.of_forall fun p => ?_)
    unfold integralOn
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hx] with q hq
    rw [hq]
  have hadd (x y : Lp ℝ 2 μ) : A (x+y) = A x + A y := by
    apply Lp.ext
    filter_upwards [hrep _ (Lp.coeFn_add x y), Lp.coeFn_add (A x) (A y),
      hA x, hA y, (ht x).1, (ht y).1] with p hxy hp hx hy ix iy
    rw [hxy, hp, Pi.add_apply, hx, hy]
    simp only [integralOn, Pi.add_apply, add_smul]
    rw [integral_add ix iy]
  have hsmul (c : ℝ) (x : Lp ℝ 2 μ) : A (c • x) = c • A x := by
    apply Lp.ext
    filter_upwards [hrep _ (Lp.coeFn_smul c x), Lp.coeFn_smul c (A x), hA x]
      with p hcx hp hx
    rw [hcx, hp, Pi.smul_apply, hx]
    simp only [integralOn, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
  let L : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ := ⟨⟨A,hadd⟩,hsmul⟩
  have hb (x : Lp ℝ 2 μ) : ‖L x‖ ≤ M * ‖x‖ := by
    have hn := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.memLp x).eLpNorm_lt_top.ne) (ht x).2.2
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM] at hn
    change ‖A x‖ ≤ M * ‖x‖
    unfold A
    rw [Lp.norm_toLp, Lp.norm_def x]
    exact hn
  exact ⟨L.mkContinuous M hb, L.mkContinuous_norm_le hM hb, fun f hf => hrep _ hf.coeFn_toLp⟩

/-- Weak limit along a fixed ultrafilter extending `atTop`, with the two
cutoffs tending to zero and infinity. The operator works for all pairs. -/
theorem Annular.weak_operator_limit (h : Annular δ μ K M) (hM : 0 < M) :
    ∃ T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, ‖T‖ ≤ M ∧
      ∀ (f g : Point d → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ),
        Tendsto (fun n : ℕ => ∫ p, g p *
            integralOn δ μ K f (Ioo (1 / ((n:ℝ)+1)) ((n:ℝ)+2)) p ∂μ)
          (Ultrafilter.of (atTop : Filter ℕ) : Filter ℕ)
          (𝓝 ⟪T (hf.toLp f), hg.toLp g⟫) := by
  have hab (n : ℕ) : 1 / ((n:ℝ)+1) < (n:ℝ)+2 := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  choose A hA hrep using fun n => h.truncation_operator hM.le (by positivity) (hab n)
  obtain ⟨T,hT,ht⟩ := exists_weak_operator_limit A hM.le hA (Ultrafilter.of atTop)
  refine ⟨T,hT,?_⟩
  intro f g hf hg
  refine (ht (hf.toLp f) (hg.toLp g)).congr' (Eventually.of_forall fun n => ?_)
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hrep n f hf, hg.coeFn_toLp] with p hp hgp
  rw [hp, hgp, Real.inner_apply, mul_comm]

private theorem annular_integrand_zero {f g : Point d → ℝ} {a b : ℝ}
    (hsep : ∀ p q, g p ≠ 0 → f q ≠ 0 → gauge (δ p q) ∈ Ioo a b)
    {p : Point d} (hp : g p ≠ 0) :
    ∀ q ∉ {q | gauge (δ p q) ∈ Ioo a b}, f q * K (δ p q) = 0 := by
  intro q hq
  have hz : f q = 0 := by_contra fun hn => hq (hsep p q hp hn)
  rw [hz, zero_mul]

private theorem annular_pairing_integrand_eq {f g : Point d → ℝ} {a b : ℝ}
    (hsep : ∀ p q, g p ≠ 0 → f q ≠ 0 → gauge (δ p q) ∈ Ioo a b) :
    (fun p => g p * integralOn δ μ K f (Ioo a b) p) =
      fun p => g p * (∫ q, f q * K (δ p q) ∂μ) := by
  funext p
  by_cases hp : g p = 0
  · simp [hp]
  unfold integralOn
  simp only [smul_eq_mul]
  congr 1
  exact setIntegral_eq_integral_of_forall_compl_eq_zero (annular_integrand_zero hsep hp)

/-- A truncation containing every contributing pair has exactly the same
pairing as the full kernel. No measurability of the distance is needed. -/
theorem annular_pairing_eq_full {f g : Point d → ℝ} {a b : ℝ}
    (hsep : ∀ p q, g p ≠ 0 → f q ≠ 0 → gauge (δ p q) ∈ Ioo a b) :
    (∫ p, g p * integralOn δ μ K f (Ioo a b) p ∂μ) =
      ∫ p, g p * (∫ q, f q * K (δ p q) ∂μ) ∂μ := by
  rw [annular_pairing_integrand_eq hsep]

/-- Both integrals in the off-diagonal pairing converge, with inner
integrability required only where the outer test is nonzero. -/
theorem Annular.associated_pairing_integrable (h : Annular δ μ K M)
    {f g : Point d → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ)
    {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hsep : ∀ p q, g p ≠ 0 → f q ≠ 0 → gauge (δ p q) ∈ Ioo a b) :
    (∀ᵐ p ∂μ, g p ≠ 0 → Integrable (fun q => f q * K (δ p q)) μ) ∧
      Integrable (fun p => g p * (∫ q, f q * K (δ p q) ∂μ)) μ := by
  obtain ⟨hc,hm,_⟩ := h a b ha hab f hf
  constructor
  · filter_upwards [hc] with p hp
    intro hgp
    exact hp.integrable_of_forall_notMem_eq_zero (annular_integrand_zero hsep hgp)
  · rw [← annular_pairing_integrand_eq hsep]
    exact hg.integrable_mul hm

/-- Off the diagonal the limit is associated with the untruncated kernel.
Whenever the contributing distances lie in one bounded positive annulus,
the scalar pairings are eventually exactly the full integral. -/
theorem Annular.associated_operator_full (h : Annular δ μ K M) (hM : 0 < M) :
    ∃ T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, ‖T‖ ≤ M ∧
      ∀ (f g : Point d → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ),
      ∀ a b : ℝ, 0 < a → a < b →
        (∀ p q, g p ≠ 0 → f q ≠ 0 → gauge (δ p q) ∈ Ioo a b) →
        ⟪T (hf.toLp f), hg.toLp g⟫ = ∫ p, g p * (∫ q, f q * K (δ p q) ∂μ) ∂μ := by
  obtain ⟨T,hT,ht⟩ := h.weak_operator_limit hM
  refine ⟨T,hT,?_⟩
  intro f g hf hg a b ha _ hsep
  refine tendsto_nhds_unique (ht f g hf hg) (tendsto_nhds_of_eventually_eq ?_)
  refine Eventually.filter_mono (Ultrafilter.of_le (atTop : Filter ℕ)) ?_
  have hlo := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const ha
  have hhi : ∀ᶠ n : ℕ in atTop, b < (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop b)
  filter_upwards [hlo,hhi] with n hn hn'
  apply annular_pairing_eq_full
  intro p q hp hq
  obtain ⟨h₁,h₂⟩ := hsep p q hp hq
  exact ⟨hn.trans h₁, h₂.trans (by linarith)⟩

/-- One bounded operator realizes the pairing with every sharp truncation
that contains all distances between the nonzero sets of the two tests. -/
theorem Annular.associated_operator (h : Annular δ μ K M) (hM : 0 < M) :
    ∃ T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, ‖T‖ ≤ M ∧
      ∀ (f g : Point d → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ),
      ∀ a b : ℝ, 0 < a → a < b →
        (∀ p q, g p ≠ 0 → f q ≠ 0 → gauge (δ p q) ∈ Ioo a b) →
        ⟪T (hf.toLp f), hg.toLp g⟫ = ∫ p, g p * integralOn δ μ K f (Ioo a b) p ∂μ := by
  obtain ⟨T,hT,ht⟩ := h.associated_operator_full hM
  refine ⟨T,hT,?_⟩
  intro f g hf hg a b ha hab hsep
  rw [annular_pairing_eq_full hsep]
  exact ht f g hf hg a b ha hab hsep

end Parabolic
