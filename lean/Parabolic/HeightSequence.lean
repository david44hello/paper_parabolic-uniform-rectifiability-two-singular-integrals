-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.UniformEnergy
public import Parabolic.HeightWeak
public import Parabolic.OuterWindow
public import Parabolic.WindowDetection

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d : ℕ} {s C A B h : ℝ}
  {μ : ℕ → Measure (Point d)} {v : ℕ → Point d → ℝ} {δ H η : ℕ → ℝ}

/-- The data needed for local estimates along a sequence of failed tests.
The geometric plane approximation is separate. -/
structure HeightSequence (μ : ℕ → Measure (Point d)) (s C A B : ℝ)
    (v : ℕ → Point d → ℝ) (δ H η : ℕ → ℝ) : Prop where
  s_pos : 0 < s
  C_pos : 0 < C
  A_pos : 0 < A
  B_pos : 0 < B
  adr : ∀ j, ADR par s C (μ j)
  center : ∀ j, 0 ∈ (μ j).support
  below : ∀ h : ℝ, 1 ≤ h → ∀ᶠ j in atTop, Below par (μ j) h
  bounds : ∀ j, HeightBounds (μ j) s (δ j) A B (v j)
  positive : ∀ j, 0 < δ j
  small : ∀ j, δ j ≤ 1
  limit : Tendsto δ atTop (𝓝 0)
  radii : Tendsto H atTop atTop
  cost : Tendsto η atTop (𝓝 0)
  testing : ∀ j, PairControl (μ j) s (v j) (H j) (η j)

theorem HeightSequence.local_energy (u : HeightSequence μ s C A B v δ H η) (hh : 1 ≤ h) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ j in atTop,
      heatEnergy (μ j) s (ball par 0 h) (v j) ≤ ENNReal.ofReal E := by
  obtain ⟨E,hE,he⟩ := uniform_local_energy d u.s_pos u.C_pos u.A_pos u.B_pos hh
  refine ⟨E,hE,?_⟩
  filter_upwards [u.below h hh,eventually_height_radius u.positive u.limit (32*h),
    u.radii.eventually (eventually_ge_atTop (2*h)),u.cost.eventually_lt_const one_pos]
    with j hj hr hH hη
  exact he _ (u.adr j) (u.center j) hj _ (u.positive j) (u.small j) hr _ (u.bounds j)
    _ _ hH hη.le (u.testing j)


/-- The outer and inner truncation errors tend to zero in this order.
The energy in the inner error is local at h+1, independent of the outer
cutoff, even as that cutoff tends to infinity. -/
theorem HeightSequence.windows_small (u : HeightSequence μ s C A B v δ H η)
    {D ε : ℝ} (hh : 1 ≤ h) (hD : 0 < D) (he : 0 < ε)
    {f : ℕ → Point d → ℝ} (hf : ∀ᶠ j in atTop, LocalHeatTest (μ j) s h D (f j)) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ j in atTop,
      |windowPair (μ j) s (f j) (v j) (1/((n:ℝ)+1)) ((n:ℝ)+1)| < ε := by
  obtain ⟨K,hK,hout⟩ := outer_estimate d u.s_pos u.C_pos u.A_pos u.B_pos hh
  obtain ⟨E,hE,henergy⟩ := u.local_energy (by linarith : 1 ≤ h+1)
  obtain ⟨G,hG,hu⟩ := par_upper_growth_all_centers d u.s_pos u.C_pos
  obtain ⟨Y,hY,hwin⟩ := outer_window d u.s_pos hG
  let b := fun n : ℕ => (n:ℝ)+1
  let a := fun n => 1 / b n
  have ha : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hb : Tendsto b atTop atTop := tendsto_atTop_mono (f := fun n : ℕ => (n:ℝ))
    (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have htail : Tendsto (fun n => (b n/4)^(-(3:ℝ)/4)) atTop (𝓝 0) := by
    simp_rw [neg_div]
    exact (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/4)).comp
      (hb.atTop_div_const (by norm_num : (0:ℝ)<4))
  let inner := fun n => Real.sqrt (Y * D^2 * a n * (h+1)^s * E)
  let far := fun n => K * (D / b n + h * (B * ((b n/4)^(-(3:ℝ)/4) + 0)) * D)
  have hlim : Tendsto (fun n => far n + inner n) atTop (𝓝 0) := by
    have hi := ((((ha.const_mul (Y*D^2)).mul_const ((h+1)^s)).mul_const E).sqrt)
    have hfar := (((tendsto_const_nhds (x := D)).div_atTop hb).add
      ((((htail.add_const 0).const_mul B).const_mul h).mul_const D)).const_mul K
    simpa only [far,inner,add_zero,mul_zero,zero_mul,Real.sqrt_zero] using hfar.add hi
  let Q := D+1
  have hQ : D ≤ Q := le_add_of_nonneg_right zero_le_one
  have hQ2 : D ≤ Q^2 := by unfold Q; nlinarith
  filter_upwards [hlim.eventually_lt_const he,hb.eventually (eventually_ge_atTop (8*h)),
    ha.eventually_lt_const (by norm_num : (0:ℝ)<1/2)] with n hn hbn han
  have hj := ((u.cost.mul_const Q).add
    (((((u.limit.const_add ((b n/4)^(-(3:ℝ)/4))).const_mul B).const_mul h).mul_const D
        |>.const_add (D / b n)).const_mul K)).add_const (inner n)
  have hj' := hj.eventually_lt_const (by rw [zero_mul,zero_add]; exact hn)
  filter_upwards [hf,henergy,hj',u.radii.eventually (eventually_ge_atTop h),
    eventually_height_radius u.positive u.limit h] with j hjf hje hjb hjh hjr
  have h₁ := hout _ (u.adr j) _ (u.positive j) hjr _ (u.bounds j)
    _ _ hjh (u.testing j) _ hjf.cont hjf.supp hjf.mean _ hD hjf.lip D Q hD hQ hjf.norm
    (hjf.energy.trans (ENNReal.ofReal_le_ofReal hQ2)) (b n) hbn
  have h₂ := hwin _ (u.adr j).regular (hu _ (u.adr j)) _ _ (u.bounds j).cont hjf.cont
    _ D (inv_pos.mpr (u.positive j)) hD (u.bounds j).lip hjf.lip h hh hjf.supp
    (b n) (by linarith) (a n) (by unfold a b; positivity) han.le E hE hje
  have hle := (add_le_add h₁ h₂).trans_lt hjb
  have htri := abs_sub (outerPair (μ j) s (f j) (v j) (b n))
    (outerPair (μ j) s (f j) (v j) (b n) - windowPair (μ j) s (f j) (v j) (a n) (b n))
  rw [sub_sub_cancel] at htri
  exact htri.trans_lt hle


/-- A sequence satisfying the normalized small-testing inequality and
time spread cannot converge to a nonzero multiple of a plane. -/
theorem HeightSequence.no_plane (u : HeightSequence μ s C A B v δ H η)
    (hd : 0 < d) {k : ℕ} (hs : s = (k:ℝ)+2) {b : ℝ} (hb : 0 < b)
    (hsp : ∀ j, Spread (μ j) b) (L : Space k →ₗᵢ[ℝ] Space d) {c : ℝ} (hc : 0 < c) :
    ¬ Inputs.WeakOn μ (ENNReal.ofReal c • (volume : Measure (Point k)).map (linearChart L))
      univ := by
  intro hw
  obtain ⟨E,hE,he⟩ := u.local_energy (show (1:ℝ) ≤ 2 by norm_num)
  obtain ⟨f,r,D,ε,hr,hD,hε,hf,hpos⟩ := window_detection hd hs u.C_pos hb u.A_pos hE
    u.adr hsp u.center (u.below 1 le_rfl) u.bounds u.positive u.small u.limit L hc rfl hw he
  obtain ⟨n,h₁,h₂⟩ := (hpos.and (u.windows_small hr hD hε hf)).exists
  exact h₁ (h₂.mono fun _ hj => hj.not_gt)

theorem HeightSequence.subsequence (u : HeightSequence μ s C A B v δ H η)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    HeightSequence (μ ∘ φ) s C A B (v ∘ φ) (δ ∘ φ) (H ∘ φ) (η ∘ φ) :=
  ⟨u.s_pos,u.C_pos,u.A_pos,u.B_pos,fun j => u.adr (φ j),fun j => u.center (φ j),
    fun t ht => hφ.tendsto_atTop.eventually (u.below t ht),fun j => u.bounds (φ j),
    fun j => u.positive (φ j),fun j => u.small (φ j),u.limit.comp hφ.tendsto_atTop,
    u.radii.comp hφ.tendsto_atTop,u.cost.comp hφ.tendsto_atTop,fun j => u.testing (φ j)⟩

end Parabolic
