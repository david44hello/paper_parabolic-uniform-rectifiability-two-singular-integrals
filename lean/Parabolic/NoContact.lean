-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Definitions

@[expose] public section
open Set
noncomputable section
namespace Parabolic

variable {d : ℕ} {F : Set (Point d)} {V : Submodule ℝ (Space d)}

/-- Squared Euclidean distance in space-time, with both coordinates weighted equally. -/
def euclideanSq (z y : Point d) : ℝ :=
  ‖z.1 - y.1‖ ^ 2 + (z.2 - y.2) ^ 2

theorem euclideanSq_nonneg (z y : Point d) : 0 ≤ euclideanSq z y :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

@[simp] theorem euclideanSq_self (z : Point d) : euclideanSq z z = 0 := by
  simp [euclideanSq]

@[simp] theorem euclideanSq_eq_zero_iff {z y : Point d} :
    euclideanSq z y = 0 ↔ z = y := by
  constructor
  · intro h
    unfold euclideanSq at h
    have hx : ‖z.1 - y.1‖ ^ 2 = 0 := by linarith [sq_nonneg (z.2 - y.2), sq_nonneg ‖z.1 - y.1‖]
    have ht : (z.2 - y.2) ^ 2 = 0 := by linarith
    exact Prod.ext (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hx)))
      (sub_eq_zero.mp (sq_eq_zero_iff.mp ht))
  · rintro rfl
    exact euclideanSq_self _

theorem continuous_euclideanSq (z : Point d) : Continuous (euclideanSq z) := by
  unfold euclideanSq
  fun_prop

/-- Use the product metric only to enclose a Euclidean sublevel set in
a compact set. The minimized function is the Euclidean quadratic. -/
theorem isCompact_euclideanSq_sublevel (z : Point d) (R : ℝ) :
    IsCompact {y | euclideanSq z y ≤ R} := by
  refine (isCompact_closedBall z (Real.sqrt R)).of_isClosed_subset
    (isClosed_le (continuous_euclideanSq z) continuous_const) ?_
  intro y hy
  change ‖z.1 - y.1‖ ^ 2 + (z.2 - y.2) ^ 2 ≤ R at hy
  rw [Metric.mem_closedBall, dist_comm, Prod.dist_eq, dist_eq_norm, Real.dist_eq, max_le_iff]
  constructor
  · exact Real.le_sqrt_of_sq_le ((le_add_of_nonneg_right (sq_nonneg _)).trans hy)
  · apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans hy

theorem exists_euclidean_nearest (hF : IsClosed F) (hne : F.Nonempty) (z : Point d) :
    ∃ y ∈ F, ∀ q ∈ F, euclideanSq z y ≤ euclideanSq z q := by
  obtain ⟨w, hw⟩ := hne
  have hc := (isCompact_euclideanSq_sublevel z (euclideanSq z w)).inter_left hF
  obtain ⟨y, ⟨hy, hyw⟩, hmin⟩ := hc.exists_isMinOn
    ⟨w, hw, show euclideanSq z w ≤ euclideanSq z w from le_rfl⟩
    (continuous_euclideanSq z).continuousOn
  refine ⟨y, hy, ?_⟩
  intro q hq
  rcases le_total (euclideanSq z q) (euclideanSq z w) with h | h
  · exact hmin ⟨hq, h⟩
  · exact le_trans (show euclideanSq z y ≤ euclideanSq z w from hyw) h

/-- Each point of the spatial cylinder has a nearest point vertically
above or below it, possibly the point itself. -/
def HasVerticalNearest (V : Submodule ℝ (Space d)) (F : Set (Point d)) : Prop :=
  ∀ z : Point d, z.1 ∈ V → ∃ y ∈ F, y.1 = z.1 ∧
    ∀ q ∈ F, euclideanSq z y ≤ euclideanSq z q

/-- At each step the preceding vertical nearest point is a competitor.
The resulting squared error grows by at most the squared step length. -/
theorem HasVerticalNearest.chain (h : HasVerticalNearest V F)
    {u v : Space d} {t : ℝ} (hu : u ∈ V) (hv : v ∈ V) (hstart : (u, t) ∈ F)
    (n : ℕ) :
    ∃ y ∈ F, y.1 = u + (n : ℝ) • v ∧ (t - y.2) ^ 2 ≤ (n : ℝ) * ‖v‖ ^ 2 := by
  induction n with
  | zero =>
    exact ⟨(u, t), hstart, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨q, hq, hq₁, hq₂⟩ := ih
    let w := u + ((n + 1 : ℕ) : ℝ) • v
    have hw : w ∈ V := V.add_mem hu (V.smul_mem _ hv)
    obtain ⟨y, hy, hy₁, hmin⟩ := h (w, t) hw
    refine ⟨y, hy, hy₁, ?_⟩
    have hstep : w - q.1 = v := by
      unfold w
      rw [hq₁, Nat.cast_succ, add_smul, one_smul]
      abel
    have hcomp := hmin q hq
    change y.1 = w at hy₁
    simp only [euclideanSq, hy₁, sub_self, norm_zero, hstep] at hcomp
    rw [Nat.cast_succ]
    linarith

/-- Split the segment into n equal steps. The endpoint competitor has
squared Euclidean distance at most the squared segment length divided by n. -/
theorem HasVerticalNearest.segment (h : HasVerticalNearest V F)
    {u v : Space d} {t : ℝ} (hu : u ∈ V) (hv : v ∈ V) (hstart : (u, t) ∈ F)
    {n : ℕ} (hn : 0 < n) :
    ∃ y ∈ F, y.1 = v ∧ euclideanSq (v, t) y ≤ ‖v - u‖ ^ 2 / (n : ℝ) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let step := (n : ℝ)⁻¹ • (v - u)
  have hs : step ∈ V := V.smul_mem _ (V.sub_mem hv hu)
  obtain ⟨y, hy, hy₁, hy₂⟩ := h.chain hu hs hstart n
  have he : y.1 = v := by
    rw [hy₁, show step = (n : ℝ)⁻¹ • (v - u) from rfl,
      smul_inv_smul₀ hn'.ne', add_sub_cancel]
  refine ⟨y, hy, he, ?_⟩
  simp only [euclideanSq, he, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0), zero_add]
  refine hy₂.trans_eq ?_
  unfold step
  rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ)⁻¹)]
  field_simp

/-- One point of a horizontal slice forces the whole slice over V.
A fixed nearest point at the endpoint avoids taking any limits of witnesses. -/
theorem HasVerticalNearest.slice (h : HasVerticalNearest V F)
    {u v : Space d} {t : ℝ} (hu : u ∈ V) (hv : v ∈ V) (hstart : (u, t) ∈ F) :
    (v, t) ∈ F := by
  obtain ⟨y, hy, _, hmin⟩ := h (v, t) hv
  by_contra hmiss
  have hpos : 0 < euclideanSq (v, t) y :=
    lt_of_le_of_ne (euclideanSq_nonneg _ _) fun he =>
      hmiss ((euclideanSq_eq_zero_iff.mp he.symm).symm ▸ hy)
  obtain ⟨n, hn⟩ := exists_nat_gt (‖v - u‖ ^ 2 / euclideanSq (v, t) y)
  have hn' : 0 < (n : ℝ) := lt_of_le_of_lt (by positivity) hn
  obtain ⟨q, hq, _, hclose⟩ := h.segment hu hv hstart (n := n) (by exact_mod_cast hn')
  have hlt : ‖v - u‖ ^ 2 / (n : ℝ) < euclideanSq (v, t) y := by
    rw [div_lt_iff₀ hn', mul_comm]
    exact (div_lt_iff₀ hpos).mp hn
  exact hlt.not_ge ((hmin q hq).trans hclose)

/-- The time factor can be taken to be the fiber at the spatial origin. -/
theorem HasVerticalNearest.product (h : HasVerticalNearest V F) (hF : IsClosed F)
    (hV : ∀ p ∈ F, p.1 ∈ V) :
    ∃ T : Set ℝ, IsClosed T ∧ F = {p : Point d | p.1 ∈ V ∧ p.2 ∈ T} := by
  let T := {t : ℝ | ((0 : Space d), t) ∈ F}
  refine ⟨T, hF.preimage (continuous_const.prodMk continuous_id), ?_⟩
  ext p
  constructor
  · intro hp
    exact ⟨hV p hp, h.slice (hV p hp) V.zero_mem hp⟩
  · rintro ⟨hp, ht⟩
    exact h.slice V.zero_mem hp ht

/-- Failure of vertical nearest points supplies an exterior center. At
such a center every nearest point has nonzero spatial displacement. -/
theorem exists_spatial_contact_of_not_vertical (hF : IsClosed F) (hne : F.Nonempty)
    (h : ¬ HasVerticalNearest V F) :
    ∃ z : Point d, z.1 ∈ V ∧ z ∉ F ∧ ∃ y ∈ F, y.1 ≠ z.1 ∧
      ∀ q ∈ F, euclideanSq z y ≤ euclideanSq z q := by
  unfold HasVerticalNearest at h
  obtain ⟨z, hz⟩ := not_forall.mp h
  obtain ⟨hzV, hbad⟩ := not_imp.mp hz
  have hout : z ∉ F := by
    intro hzF
    apply hbad
    refine ⟨z, hzF, rfl, ?_⟩
    intro q _
    rw [euclideanSq_self]
    exact euclideanSq_nonneg _ _
  obtain ⟨y, hy, hmin⟩ := exists_euclidean_nearest hF hne z
  exact ⟨z, hzV, hout, y, hy, fun he => hbad ⟨y, hy, he, hmin⟩, hmin⟩

/-- Descent dichotomy. The second case is an exterior Euclidean ball
centered in the spatial cylinder, touching F at y. Its squared radius
is positive and its spatial normal belongs to V and is nonzero. -/
theorem product_or_spatial_contact (hF : IsClosed F) (hne : F.Nonempty)
    (hV : ∀ p ∈ F, p.1 ∈ V) :
    (∃ T : Set ℝ, IsClosed T ∧ F = {p : Point d | p.1 ∈ V ∧ p.2 ∈ T}) ∨
    ∃ z : Point d, z.1 ∈ V ∧ z ∉ F ∧ ∃ y ∈ F,
      y.1 - z.1 ∈ V ∧ y.1 - z.1 ≠ 0 ∧ 0 < euclideanSq z y ∧
      ∀ q ∈ F, euclideanSq z y ≤ euclideanSq z q := by
  by_cases h : HasVerticalNearest V F
  · exact Or.inl (h.product hF hV)
  obtain ⟨z, hzV, hout, y, hy, hne', hmin⟩ :=
    exists_spatial_contact_of_not_vertical hF hne h
  refine Or.inr ⟨z, hzV, hout, y, hy, V.sub_mem (hV y hy) hzV, sub_ne_zero.mpr hne', ?_, hmin⟩
  exact lt_of_le_of_ne (euclideanSq_nonneg _ _) fun he =>
    hne' (congrArg Prod.fst (euclideanSq_eq_zero_iff.mp he.symm).symm)

/-- In the absence of exterior contacts with a nonzero spatial normal,
the support is a spatial product. The no-contact condition is needed only
at centers outside F. -/
theorem no_contact_product (hF : IsClosed F) (hne : F.Nonempty)
    (hV : ∀ p ∈ F, p.1 ∈ V)
    (h : ∀ z : Point d, z.1 ∈ V → z ∉ F → ∀ y ∈ F,
      (∀ q ∈ F, euclideanSq z y ≤ euclideanSq z q) → y.1 = z.1) :
    ∃ T : Set ℝ, IsClosed T ∧ F = {p : Point d | p.1 ∈ V ∧ p.2 ∈ T} := by
  rcases product_or_spatial_contact hF hne hV with hp | ⟨z, hz, ho, y, hy, _, hn, _, hm⟩
  · exact hp
  · exact (hn (sub_eq_zero.mpr (h z hz ho y hy hm))).elim

end Parabolic
