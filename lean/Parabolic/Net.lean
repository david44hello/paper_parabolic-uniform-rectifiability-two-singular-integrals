-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.Growth

@[expose] public section
open Set
open scoped Topology
noncomputable section
namespace Parabolic

variable {d : ℕ} {δ : Diff d}

private theorem diagonal_cover {X : Type} [TopologicalSpace X] {K : Set X} (hc : IsCompact K)
    {V : Set (X × X)} (ho : IsOpen V) (hdiag : ∀ p, (p,p) ∈ V) :
    ∃ (I : Finset X) (U : X → Set X),
      (∀ p ∈ K, ∃ i ∈ I, p ∈ U i) ∧ (∀ i, U i ×ˢ U i ⊆ V) := by
  have hex (p : X) : ∃ U : Set X, IsOpen U ∧ p ∈ U ∧ U ×ˢ U ⊆ V := by
    obtain ⟨A,B,hA,hpa,hB,hpb,h⟩ := mem_nhds_prod_iff'.mp (ho.mem_nhds (hdiag p))
    exact ⟨A ∩ B,hA.inter hB,⟨hpa,hpb⟩,fun _ hz => h ⟨hz.1.1,hz.2.2⟩⟩
  choose U hU hu hpair using hex
  obtain ⟨I,hI⟩ := hc.elim_finite_subcover U hU (fun p _ => mem_iUnion.mpr ⟨p,hu p⟩)
  refine ⟨I,U,?_,hpair⟩
  intro p hp
  obtain ⟨i,hi,hpi⟩ := mem_iUnion₂.mp (hI hp)
  exact ⟨i,hi,hpi⟩

/-- A finite cover of the gauge unit ball by sets of arbitrarily small
gauge diameter. Joint continuity at the diagonal suffices. -/
theorem Homogeneous.small_cover (hδ : Homogeneous δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (I : Finset (Point d)) (U : Point d → Set (Point d)),
      (∀ p, gauge p ≤ 1 → ∃ i ∈ I, p ∈ U i) ∧
      ∀ i, ∀ p ∈ U i, ∀ q ∈ U i, gauge (δ p q) < ε := by
  let V := (gauge ∘ Function.uncurry δ) ⁻¹' Iio ε
  have ho : IsOpen V := isOpen_Iio.preimage (continuous_gauge.comp hδ.continuous)
  have hdiag (p : Point d) : (p,p) ∈ V := by
    change gauge (δ p p) < ε
    rw [hδ.diag]
    simpa [gauge] using hε
  have hc : IsCompact (Metric.closedBall (0 : Point d) 1) := isCompact_closedBall _ _
  obtain ⟨I,U,hI,hpair⟩ := diagonal_cover hc ho hdiag
  refine ⟨I,U,fun p hp => hI p (unit_box hp),?_⟩
  intro i p hp q hq
  change (p,q) ∈ V
  exact hpair i ⟨hp,hq⟩

/-- Uniform packing for any fixed ratio of enclosing radius to separation.
Each center is assigned a distinct member of a single normalized cover. -/
theorem Homogeneous.packing_bound (hδ : Homogeneous δ)
    (hsym : ∀ x y, gauge (δ x y) = gauge (δ y x)) {L : ℝ} (hL : 0 < L) :
    ∃ N : ℕ, ∀ (x : Point d) (r : ℝ), 0 < r → ∀ J : Finset (Point d),
      (↑J : Set (Point d)) ⊆ closedBall δ x (L*r) →
      (↑J : Set (Point d)).Pairwise (fun y z => r ≤ gauge (δ y z)) → J.card ≤ N := by
  obtain ⟨I,U,hcover,hdiam⟩ := hδ.small_cover (inv_pos.mpr hL)
  refine ⟨I.card,?_⟩
  intro x r hr J hJ hsep
  have hR := mul_pos hL hr
  let T := fun y => scale (L*r)⁻¹ (δ y x)
  have hex (y : J) : ∃ i : I, T y ∈ U i := by
    have hy : gauge (δ x y) ≤ L*r := hJ y.property
    have hu : gauge (T y) ≤ 1 := by
      rw [show T y = scale (L*r)⁻¹ (δ y x) from rfl, gauge_scale (inv_pos.mpr hR),
        hsym y x, inv_mul_le_iff₀ hR, mul_one]
      exact hy
    obtain ⟨i,hi,hyi⟩ := hcover _ hu
    exact ⟨⟨i,hi⟩,hyi⟩
  choose i hi using hex
  refine Finset.card_le_card_of_injective (f := i) ?_
  intro y z he
  by_contra hne
  have hdist := hsep y.property z.property (fun h => hne (Subtype.ext h))
  have hz := hi z
  rw [← he] at hz
  have hlt := hdiam (i y) _ (hi y) _ hz
  unfold T at hlt
  rw [hδ.dilate, hδ.translate, gauge_scale (inv_pos.mpr hR), inv_mul_lt_iff₀ hR,
    mul_right_comm L r, mul_inv_cancel₀ hL.ne', one_mul] at hlt
  exact hlt.not_ge hdist

/-- Bounded overlap of closed dilates for every finite separated family. -/
theorem Homogeneous.separated_overlap (hδ : Homogeneous δ)
    (hsym : ∀ x y, gauge (δ x y) = gauge (δ y x)) {L : ℝ} (hL : 0 < L) :
    ∃ N : ℕ, ∀ (r : ℝ), 0 < r → ∀ J : Finset (Point d),
      (↑J : Set (Point d)).Pairwise (fun y z => r ≤ gauge (δ y z)) →
      ∀ x : Point d, (J.filter fun y => gauge (δ x y) ≤ L*r).card ≤ N := by
  obtain ⟨N,hN⟩ := hδ.packing_bound hsym hL
  refine ⟨N,?_⟩
  intro r hr J hsep x
  apply hN x r hr
  · exact fun _ hy => (Finset.mem_filter.mp hy).2
  · exact hsep.mono (fun _ hy => (Finset.mem_filter.mp hy).1)

/-- A largest separated family containing the prescribed center covers the
whole patch by open balls. The patch need not be closed. -/
theorem Homogeneous.exists_separated_net (hδ : Homogeneous δ)
    (hsym : ∀ x y, gauge (δ x y) = gauge (δ y x))
    {E : Set (Point d)} {p : Point d} (hp : p ∈ E)
    {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    ∃ J : Finset (Point d), p ∈ J ∧ (↑J : Set (Point d)) ⊆ E ∩ closedBall δ p R ∧
      (↑J : Set (Point d)).Pairwise (fun y z => r ≤ gauge (δ y z)) ∧
      ∀ x ∈ E ∩ closedBall δ p R, ∃ y ∈ J, x ∈ ball δ y r := by
  classical
  let S := E ∩ closedBall δ p R
  let sep := fun y z => r ≤ gauge (δ y z)
  let A : Set ℕ := {n | ∃ J : Finset (Point d), p ∈ J ∧ (↑J : Set (Point d)) ⊆ S ∧
    (↑J : Set (Point d)).Pairwise sep ∧ J.card = n}
  have hdiag (x : Point d) : gauge (δ x x) = 0 := by rw [hδ.diag]; simp [gauge]
  have hpS : p ∈ S := ⟨hp, show gauge (δ p p) ≤ R by rw [hdiag]; exact hR.le⟩
  have hn : A.Nonempty := by
    refine ⟨_,{p},Finset.mem_singleton_self _,?_,?_,rfl⟩
    · simpa using hpS
    · simp
  obtain ⟨B,hB⟩ := hδ.packing_bound hsym (div_pos hR hr)
  have hb : BddAbove A := by
    refine ⟨B,?_⟩
    rintro _ ⟨J,_,hsub,hsep,rfl⟩
    refine hB p r hr J ?_ hsep
    rw [div_mul_cancel₀ _ hr.ne']
    exact fun _ hy => (hsub hy).2
  obtain ⟨J,hpJ,hsub,hsep,hcard⟩ := Nat.sSup_mem hn hb
  refine ⟨J,hpJ,hsub,hsep,?_⟩
  intro x hx
  by_contra hmiss
  have hfar (y) (hy : y ∈ J) : r ≤ gauge (δ y x) :=
    le_of_not_gt fun h => hmiss ⟨y,hy,h⟩
  have hxJ : x ∉ J := by
    intro hx'
    have h := hfar x hx'
    rw [hdiag] at h
    exact hr.not_ge h
  have hnew : (insert x J).card ∈ A := by
    refine ⟨insert x J, Finset.mem_insert_of_mem hpJ, ?_, ?_, rfl⟩
    · rw [Finset.coe_insert]
      exact insert_subset hx hsub
    · rw [Finset.coe_insert]
      refine hsep.insert fun y hy _ => ⟨?_,hfar y hy⟩
      change r ≤ gauge (δ x y)
      rw [hsym x y]
      exact hfar y hy
  have hle := le_csSup hb hnew
  rw [Finset.card_insert_of_notMem hxJ, hcard] at hle
  exact (Nat.lt_succ_self _).not_ge hle

/-- One overlap constant works for all centers, scales and patches in the
fixed geometry. The covering balls are open, and overlap is counted even
on the boundaries of the tenfold dilates. -/
theorem Homogeneous.finite_net (hδ : Homogeneous δ)
    (hsym : ∀ x y, gauge (δ x y) = gauge (δ y x)) :
    ∃ N : ℕ, ∀ (E : Set (Point d)) (p : Point d), p ∈ E →
      ∀ R r : ℝ, 0 < R → 0 < r →
      ∃ J : Finset (Point d), p ∈ J ∧ (↑J : Set (Point d)) ⊆ E ∩ closedBall δ p R ∧
        (↑J : Set (Point d)).Pairwise (fun y z => r ≤ gauge (δ y z)) ∧
        E ∩ closedBall δ p R ⊆ ⋃ y ∈ J, ball δ y r ∧
        ∀ x : Point d, (J.filter fun y => gauge (δ x y) ≤ 10*r).card ≤ N := by
  obtain ⟨N,hN⟩ := hδ.separated_overlap hsym (by norm_num : (0:ℝ) < 10)
  refine ⟨N,?_⟩
  intro E p hp R r hR hr
  obtain ⟨J,hpJ,hsub,hsep,hcover⟩ := hδ.exists_separated_net hsym hp hR hr
  refine ⟨J,hpJ,hsub,hsep,?_,hN r hr J hsep⟩
  intro x hx
  obtain ⟨y,hy,hxy⟩ := hcover x hx
  exact mem_iUnion₂.mpr ⟨y,hy,hxy⟩

end Parabolic
