-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.TimeCard
public import Parabolic.DisjointMass
public import Parabolic.FlatProductLower
public import Parabolic.Net
public import Parabolic.PlaneBounds

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d k : ℕ} {μ : Measure (Point d)} {s C α c : ℝ}

/-- A separated net in the spatial unit disk has at least r⁻ʲ points.
Use the horizontal slice of the parabolic net and compare disk volumes. -/
private theorem time_count_disk_net (j : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ J : Finset (Point j), (∀ u ∈ J, ‖u.1‖ ≤ 1) ∧
      (↑J : Set (Point j)).Pairwise (fun u v => r ≤ ‖u.1 - v.1‖) ∧
      1 ≤ (J.card : ℝ) * r ^ j := by
  let E : Set (Point j) := {u | u.2 = 0}
  have h0 : (0 : Point j) ∈ E := rfl
  obtain ⟨J, _, hJ, hsep, hcov⟩ :=
    par_homogeneous.exists_separated_net gauge_par_comm h0 zero_lt_one hr
  have ht (u : Point j) (hu : u ∈ J) : u.2 = 0 := (hJ hu).1
  refine ⟨J, ?_, ?_, ?_⟩
  · intro u hu
    have h : gauge (par 0 u) ≤ 1 := (hJ hu).2
    rw [gauge_par_comm, par, sub_zero] at h
    exact (spatial_le_gauge u).trans h
  · intro u hu v hv huv
    have h := hsep hu hv huv
    change r ≤ gauge (u.1 - v.1, u.2 - v.2) at h
    rwa [ht u hu, ht v hv, sub_self, gauge_time_zero] at h
  let D := Metric.ball (0 : Space j) 1
  let B := fun u : Point j => Metric.ball u.1 r
  have hcover : D ⊆ ⋃ u ∈ J, B u := by
    intro x hx
    have hx' : dist x (0 : Space j) < 1 := hx
    rw [dist_zero_right] at hx'
    have hxE : (x, (0 : ℝ)) ∈ E ∩ closedBall par 0 1 := by
      refine ⟨rfl, ?_⟩
      change gauge (par 0 (x, 0)) ≤ 1
      rw [gauge_par_comm, par, sub_zero, gauge_time_zero]
      exact hx'.le
    obtain ⟨u, hu, hux⟩ := hcov _ hxE
    refine mem_iUnion₂.mpr ⟨u, hu, ?_⟩
    change x ∈ Metric.ball u.1 r
    rw [Metric.mem_ball', dist_eq_norm]
    exact (spatial_le_gauge (par u (x, 0))).trans_lt hux
  have hvol : ENNReal.ofReal 1 * volume D ≤
      ENNReal.ofReal ((J.card : ℝ) * r ^ j) * volume D := by
    rw [ENNReal.ofReal_one, one_mul]
    calc
      _ ≤ ∑ u ∈ J, volume (B u) :=
        (measure_mono hcover).trans (measure_biUnion_finset_le J B)
      _ = ∑ _u ∈ J, ENNReal.ofReal (r ^ j) * volume D := by
        refine Finset.sum_congr rfl fun u _ => ?_
        unfold B D
        rw [(volume : Measure (Space j)).addHaar_ball_of_pos u.1 hr,
          finrank_euclideanSpace_fin]
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg J.card),
          ENNReal.ofReal_natCast, mul_assoc]
  have hpos : 0 < volume D := Metric.measure_ball_pos volume (0 : Space j) zero_lt_one
  have hfin : volume D ≠ ∞ := measure_ball_ne_top
  have h := (ENNReal.mul_le_mul_iff_left hpos.ne' hfin).mp hvol
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h

private theorem time_count_disk_mem {x : Space d} {p : Point d}
    (hx : ‖x‖ ≤ 1) (hp : p ∈ closedBall par 0 1) :
    (x, p.2) ∈ closedBall par 0 3 := by
  have hp' : gauge (par 0 p) ≤ 1 := hp
  have hp1 : ‖p.1‖ ≤ 1 := by
    rw [gauge_par_comm, par, sub_zero] at hp'
    exact (spatial_le_gauge p).trans hp'
  have hdiff : gauge (par p (x, p.2)) ≤ 2 := by
    change gauge (p.1 - x, p.2 - p.2) ≤ 2
    rw [sub_self, gauge_time_zero]
    exact (norm_sub_le _ _).trans (by linarith only [hp1, hx])
  change gauge (par 0 (x, p.2)) ≤ 3
  exact (par_triangle 0 p (x, p.2)).trans (by linarith only [hp', hdiff])

/-- Cross every separated time with the same spatial net in the unit
disk of V. Separation in either coordinate suffices for the product. -/
private theorem time_count_product_packing
    {V : Submodule ℝ (Space d)} {T : Set ℝ}
    (hsupp : μ.support = {p | p.1 ∈ V ∧ p.2 ∈ T})
    {h : ℝ} (hh : 0 < h) {S : Finset (Point d)}
    (hS : (↑S : Set (Point d)) ⊆ μ.support ∩ closedBall par 0 1)
    (ht : (↑S : Set (Point d)).Pairwise (fun x y => h ≤ |x.2 - y.2|)) :
    ∃ P : Finset (Point d),
      (↑P : Set (Point d)) ⊆ μ.support ∩ closedBall par 0 3 ∧
      (↑P : Set (Point d)).Pairwise (fun x y => Real.sqrt h ≤ gauge (par x y)) ∧
      (S.card : ℝ) ≤ (P.card : ℝ) * Real.sqrt h ^ (Module.finrank ℝ V) := by
  classical
  let j := Module.finrank ℝ V
  obtain ⟨L, hL⟩ := FlatProduct.spatial_isometry V
  have hr := Real.sqrt_pos.mpr hh
  obtain ⟨J, hJ, hspace, hcard⟩ := time_count_disk_net j hr
  let I := (S ×ˢ J)
  let F : Point d × Point j → Point d := fun z => (L z.2.1, z.1.2)
  have hsep : (↑I : Set (Point d × Point j)).Pairwise
      (fun a b => Real.sqrt h ≤ gauge (par (F a) (F b))) := by
    rintro ⟨p, u⟩ ha ⟨q, v⟩ hb hab
    obtain ⟨hp, hu⟩ := Finset.mem_product.mp (show (p, u) ∈ (S ×ˢ J) from ha)
    obtain ⟨hq, hv⟩ := Finset.mem_product.mp (show (q, v) ∈ (S ×ˢ J) from hb)
    by_cases he : p = q
    · have huv : u ≠ v := by
        intro huv
        apply hab
        rw [he, huv]
      have hdist : Real.sqrt h ≤ ‖u.1 - v.1‖ := hspace hu hv huv
      rw [← L.norm_map (u.1 - v.1), map_sub] at hdist
      exact hdist.trans (spatial_le_gauge (par (F (p, u)) (F (q, v))))
    · exact (show Real.sqrt h ≤ 2 * Real.sqrt h by linarith only [hr]).trans
        (time_lower_gauge hh (ht hp hq he) (L u.1 - L v.1))
  have hinj : Set.InjOn F (↑I : Set (Point d × Point j)) := by
    intro a ha b hb he
    by_contra hne
    have hdist : Real.sqrt h ≤ gauge (par (F a) (F b)) := hsep ha hb hne
    rw [he, par, sub_self, gauge_zero] at hdist
    exact hr.not_ge hdist
  refine ⟨I.image F, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨⟨p, u⟩, hpu, rfl⟩ := Finset.mem_image.mp (show x ∈ I.image F from hx)
    obtain ⟨hp, hu⟩ := Finset.mem_product.mp (show (p, u) ∈ (S ×ˢ J) from hpu)
    obtain ⟨hps, hpb⟩ := hS hp
    constructor
    · rw [hsupp] at hps ⊢
      exact ⟨hL.le ⟨u.1, rfl⟩, hps.2⟩
    · have hx' : ‖L u.1‖ ≤ 1 := by rw [L.norm_map]; exact hJ u hu
      exact time_count_disk_mem hx' hpb
  · intro x hx y hy hxy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (show x ∈ I.image F from hx)
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp (show y ∈ I.image F from hy)
    exact hsep ha hb (fun he => hxy (congrArg F he))
  · rw [Finset.card_image_iff.mpr hinj]
    unfold I
    rw [Finset.card_product, Nat.cast_mul, mul_assoc]
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) hcard

/-- At integer dimension k+2, a time count exponent strictly above
one half rules out every product support of spatial dimension above k. -/
theorem time_count_product_dimension_le (hμ : ADR par s C μ) (h0 : 0 ∈ μ.support)
    (hD : ∀ R, Below par μ R) {V : Submodule ℝ (Space d)} {T : Set ℝ}
    (hsupp : μ.support = {p | p.1 ∈ V ∧ p.2 ∈ T})
    (hs : s = (k : ℝ) + 2) (hα : 1 / 2 < α) (hc : 0 < c)
    (hcount : TimeCount μ α c) : Module.finrank ℝ V ≤ k := by
  by_contra! hj
  have hs0 : 0 < s := by rw [hs]; positivity
  obtain ⟨A, _, hpack⟩ := disjoint_mass (d := d) hs0 hμ.positive
  have hneg : -α + 1 / 2 < 0 := by linarith only [hα]
  have hlarge := (tendsto_rpow_neg_nhdsGT_zero hneg).eventually
    (eventually_gt_atTop (A * (3 : ℝ) ^ s / c))
  have hsmall : ∀ᶠ h : ℝ in 𝓝[>] 0, h ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨h, hh, hbig⟩ := (hsmall.and hlarge).exists
  have hh0 : 0 < h := hh.1
  have hr := Real.sqrt_pos.mpr hh0
  have hr1 : Real.sqrt h ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rw [Real.sq_sqrt hh0.le, one_pow]
    exact hh.2.le
  obtain ⟨S, hS, hcard, hsep⟩ := hcount 0 h0 1 zero_lt_one (hD 1) h hh0 hh.2
  have ht : (↑S : Set (Point d)).Pairwise (fun x y => h ≤ |x.2 - y.2|) := by
    intro x hx y hy hxy
    simpa only [one_pow, mul_one] using hsep hx hy hxy
  obtain ⟨P, hP, hPsep, hPcard⟩ := time_count_product_packing hsupp hh0 hS ht
  have hpow : Real.sqrt h ^ (Module.finrank ℝ V) * Real.sqrt h ≤ Real.sqrt h ^ s := by
    rw [← pow_succ, hs, show (k : ℝ) + 2 = ((k + 2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    exact pow_le_pow_of_le_one hr.le hr1 (by omega)
  change A * (3 : ℝ) ^ s / c < h ^ (-α + 1 / 2) at hbig
  rw [Real.rpow_add hh0, ← Real.sqrt_eq_rpow, div_lt_iff₀ hc] at hbig
  refine hbig.not_ge ?_
  calc
    h ^ (-α) * Real.sqrt h * c = c * h ^ (-α) * Real.sqrt h := by ring
    _ ≤ (S.card : ℝ) * Real.sqrt h := mul_le_mul_of_nonneg_right hcard hr.le
    _ ≤ (P.card : ℝ) * Real.sqrt h ^ (Module.finrank ℝ V) * Real.sqrt h :=
      mul_le_mul_of_nonneg_right hPcard hr.le
    _ ≤ (P.card : ℝ) * Real.sqrt h ^ s := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
    _ ≤ A * (3 : ℝ) ^ s :=
      hpack μ hμ 0 h0 3 _ hr (by linarith only [hr1]) (hD _) P hP hPsep

end Parabolic
