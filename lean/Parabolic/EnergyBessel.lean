-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.EnergyCover
public import Parabolic.LocalPair
public import Parabolic.ScaleGram
public import Parabolic.Net
public import Parabolic.Retained

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

open scoped RealInnerProductSpace Classical
variable {d : ℕ} {μ : Measure (Point d)} {s C b L D : ℝ} {i j : ℤ}

def EnergyTest (μ : Measure (Point d)) (s L : ℝ) (i : ℤ) (x : Point d)
    (g : Point d → ℝ) (hg : MemLp g 2 μ) : Prop :=
  Function.support g ⊆ ball par x (L * dyadicRadius i) ∧ (∫ y, g y ∂μ) = 0 ∧
  ‖hg.toLp g‖ ≤ 1 ∧ heatEnergy μ s univ g ≤ ENNReal.ofReal (dyadicRadius i)⁻¹

theorem energy_row_bound (hμ : ADR par s C μ) (hL : 0 < L) (hD : 0 < D)
    (hP : ∀ z ∈ μ.support, ∀ r : ℝ, 0 < r → Below par μ r → ∀ f : Point d → ℝ,
        MemLp f 2 (μ.restrict (ball par z r)) →
        (∫⁻ p in ball par z r, ENNReal.ofReal ((f p - (⨍ q in ball par z r, f q ∂μ))^2) ∂μ) ≤
          ENNReal.ofReal (D*r) * heatEnergy μ s (ball par z r) f)
    (hij : i ≤ j) (hd : Below par μ (L * dyadicRadius j))
    (J : Finset (Point d)) (hj : ∀ x ∈ J, x ∈ μ.support)
    {N : ℕ} (hov : ∀ p, (J.filter fun x => p ∈ ball par x (L * dyadicRadius j)).card ≤ N)
    (f : Point d → ℝ) (hf : MemLp f 2 μ)
    (he : heatEnergy μ s univ f ≤ ENNReal.ofReal (dyadicRadius i)⁻¹)
    (g : Point d → Point d → ℝ) (hg : ∀ x, MemLp (g x) 2 μ)
    (ht : ∀ x ∈ J, EnergyTest μ s L j x (g x) (hg x)) :
    (∑ x ∈ J, ⟪hf.toLp f, (hg x).toLp (g x)⟫^2) ≤ (D*L*N) * bumpWeight i j := by
  let r := L * dyadicRadius j
  have hr := mul_pos hL (Retained.radius_pos j)
  have hi := Retained.radius_pos i
  let B := fun x : Point d => ball par x r
  have hm (x) : MeasurableSet (B x) := measurableSet_annulus measurableSet_Iio _
  have hrow (x) (hx : x ∈ J) :
      ENNReal.ofReal (⟪hf.toLp f, (hg x).toLp (g x)⟫^2) ≤
        ENNReal.ofReal (D*r) * heatEnergy μ s (B x) f := by
    obtain ⟨hsub,hzero,hn,_⟩ := ht x hx
    obtain ⟨hl,hu⟩ := hμ.bounds x (hj x hx) r hr hd
    have hp : 0 < μ (B x) := (ENNReal.ofReal_pos.mpr
      (div_pos (Real.rpow_pos_of_pos hr _) hμ.positive)).trans_le hl
    exact (local_pair_bound (hm x) hp (hu.trans_lt ENNReal.ofReal_lt_top)
      f (g x) hf (hg x) hn hsub hzero).trans (hP x (hj x hx) r hr hd f (hf.restrict _))
  have h := Finset.sum_le_sum hrow
  rw [← Finset.mul_sum] at h
  have hsum := (heatEnergy_cover_univ μ s f J B (fun x _ => hm x) hov).trans
    (mul_le_mul_of_nonneg_left he zero_le)
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (bumpWeight_nonneg i j))).mp
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  refine (h.trans (mul_le_mul_of_nonneg_left hsum zero_le)).trans_eq ?_
  rw [bumpWeight_ratio hij, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg N),
    ← ENNReal.ofReal_mul (mul_pos hD hr).le]
  apply congrArg ENNReal.ofReal
  unfold dyadicRadius
  ring


/-- The parabolic Bessel estimate at all dyadic lengths strictly below
the diameter. Enlarged test balls may cover the whole support.
Tests have zero mean, bounded norm and bounded scaled energy. -/
theorem energy_bessel (hs : 0 < s) (hC : 0 < C) (hb : 0 < b) (hL : 0 < L) (d : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ μ : Measure (Point d), ADR par s C μ → Spread μ b →
    ∀ (I : Finset ℤ) (J : ℤ → Finset (Point d)) (g : ℤ → Point d → Point d → ℝ)
      (hg : ∀ i x, MemLp (g i x) 2 μ),
      (∀ i ∈ I, Below par μ (dyadicRadius i)) →
      (∀ i ∈ I, (↑(J i) : Set (Point d)).Pairwise (fun y z => dyadicRadius i ≤ gauge (par y z))) →
      (∀ i ∈ I, ∀ x ∈ J i, x ∈ μ.support ∧ EnergyTest μ s L i x (g i x) (hg i x)) →
      ∀ f : Lp ℝ 2 μ, (∑ i ∈ I, ∑ x ∈ J i, ⟪f, (hg i x).toLp (g i x)⟫^2) ≤ K * ‖f‖^2 := by
  obtain ⟨D,hD,hP⟩ := heat_poincare (d := d) hs hC hb
  obtain ⟨N,hN⟩ := par_homogeneous.separated_overlap (d := d) gauge_par_comm (mul_pos zero_lt_two hL)
  let A := D * L * ((N:ℝ)+1) + N*L
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨K,hK,h⟩ := scale_bessel N hA
  refine ⟨K,hK,?_⟩
  intro μ hμ hsp I J g hg hd hsep ht
  have hov (i) (hi : i ∈ I) (x : Point d) :
      ((J i).filter fun y => gauge (par x y) ≤ 2*L*dyadicRadius i).card ≤ N :=
    hN _ (Retained.radius_pos i) _ (hsep i hi) x
  apply h I J (fun i x => (hg i x).toLp (g i x))
  · intro i hi j hj hij x hx
    have hj' := Retained.radius_pos j
    have ho (p : Point d) :
        ((J j).filter fun y => p ∈ ball par y (L * dyadicRadius j)).card ≤ N := by
      refine le_trans (Finset.card_le_card ?_) (hov j hj p)
      intro y hy
      obtain ⟨hy,hpy⟩ := Finset.mem_filter.mp hy
      refine Finset.mem_filter.mpr ⟨hy,?_⟩
      rw [gauge_par_comm]
      linarith [show gauge (par y p) < L * dyadicRadius j from hpy, mul_pos hL hj']
    by_cases hsmall : Below par μ (L * dyadicRadius j)
    · refine le_trans (energy_row_bound hμ hL hD (hP μ hμ hsp) hij hsmall
        (J j) (fun y hy => (ht j hj y hy).1) ho (g i x) (hg i x) (ht i hi x hx).2.2.2.2
        (g j) (hg j) (fun y hy => (ht j hj y hy).2)) ?_
      refine mul_le_mul_of_nonneg_right ?_ (bumpWeight_nonneg i j)
      exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
        (mul_pos hD hL).le).trans (le_add_of_nonneg_right (by positivity))
    have hdiam (u) (hu : u ∈ μ.support) (v) (hv : v ∈ μ.support) :
        gauge (par u v) ≤ L * dyadicRadius j :=
      le_of_not_gt fun hlt => hsmall ⟨u,hu,v,hv,hlt⟩
    obtain ⟨u,hu,v,hv,huv⟩ := hd i hi
    have hcard : (J j).card ≤ N := by
      refine le_trans (Finset.card_le_card ?_) (hov j hj u)
      intro y hy
      refine Finset.mem_filter.mpr ⟨hy,?_⟩
      exact (hdiam u hu y (ht j hj y hy).1).trans
        (mul_le_mul_of_nonneg_right (by linarith) hj'.le)
    have hratio : 1 ≤ L * bumpWeight i j := by
      rw [bumpWeight_ratio hij, ← mul_div_assoc]
      exact (one_le_div (Retained.radius_pos i)).mpr (huv.le.trans (hdiam u hu v hv))
    have hx' := (ht i hi x hx).2.2.2.1
    calc
      _ ≤ ∑ _y ∈ J j, (1:ℝ) := by
        refine Finset.sum_le_sum fun y hy => ?_
        have hy' := (ht j hj y hy).2.2.2.1
        have hle := (abs_real_inner_le_norm _ _).trans
          ((mul_le_of_le_one_left (norm_nonneg _) hx').trans hy')
        simpa using pow_le_pow_left₀ (abs_nonneg _) hle 2
      _ ≤ (N:ℝ) := by simpa using (show ((J j).card:ℝ) ≤ N by exact_mod_cast hcard)
      _ ≤ N * L * bumpWeight i j := by
        rw [mul_assoc]
        exact le_mul_of_one_le_right (by positivity) hratio
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
        (bumpWeight_nonneg i j)
  · intro i hi j hj hij y hy
    refine le_trans (Finset.card_le_card ?_) (hov i hi y)
    intro x hx
    obtain ⟨hx,hne⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hx,?_⟩
    by_contra! hlt
    apply hne
    apply inner_eq_zero_of_disjoint_support
    refine Set.disjoint_left.mpr ?_
    intro p hp hq
    have hpx : gauge (par x p) < L * dyadicRadius i := (ht i hi x hx).2.1 hp
    have hpy : gauge (par y p) < L * dyadicRadius j := (ht j hj y hy).2.1 hq
    rw [gauge_par_comm x p] at hpx
    linarith [par_triangle y p x, mul_le_mul_of_nonneg_left (Retained.radius_anti hij) hL.le]

end Parabolic
