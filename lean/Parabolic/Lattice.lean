-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Parabolic.StopGrid
public import Parabolic.Detection
public import Parabolic.GridSelect
public import Parabolic.CanonicalBessel

@[expose] public section
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Parabolic

variable {d : ℕ}

namespace Lattice

variable {μ : Measure (Point d)} {S : Set (Point d)} {Q R c J : ℝ}
  (G : Lattice μ S Q R c J)

theorem center_support (i : ℕ) {p : Point d} (hp : p ∈ S) : G.center i p ∈ μ.support :=
  G.supp (G.sub i p hp (G.center_mem i p hp))

include G in
theorem meas_top : MeasurableSet S := by
  obtain ⟨p,hp⟩ := G.inhabited
  simpa only [G.root p hp] using G.meas 0 p hp

/-- The three coefficients vanish outside the top. -/
def beta (k : ℕ) (s h : ℝ) (i : ℕ) (p : Point d) : ℝ :=
  S.indicator (fun q => Real.sqrt (betaSq par μ s k (G.center i q) (h*(R/Q^i))).toReal) p

def alpha (k : ℕ) (s L : ℝ) (i : ℕ) (p : Point d) : ℝ :=
  S.indicator (fun q => (alphaError μ k s (G.center i q) (R/Q^i) L).toReal) p

def theta {s A : ℝ} (hu : ∀ x r, 0 < r → μ (ball par x r) ≤ ENNReal.ofReal (A*r^s))
    (T : Fin d → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (L : ℝ) (i : ℕ) (p : Point d) : ℝ :=
  S.indicator (fun q => Real.sqrt ((thetaMass hu T L (R/Q^i) (G.center i q)).toReal /
    μ.real (G.cell i q))) p

end Lattice

end Parabolic
