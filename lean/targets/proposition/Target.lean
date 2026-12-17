import Mathlib.Analysis.Convex.Combination
import Mathlib.Data.Matrix.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Instances.Real.Lemmas

open Set
open scoped BigOperators

abbrev WhiddenDegreeSpace (d : ℕ) := Fin d → ℝ

noncomputable def whiddenDegreeLattice {d : ℕ} (v : Fin d → ℤ) : WhiddenDegreeSpace d :=
  fun j => (v j : ℝ)

noncomputable def whiddenDegreeRow {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℤ) (i : Fin n) (x : WhiddenDegreeSpace d) : ℝ :=
  ∑ j, (A i j : ℝ) * x j

def whiddenDegreePolytope {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℤ) (b : Fin n → ℤ) :
    Set (WhiddenDegreeSpace d) :=
  {x | ∀ i, whiddenDegreeRow A i x ≤ (b i : ℝ)}

def WhiddenDegreeIntegral {d : ℕ} (P : Set (WhiddenDegreeSpace d)) : Prop :=
  ∃ V : Set (Fin d → ℤ), V.Finite ∧ V.Nonempty ∧ P = convexHull ℝ (whiddenDegreeLattice '' V)

/-- A member of the support cone gives a full-dimensional lattice polytope
with a supporting hyperplane for every row. -/
def WhiddenDegreeSupport {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℤ) (b : Fin n → ℤ) : Prop :=
  WhiddenDegreeIntegral (whiddenDegreePolytope A b) ∧ (interior (whiddenDegreePolytope A b)).Nonempty ∧
    ∀ i, (∃ j, A i j ≠ 0) ∧ ∃ x ∈ whiddenDegreePolytope A b, whiddenDegreeRow A i x = (b i : ℝ)

/-- For a support-cone member and `k ≤ d`, Whidden's Proposition 1.2 and
Theorem 2.3 identify degree at least `k` with an interior lattice point in
the `(d - k + 1)`-fold dilation. Scaling the right-hand side gives that dilation. -/
def WhiddenDegreeAtLeast {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℤ) (k : ℕ) (b : Fin n → ℤ) :
    Prop :=
  ∃ v : Fin d → ℤ, whiddenDegreeLattice v ∈ interior (whiddenDegreePolytope A (fun i => ((d - k + 1 : ℕ) : ℤ) * b i))

/-- The universal assertion of Whidden, arXiv:2612.21284v1, Conjecture 1.3(i). -/
def wishpool_target_prop : Prop :=
  ∀ (n d : ℕ) (A : Matrix (Fin n) (Fin d) ℤ) (k : ℕ), k ≤ d →
  ∀ (s : ℕ), 0 < s →
  ∀ (w : Fin s → ℝ) (input : Fin s → Fin n → ℤ) (b : Fin n → ℤ),
    (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
    (∑ i, w i = 1) →
    (∀ j, ∑ i, w i * (input i j : ℝ) = (b j : ℝ)) →
    (∀ i, WhiddenDegreeSupport A (input i) ∧ WhiddenDegreeAtLeast A k (input i)) →
    WhiddenDegreeSupport A b →
    WhiddenDegreeAtLeast A k b
