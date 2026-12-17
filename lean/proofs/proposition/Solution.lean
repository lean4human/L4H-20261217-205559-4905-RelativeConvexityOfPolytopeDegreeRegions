-- trureturing-ref: f756fd7a6fd9869b09ad875b9114a42b6a8d663d
import Target
import D5.S0.Certificates.Geometry.WhiddenQuestion11Refutation
import Batteries.Tactic.OpenPrivate
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Set
open scoped BigOperators

open private
  WhiddenQuestion11Refutation.Q
  WhiddenQuestion11Refutation.lattice
  WhiddenQuestion11Refutation.InteriorLattice
  WhiddenQuestion11Refutation.p0
  WhiddenQuestion11Refutation.p1
  WhiddenQuestion11Refutation.integral_Q
  WhiddenQuestion11Refutation.center_interior
  WhiddenQuestion11Refutation.p0_interior_lattice
  WhiddenQuestion11Refutation.p2_interior_lattice
  WhiddenQuestion11Refutation.p1_hollow
  from D5.S0.Certificates.Geometry.WhiddenQuestion11Refutation

/-- The columns correspond to the coordinates `t, z, x₁, x₂, y₁, y₂`. -/
private def whiddenA : Matrix (Fin 10) (Fin 6) ℤ :=
  Matrix.of ![![-1, 0, 0, 0, 0, 0],
              ![1, 0, 0, 0, 0, 0],
              ![1, -2, 0, 0, 0, 0],
              ![-1, 2, 0, 0, 0, 0],
              ![0, 0, -1, 0, 0, 0],
              ![0, 0, 0, -1, 0, 0],
              ![0, 0, 0, 0, -1, 0],
              ![0, 0, 0, 0, 0, -1],
              ![-1, 0, 1, 1, 0, 0],
              ![1, 0, 0, 0, 1, 1]]

private def whiddenBound (a : ℤ) : Fin 10 → ℤ := ![0, 4, 0, 2, 0, 0, 0, 0, a, 6 - a]

private theorem whiddenRow_formula (i : Fin 10) (p : WhiddenDegreeSpace 6) :
    whiddenDegreeRow whiddenA i p =
      ![-p 0, p 0, p 0 - 2 * p 1, 2 * p 1 - p 0, -p 2, -p 3, -p 4, -p 5,
        p 2 + p 3 - p 0, p 4 + p 5 + p 0] i := by
  simp only [whiddenDegreeRow, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  change (whiddenA i 0 : ℝ) * p 0 + ((whiddenA i 1 : ℝ) * p 1 +
    ((whiddenA i 2 : ℝ) * p 2 + ((whiddenA i 3 : ℝ) * p 3 +
      ((whiddenA i 4 : ℝ) * p 4 + (whiddenA i 5 : ℝ) * p 5)))) = _
  fin_cases i <;> norm_num [whiddenA] <;> ring

private theorem whiddenRow_nonzero (i : Fin 10) : ∃ j, whiddenA i j ≠ 0 := by
  fin_cases i
  · exact ⟨0, by norm_num [whiddenA]⟩
  · exact ⟨0, by norm_num [whiddenA]⟩
  · exact ⟨0, by norm_num [whiddenA]⟩
  · exact ⟨0, by norm_num [whiddenA]⟩
  · exact ⟨2, by norm_num [whiddenA]⟩
  · exact ⟨3, by norm_num [whiddenA]⟩
  · exact ⟨4, by norm_num [whiddenA]⟩
  · exact ⟨5, by norm_num [whiddenA]⟩
  · exact ⟨0, by norm_num [whiddenA]⟩
  · exact ⟨0, by norm_num [whiddenA]⟩

private theorem whiddenPolytope_eq (a : ℤ) :
    whiddenDegreePolytope whiddenA (whiddenBound a) = WhiddenQuestion11Refutation.Q (a : ℝ) := by
  apply Set.ext
  intro p
  change (∀ i, whiddenDegreeRow whiddenA i p ≤ (whiddenBound a i : ℝ)) ↔
    p ∈ WhiddenQuestion11Refutation.Q (a : ℝ)
  simp only [whiddenRow_formula]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    have h5 := h 5
    have h6 := h 6
    have h7 := h 7
    have h8 := h 8
    have h9 := h 9
    norm_num [whiddenBound, Int.cast_sub] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
    exact ⟨by linarith only [h0], h1, by linarith only [h2], by linarith only [h3],
      by linarith only [h4], by linarith only [h5], by linarith only [h6],
      by linarith only [h7], by linarith only [h8], by linarith only [h9]⟩
  · intro hp i
    obtain ⟨ht0, ht4, hzl, hzu, hx1, hx2, hy1, hy2, hx, hy⟩ := hp
    fin_cases i <;> norm_num [whiddenBound, Int.cast_sub] <;> linarith

/-- At height `t`, set `x₂ = y₂ = 0` and vary the three remaining coordinates in intervals. -/
private noncomputable def whiddenBoxPoint (t u x y : ℝ) : WhiddenDegreeSpace 6 :=
  ![t, t / 2 + u, x, 0, y, 0]

private theorem whiddenBox_mem {a t u x y : ℝ}
    (ht : t ∈ Icc 0 4) (hu : u ∈ Icc 0 1)
    (hx : x ∈ Icc 0 (t + a)) (hy : y ∈ Icc 0 (6 - t - a)) :
    whiddenBoxPoint t u x y ∈ WhiddenQuestion11Refutation.Q a := by
  change 0 ≤ t ∧ t ≤ 4 ∧ t ≤ 2 * (t / 2 + u) ∧ 2 * (t / 2 + u) ≤ t + 2 ∧
    0 ≤ x ∧ 0 ≤ (0 : ℝ) ∧ 0 ≤ y ∧ 0 ≤ (0 : ℝ) ∧ x + 0 ≤ t + a ∧ y + 0 ≤ 6 - t - a
  exact ⟨ht.1, ht.2, by linarith only [hu.1], by linarith only [hu.2], hx.1, le_rfl,
    hy.1, le_rfl, by simpa only [add_zero] using hx.2, by simpa only [add_zero] using hy.2⟩

private theorem whiddenRow_attains {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 2) (i : Fin 10) :
    ∃ p ∈ WhiddenQuestion11Refutation.Q a,
      whiddenDegreeRow whiddenA i p = ![0, 4, 0, 2, 0, 0, 0, 0, a, 6 - a] i := by
  let bottom := whiddenBoxPoint 0 0 0 0
  let top := whiddenBoxPoint 4 0 0 0
  let upperZ := whiddenBoxPoint 0 1 0 0
  let upperX := whiddenBoxPoint 0 0 a 0
  let upperY := whiddenBoxPoint 0 0 0 (6 - a)
  have hbottom : bottom ∈ WhiddenQuestion11Refutation.Q a := by
    apply whiddenBox_mem <;> norm_num [Set.mem_Icc] <;> linarith only [ha, ha']
  have htop : top ∈ WhiddenQuestion11Refutation.Q a := by
    apply whiddenBox_mem <;> norm_num [Set.mem_Icc] <;> linarith only [ha, ha']
  have hupperZ : upperZ ∈ WhiddenQuestion11Refutation.Q a := by
    apply whiddenBox_mem <;> norm_num [Set.mem_Icc] <;> linarith only [ha, ha']
  have hupperX : upperX ∈ WhiddenQuestion11Refutation.Q a := by
    apply whiddenBox_mem <;> norm_num [Set.mem_Icc] <;> linarith only [ha, ha']
  have hupperY : upperY ∈ WhiddenQuestion11Refutation.Q a := by
    apply whiddenBox_mem <;> norm_num [Set.mem_Icc] <;> linarith only [ha, ha']
  fin_cases i
  · exact ⟨bottom, hbottom, by norm_num [whiddenRow_formula, bottom, whiddenBoxPoint]⟩
  · exact ⟨top, htop, by norm_num [whiddenRow_formula, top, whiddenBoxPoint]⟩
  · exact ⟨bottom, hbottom, by norm_num [whiddenRow_formula, bottom, whiddenBoxPoint]⟩
  · exact ⟨upperZ, hupperZ, by norm_num [whiddenRow_formula, upperZ, whiddenBoxPoint]⟩
  · exact ⟨bottom, hbottom, by norm_num [whiddenRow_formula, bottom, whiddenBoxPoint]⟩
  · exact ⟨bottom, hbottom, by norm_num [whiddenRow_formula, bottom, whiddenBoxPoint]⟩
  · exact ⟨bottom, hbottom, by norm_num [whiddenRow_formula, bottom, whiddenBoxPoint]⟩
  · exact ⟨bottom, hbottom, by norm_num [whiddenRow_formula, bottom, whiddenBoxPoint]⟩
  · exact ⟨upperX, hupperX, by norm_num [whiddenRow_formula, upperX, whiddenBoxPoint]⟩
  · exact ⟨upperY, hupperY, by norm_num [whiddenRow_formula, upperY, whiddenBoxPoint]⟩

private theorem whiddenBound_cast (a : ℤ) (i : Fin 10) :
    (whiddenBound a i : ℝ) = ![0, 4, 0, 2, 0, 0, 0, 0, (a : ℝ), 6 - (a : ℝ)] i := by
  fin_cases i <;> norm_num [whiddenBound, Int.cast_sub]

private theorem whiddenSupport {a : ℤ} (ha : 0 ≤ a) (ha' : a ≤ 2) :
    WhiddenDegreeSupport whiddenA (whiddenBound a) := by
  have haR : (0 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have haR' : (a : ℝ) ≤ 2 := by exact_mod_cast ha'
  unfold WhiddenDegreeSupport
  rw [whiddenPolytope_eq]
  refine ⟨WhiddenQuestion11Refutation.integral_Q a ha ha',
    ⟨_, WhiddenQuestion11Refutation.center_interior haR haR'⟩, ?_⟩
  intro i
  exact ⟨whiddenRow_nonzero i, by
    rw [whiddenBound_cast]
    exact whiddenRow_attains haR haR' i⟩

private theorem whiddenDegree_iff (a : ℤ) :
    WhiddenDegreeAtLeast whiddenA 6 (whiddenBound a) ↔
      ∃ v : Fin 6 → ℤ, whiddenDegreeLattice v ∈ interior (WhiddenQuestion11Refutation.Q (a : ℝ)) := by
  have scaled : (fun i : Fin 10 => ((6 - 6 + 1 : ℕ) : ℤ) * whiddenBound a i) =
      whiddenBound a := by
    funext i
    change 1 * whiddenBound a i = whiddenBound a i
    exact one_mul _
  unfold WhiddenDegreeAtLeast
  rw [scaled, whiddenPolytope_eq]

private noncomputable def whiddenWeights : Fin 2 → ℝ := fun _ => 1 / 2

private def whiddenInputs : Fin 2 → Fin 10 → ℤ := ![whiddenBound 0, whiddenBound 2]

private theorem whiddenMidpoint (i : Fin 10) :
    ∑ j, whiddenWeights j * (whiddenInputs j i : ℝ) = (whiddenBound 1 i : ℝ) := by
  fin_cases i <;> norm_num [Fin.sum_univ_two, whiddenWeights, whiddenInputs, whiddenBound]

private theorem whiddenLattice_bridge (v : Fin 6 → ℤ) :
    WhiddenQuestion11Refutation.lattice v = whiddenDegreeLattice v := by
  rfl

private theorem whiddenEndpoint (i : Fin 2) :
    WhiddenDegreeSupport whiddenA (whiddenInputs i) ∧
      WhiddenDegreeAtLeast whiddenA 6 (whiddenInputs i) := by
  fin_cases i
  · change WhiddenDegreeSupport whiddenA (whiddenBound 0) ∧
      WhiddenDegreeAtLeast whiddenA 6 (whiddenBound 0)
    exact ⟨whiddenSupport (by norm_num) (by norm_num),
      (whiddenDegree_iff 0).2 (by
        simpa only [WhiddenQuestion11Refutation.InteriorLattice, WhiddenQuestion11Refutation.p0,
          whiddenLattice_bridge, Int.cast_zero] using
          WhiddenQuestion11Refutation.p0_interior_lattice)⟩
  · change WhiddenDegreeSupport whiddenA (whiddenBound 2) ∧
      WhiddenDegreeAtLeast whiddenA 6 (whiddenBound 2)
    exact ⟨whiddenSupport (by norm_num) (by norm_num),
      (whiddenDegree_iff 2).2 WhiddenQuestion11Refutation.p2_interior_lattice⟩

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  unfold wishpool_target_prop at h
  have midpointDegree := h 10 6 whiddenA 6 (by norm_num) 2 (by norm_num)
    whiddenWeights whiddenInputs (whiddenBound 1)
    (by intro i; norm_num [whiddenWeights])
    (by norm_num [Fin.sum_univ_two, whiddenWeights])
    whiddenMidpoint whiddenEndpoint (whiddenSupport (by norm_num) (by norm_num))
  apply WhiddenQuestion11Refutation.p1_hollow
  simpa only [WhiddenQuestion11Refutation.InteriorLattice, WhiddenQuestion11Refutation.p1,
    whiddenLattice_bridge, Int.cast_one] using
    (whiddenDegree_iff 1).1 midpointDegree
