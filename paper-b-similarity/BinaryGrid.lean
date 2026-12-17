import Obstruct
import GridSound
import EuclidHex

/-! Proposition `prop:binarygrid`: planar inputs on the 22-grid, planar responses of diameter
at most two, squared loss and squared gaps in `{0,-1}`. -/
namespace VCC.Appx
noncomputable section
open Finset DesignRisk GridGap VCC.Realization

/-- Selected lattice pairs: endpoints and the lattice query of each pair. -/
structure Pairs {I : Type*} (x : I → Point) where
  K : Type
  a : K → I
  b : K → I
  q : ∀ k, Query x (a k) (b k)

variable {I : Type*} [DecidableEq I] {x : I → Point}

omit [DecidableEq I] in
theorem query_dists (k : Query x i j) :
    dist (site (x i)) (centre k.axis k.base) = 11 ∧ dist (site (x j)) (centre k.axis k.base) = 11 := by
  rw [rotated, rotated]
  rcases k.ends with ⟨h1,h2⟩|⟨h1,h2⟩
  · rw [h1, h2]
    exact at_ends _
  · rw [h1, h2]
    exact ⟨(at_ends _).2, (at_ends _).1⟩

omit [DecidableEq I] in
theorem query_far (hi : Function.Injective x) (k : Query x i j) (l : I) (hl : l ≠ i)
    (hl' : l ≠ j) : 17 ≤ dist (site (x l)) (centre k.axis k.base) := by
  have ht : ∀ v : Bool, Function.Injective (turn v) := by
    intro v u w h'
    cases v <;> simpa [turn] using h'
  rw [rotated]
  rcases k.ends with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact off_ends _ _ (fun e => hl (hi (ht _ (e.trans h1.symm))))
      (fun e => hl' (hi (ht _ (e.trans h2.symm))))
  · exact off_ends _ _ (fun e => hl' (hi (ht _ (e.trans h1.symm))))
      (fun e => hl (hi (ht _ (e.trans h2.symm))))

/-- The grid instance as a layout: queries `some k` at the selected midpoints, and the
reference `none` half a step to the right of the site `r`. -/
def gridLayout (hi : Function.Injective x) (P : Pairs x) (r : I)
    (miss : ∀ i, x i ≠ right (x r)) : Layout Plane I (Option P.K) where
  x := site ∘ x
  q g := match g with
    | none => horizontal (x r)
    | some k => centre (P.q k).axis (P.q k).base
  e g := match g with
    | none => {r}
    | some k => {P.a k, P.b k}
  inhabited g := by cases g <;> simp
  inside g i hi' := by
    cases g with
    | none =>
      simp only [mem_singleton] at hi'
      subst hi'
      exact (at_ends _).1
    | some k =>
      simp only [mem_insert, mem_singleton] at hi'
      rcases hi' with rfl|rfl
      · exact (query_dists (P.q k)).1
      · exact (query_dists (P.q k)).2
  outside g i hi' := by
    cases g with
    | none =>
      simp only [mem_singleton] at hi'
      exact le_trans (by norm_num) (off_ends _ _ (hi.ne hi') (miss i))
    | some k =>
      simp only [mem_insert, mem_singleton, not_or] at hi'
      exact le_trans (by norm_num) (query_far hi (P.q k) i hi'.1 hi'.2)
  apart i j h := le_trans (by norm_num) (sites_apart _ _ (hi.ne h))

variable (hi : Function.Injective x) (P : Pairs x) {r : I} (miss : ∀ i, x i ≠ right (x r))

/-- The squared gap of a selected pair against the reference, for planar responses of
diameter at most two: `B(q_ij) - B(q_*) = -|y_i - y_j|^2/4`. -/
theorem grid_sq_gap {y : I → Plane} (hy : VectorRisk.diam y 2) (k : P.K) :
    sqRad (gridLayout hi P r miss) y (some k) - sqRad (gridLayout hi P r miss) y none =
      -(dist (y (P.a k)) (y (P.b k)) ^ 2 / 4) := by
  rw [sqRad_pair _ (g := some k) rfl hy, sqRad_single _ (g := none) rfl hy]
  ring

/-- Exact feasibility of squared gaps `0` on `Z` and `-1` on `O`. -/
def BinFeasible (Z O : Set P.K) : Prop :=
  ∃ y : I → Plane, VectorRisk.diam y 2 ∧
    (∀ k ∈ Z, sqRad (gridLayout hi P r miss) y (some k) -
      sqRad (gridLayout hi P r miss) y none = 0) ∧
    (∀ k ∈ O, sqRad (gridLayout hi P r miss) y (some k) -
      sqRad (gridLayout hi P r miss) y none = -1)

/-- The pairs requesting the squared gap zero. -/
def zeroRel (Z : Set P.K) (i j : I) : Prop := ∃ k ∈ Z, P.a k = i ∧ P.b k = j

/-- Contraction: exact feasibility is a placement of the contracted graph with diameter at most
two and every requested pair exactly two apart. In particular a request `-1` inside one class
of zero requests (a loop) makes the instance infeasible. -/
theorem contract_iff (Z O : Set P.K) :
    BinFeasible hi P miss Z O ↔
      ∃ z : Quot (zeroRel P Z) → Plane, VectorRisk.diam z 2 ∧
        ∀ k ∈ O, dist (z (Quot.mk _ (P.a k))) (z (Quot.mk _ (P.b k))) = 2 := by
  constructor
  · rintro ⟨y,hy,hz,ho⟩
    have resp : ∀ i j, zeroRel P Z i j → y i = y j := by
      rintro i j ⟨k,hk,rfl,rfl⟩
      have := hz k hk
      rw [grid_sq_gap hi P miss hy k] at this
      have h2 : dist (y (P.a k)) (y (P.b k)) = 0 := by nlinarith [dist_nonneg (x := y (P.a k)) (y := y (P.b k))]
      exact dist_eq_zero.mp h2
    refine ⟨Quot.lift y resp, fun u v => ?_, fun k hk => ?_⟩
    · induction u using Quot.ind
      induction v using Quot.ind
      exact hy _ _
    · have := ho k hk
      rw [grid_sq_gap hi P miss hy k] at this
      have hd := hy (P.a k) (P.b k)
      show dist (y (P.a k)) (y (P.b k)) = 2
      nlinarith [dist_nonneg (x := y (P.a k)) (y := y (P.b k))]
  · rintro ⟨z,hz,ho⟩
    let y : I → Plane := fun i => z (Quot.mk _ i)
    have hy : VectorRisk.diam y 2 := fun i j => hz _ _
    refine ⟨y, hy, fun k hk => ?_, fun k hk => ?_⟩
    · rw [grid_sq_gap hi P miss hy k]
      have : y (P.a k) = y (P.b k) := congrArg z (Quot.sound ⟨k,hk,rfl,rfl⟩)
      rw [this, dist_self]
      ring
    · rw [grid_sq_gap hi P miss hy k]
      show -(dist (z (Quot.mk _ (P.a k))) (z (Quot.mk _ (P.b k))) ^ 2 / 4) = -1
      rw [ho k hk]
      norm_num

theorem loop_infeasible (Z O : Set P.K) {k : P.K} (hk : k ∈ O)
    (hl : Quot.mk (zeroRel P Z) (P.a k) = Quot.mk _ (P.b k)) : ¬ BinFeasible hi P miss Z O := by
  rw [contract_iff]
  rintro ⟨z,_,ho⟩
  have := ho k hk
  rw [hl, dist_self] at this
  norm_num at this

/-- A proper three-colouring of the contracted graph gives exact feasibility, through an
equilateral placement of side two. -/
theorem colour_feasible (Z O : Set P.K) (c : Quot (zeroRel P Z) → Fin 3)
    (hc : ∀ k ∈ O, c (Quot.mk _ (P.a k)) ≠ c (Quot.mk _ (P.b k))) :
    BinFeasible hi P miss Z O := by
  rw [contract_iff]
  refine ⟨fun u => tri (c u), fun u v => ?_, fun k hk => ?_⟩
  · simp only [tri_dist]
    split_ifs <;> norm_num
  · simp only [tri_dist, if_neg (hc k hk)]

/-- Proposition `prop:binarygrid`, the full mathematical equivalence: squared gaps `0` on `Z`
and `-1` on `O` are exactly feasible iff the graph obtained by contracting the zero requests is
properly three-colourable (in particular has no loop). The direction from a placement to a
colouring is the plane-width bound of Kamiński, Medvedev and Milanič, proved in
`VCC.Euclid.three_parts_unit` and applied after scaling by `1/√3`. -/
theorem binarygrid_iff [Fintype I] (Z O : Set P.K) :
    BinFeasible hi P miss Z O ↔
      ∃ c : Quot (zeroRel P Z) → Fin 3, ∀ k ∈ O, c (Quot.mk _ (P.a k)) ≠ c (Quot.mk _ (P.b k)) := by
  constructor
  · intro h
    obtain ⟨z,hz,ho⟩ := (contract_iff hi P miss Z O).mp h
    have s3 : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
    let w : I → Plane := fun i => (1 / √3) • z (Quot.mk _ i)
    have hw (i j : I) : dist (w i) (w j) = 1 / √3 * dist (z (Quot.mk _ i)) (z (Quot.mk _ j)) := by
      simp only [w]
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos (by positivity)]
    obtain ⟨c0,hc0⟩ := VCC.Euclid.three_parts_unit w (fun i j => by
      rw [hw, show (2:ℝ) / √3 = 1 / √3 * 2 by ring]
      exact mul_le_mul_of_nonneg_left (hz _ _) (by positivity))
    refine ⟨fun u => c0 (Quot.out u), fun k hk he => ?_⟩
    have := hc0 _ _ he
    rw [hw, Quot.out_eq, Quot.out_eq, ho k hk] at this
    have := VCC.Euclid.one_lt_two_div_sqrt_three
    rw [show (2:ℝ) / √3 = 1 / √3 * 2 by ring] at this
    linarith
  · rintro ⟨c,hc⟩
    exact colour_feasible hi P miss Z O c hc

end
end VCC.Appx
