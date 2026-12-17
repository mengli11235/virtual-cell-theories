import Sandwich
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The attainable radii for exact labels

For exact labels `y` at references `x a` with half range at most `H` and compatible at slope
`L`, the minimax radius at `q` ranges over exactly the interval
`[min_{a,b} max {L (a|b)_q, L (d_a + d_b) / 2 - H}, L ρ_q]`,
where `d_a = dist (x a) q`, `ρ_q = min_a d_a` and `(a|b)_q = (d_a + d_b - dist (x a) (x b)) / 2`
is the Gromov product. The minimum runs over ordered pairs, including `a = b`.

* `radius_exact`: for exact labels the radius is `min_{a,b} (y a - y b + L (d_a + d_b)) / 2`;
* `pairVal_eq`: the pair term `(L (d_a + d_b) - min (2H) (L dist (x a) (x b))) / 2` equals
  `max {L (a|b)_q, L (d_a + d_b) / 2 - H}`;
* `low_le_radius`, `radius_le_near`: the two ends bound every admissible radius;
* `low_attained`: the labels `min (2H) (L dist (x a) ·) - H` attain the lower end;
* `interval_iff`: every value between the ends is attained, by scaling these labels.
-/

namespace VCC.Panel
open Finset

variable {X I : Type*} [PseudoMetricSpace X] [Fintype I] [Nonempty I]

/-- Exact labels `y` at the references `x`, with slope bound `L`. -/
def exact (x : I → X) (y : I → ℝ) (L : ℝ) (hL : 0 ≤ L) : Panel I X := ⟨x, y, y, L, hL⟩

variable (x : I → X) {L : ℝ} (hL : 0 ≤ L) (H : ℝ) (q : X)

/-- The radius for exact labels as a minimum over ordered pairs of references. -/
theorem radius_exact (y : I → ℝ) :
    (exact x y L hL).radius q = univ.inf' univ_nonempty
      (fun p : I × I => (y p.1 - y p.2 + L * (dist (x p.1) q + dist (x p.2) q)) / 2) := by
  set D := exact x y L hL
  apply le_antisymm
  · apply le_inf'
    intro p _
    have hu := D.upper_le q p.1
    have hl := D.lower_ge q p.2
    unfold radius
    change D.upper q ≤ y p.1 + L * dist (x p.1) q at hu
    change y p.2 - L * dist (x p.2) q ≤ D.lower q at hl
    linarith
  · obtain ⟨a, -, ha⟩ := exists_mem_eq_inf' (s := (univ : Finset I)) univ_nonempty
      (fun i => D.hi i + D.L * dist (D.x i) q)
    obtain ⟨b, -, hb⟩ := exists_mem_eq_sup' (s := (univ : Finset I)) univ_nonempty
      (fun i => D.lo i - D.L * dist (D.x i) q)
    refine le_trans (inf'_le _ (mem_univ (a, b))) (le_of_eq ?_)
    have hu : D.upper q = y a + L * dist (x a) q := ha
    have hl : D.lower q = y b - L * dist (x b) q := hb
    unfold radius
    rw [hu, hl]
    ring

/-- The value of an ordered pair of references at the lower end. -/
noncomputable def pairVal (p : I × I) : ℝ :=
  (L * (dist (x p.1) q + dist (x p.2) q) - min (2 * H) (L * dist (x p.1) (x p.2))) / 2

/-- The lower end of the attainable interval. -/
noncomputable def low : ℝ := univ.inf' univ_nonempty (pairVal x (L := L) H q)

omit [Fintype I] [Nonempty I] in
/-- The pair value in terms of the Gromov product. -/
theorem pairVal_eq (p : I × I) :
    pairVal x (L := L) H q p = max (L * ((dist (x p.1) q + dist (x p.2) q
      - dist (x p.1) (x p.2)) / 2)) (L * (dist (x p.1) q + dist (x p.2) q) / 2 - H) := by
  unfold pairVal
  rcases le_total (2 * H) (L * dist (x p.1) (x p.2)) with h | h
  · rw [min_eq_left h, max_eq_right (by nlinarith)]; ring
  · rw [min_eq_right h, max_eq_left (by nlinarith)]; ring

variable {x H q}

/-- Every compatible exact labeling with half range at most `H` has radius at least `low`. -/
theorem low_le_radius {y : I → ℝ} (hc : (exact x y L hL).Compatible) {c : ℝ}
    (hy : ∀ i, |y i - c| ≤ H) : low x (L := L) H q ≤ (exact x y L hL).radius q := by
  rw [radius_exact x hL q y]
  apply le_inf'
  intro p _
  refine le_trans (inf'_le _ (mem_univ p)) ?_
  unfold pairVal
  have h1 : y p.2 - y p.1 ≤ 2 * H := by
    have := abs_le.1 (hy p.1); have := abs_le.1 (hy p.2); linarith
  have h2 : y p.2 - y p.1 ≤ L * dist (x p.1) (x p.2) := by
    have := hc p.2 p.1
    change y p.2 ≤ y p.1 + L * dist (x p.2) (x p.1) at this
    rw [dist_comm] at this; linarith
  have := le_min h1 h2
  linarith

omit [Nonempty I] in
/-- The radius is at most `L` times the distance to any reference. -/
theorem radius_le_near [Nonempty I] (y : I → ℝ) (a : I) :
    (exact x y L hL).radius q ≤ L * dist (x a) q := by
  rw [radius_exact x hL q y]
  refine le_trans (inf'_le _ (mem_univ (a, a))) (le_of_eq ?_)
  ring

/-- The nearest distance `ρ_q`. -/
noncomputable def near (x : I → X) (q : X) : ℝ := univ.inf' univ_nonempty fun a => dist (x a) q

theorem radius_le_rho (y : I → ℝ) : (exact x y L hL).radius q ≤ L * near x q := by
  obtain ⟨a, -, ha⟩ := exists_mem_eq_inf' (s := (univ : Finset I)) univ_nonempty
    (fun a => dist (x a) q)
  rw [near, ha]
  exact radius_le_near hL y a

/-- Constant labels attain the upper end `L ρ_q`. -/
theorem rho_attained : (exact x (fun _ => 0) L hL).radius q = L * near x q := by
  apply le_antisymm (radius_le_rho hL _)
  have := (exact x (fun _ => 0) L hL).radius_ge 0 0 (near x q)
    (fun i => by simp [exact]) (fun i => by simp [exact]) q
    (fun i => inf'_le (fun a => dist (x a) q) (mem_univ i))
  simpa using this

/-- The extremal labels. -/
noncomputable def extremal (a : I) : I → ℝ := fun i => min (2 * H) (L * dist (x a) (x i)) - H

omit [Fintype I] [Nonempty I] in
theorem extremal_compatible (a : I) :
    (exact x (extremal (x := x) (L := L) (H := H) a) L hL).Compatible := by
  intro i j
  change extremal (H := H) a i ≤ extremal (H := H) a j + L * dist (x i) (x j)
  unfold extremal
  have h := abs_min_sub_min_le_max (2 * H) (L * dist (x a) (x i)) (2 * H) (L * dist (x a) (x j))
  rw [sub_self, abs_zero, ← mul_sub, abs_mul, abs_of_nonneg hL] at h
  have hd : |dist (x a) (x i) - dist (x a) (x j)| ≤ dist (x i) (x j) := by
    rw [dist_comm (x a) (x i), dist_comm (x a) (x j)]
    exact abs_dist_sub_le _ _ _
  have h' := mul_le_mul_of_nonneg_left hd hL
  have h'' := le_trans h (max_le (by positivity) h')
  linarith [le_abs_self (min (2 * H) (L * dist (x a) (x i)) - min (2 * H) (L * dist (x a) (x j)))]

omit [Fintype I] [Nonempty I] in
include hL in
theorem extremal_range (hH : 0 ≤ H) (a i : I) :
    |extremal (x := x) (L := L) (H := H) a i| ≤ H := by
  unfold extremal
  have h0 : 0 ≤ min (2 * H) (L * dist (x a) (x i)) :=
    le_min (by linarith) (mul_nonneg hL dist_nonneg)
  have h1 : min (2 * H) (L * dist (x a) (x i)) ≤ 2 * H := min_le_left _ _
  rw [abs_le]; constructor <;> linarith

/-- The lower end is attained. -/
theorem low_attained (hH : 0 ≤ H) : ∃ a : I,
    (exact x (extremal (x := x) (L := L) (H := H) a) L hL).radius q = low x (L := L) H q := by
  obtain ⟨p, -, hp⟩ := exists_mem_eq_inf' (s := (univ : Finset (I × I))) univ_nonempty
    (pairVal x (L := L) H q)
  refine ⟨p.1, le_antisymm ?_ (low_le_radius hL (extremal_compatible hL p.1)
    (c := 0) fun i => by simpa using extremal_range hL hH p.1 i)⟩
  rw [radius_exact x hL q, low, hp]
  refine le_trans (inf'_le _ (mem_univ p)) (le_of_eq ?_)
  unfold extremal pairVal
  rw [dist_self, mul_zero, min_eq_right (by linarith)]
  ring

omit [Fintype I] [Nonempty I] in
/-- Scaling labels by `s ∈ [0, 1]` keeps them admissible. -/
theorem scale_compatible {y : I → ℝ} (hc : (exact x y L hL).Compatible) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : (exact x (fun i => s * y i) L hL).Compatible := by
  intro i j
  change s * y i ≤ s * y j + L * dist (x i) (x j)
  have h : y i ≤ y j + L * dist (x i) (x j) := hc i j
  have hd : 0 ≤ L * dist (x i) (x j) := mul_nonneg hL dist_nonneg
  nlinarith

theorem radius_continuous (y : I → ℝ) :
    Continuous fun s : ℝ => (exact x (fun i => s * y i) L hL).radius q := by
  simp_rw [radius_exact x hL q]
  exact Continuous.finset_inf'_apply univ_nonempty fun p _ =>
    (((continuous_id.mul continuous_const).sub (continuous_id.mul continuous_const)).add
      continuous_const).div_const 2

/-- The attainable radii form the interval `[low, L ρ_q]`. -/
theorem interval_iff (hH : 0 ≤ H) (t : ℝ) :
    (∃ y : I → ℝ, (exact x y L hL).Compatible ∧ (∃ c, ∀ i, |y i - c| ≤ H) ∧
        (exact x y L hL).radius q = t) ↔
      low x (L := L) H q ≤ t ∧ t ≤ L * near x q := by
  constructor
  · rintro ⟨y, hc, ⟨c, hy⟩, rfl⟩
    exact ⟨low_le_radius hL hc hy, radius_le_rho hL y⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨a, ha⟩ := low_attained (x := x) (q := q) hL hH
    set y := extremal (x := x) (L := L) (H := H) a
    let g := fun s : ℝ => (exact x (fun i => s * y i) L hL).radius q
    have g1 : g 1 = low x (L := L) H q := by simpa [g] using ha
    have g0 : g 0 = L * near x q := by simpa [g] using rho_attained (x := x) (q := q) hL
    have ht : t ∈ Set.Icc (g 1) (g 0) := ⟨by rw [g1]; exact h1, by rw [g0]; exact h2⟩
    obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := intermediate_value_Icc' zero_le_one
      (radius_continuous hL y).continuousOn ht
    refine ⟨fun i => s * y i, scale_compatible hL (extremal_compatible hL a) hs0 hs1,
      ⟨0, fun i => ?_⟩, hs⟩
    rw [sub_zero, abs_mul, abs_of_nonneg hs0]
    exact le_trans (mul_le_of_le_one_left (abs_nonneg _) hs1) (extremal_range hL hH a i)

end VCC.Panel
