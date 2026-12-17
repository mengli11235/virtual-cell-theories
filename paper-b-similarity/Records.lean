import Margin
import Example
import Sandwich

/-!
# Four records attain the optimal label range

The exact planar example of the subsection "Four records attain the optimal label range":
records at `(-8,0), (12,0), (25,9), (34,0)` with labels `0, 12, 4, -3` and queries
`q₁ = (0,0)`, `q₂ = (25,0)`. The radii at `L = 1, 2, 3, 4` are in `VCC.Example.four_values`.

* `records_compatible`: the labels are compatible at every `L ≥ 1`;
* `records_gaps`: on the reciprocal grid `1/4, 1/3, 1/2, 1` the ordinary gaps alternate with
  magnitude `1/2`;
* `recGrid_denom`: the weights of `eq:fixed` on this grid are `7, 5, 3`;
* `records_lower`: every realization of these reversals with margin `1/2`, in any
  pseudometric space, needs label half range at least `15/2`;
* `records_half_range`, `records_optimal`: the four records have half range exactly `15/2`;
* `records_nearest`, `records_band`: `ρ_{q₁} = 8`, `ρ_{q₂} = 9`, and `q₁` is strictly easier
  for every `L > 15/2`.
-/
namespace VCC.Free
noncomputable section
open Finset Budget VCC VCC.Realization VCC.Example VCC.NearLine

/-- The reciprocal grid `1/4, 1/3, 1/2, 1` of the bounds `L = 4, 3, 2, 1`. -/
def recGrid (i : ℕ) : ℝ := 1 / (4 - i)

theorem recGrid_values : recGrid 0 = 1/4 ∧ recGrid 1 = 1/3 ∧ recGrid 2 = 1/2 ∧ recGrid 3 = 1 := by
  norm_num [recGrid]

theorem recGrid_strict : ∀ i ≤ 2, recGrid i < recGrid (i+1) := by
  intro i hi
  interval_cases i <;> norm_num [recGrid]

theorem recGrid_pos : ∀ i ≤ 3, 0 < recGrid i ∧ recGrid i ≤ 1 := by
  intro i hi
  interval_cases i <;> norm_num [recGrid]

theorem recGrid_denom :
    weight recGrid 0 = 7 ∧ weight recGrid 1 = 5 ∧ weight recGrid 2 = 3 ∧ denom recGrid 2 = 15 := by
  refine ⟨by norm_num [weight, recGrid], by norm_num [weight, recGrid],
    by norm_num [weight, recGrid], ?_⟩
  simp only [denom, sum_range_succ, sum_range_zero]
  norm_num [weight, recGrid]

/-- The labels are compatible at every `L ≥ 1`. -/
theorem records_compatible {L : ℝ} (hL : 1 ≤ L) (i j : Fin 4) :
    labels i ≤ labels j + L * dist (sites i) (sites j) := by
  have h := compatible i j
  change labels i ≤ labels j + 1 * dist (sites i) (sites j) at h
  nlinarith only [h, hL, dist_nonneg (x := sites i) (y := sites j)]

theorem records_radius (t : ℝ) (p : Plane) :
    (exactData sites labels t).radius p = rad data p (max t 0)⁻¹ := rfl

/-- The ordinary gaps `r_L(q₁) - r_L(q₂)` at `L = 4, 3, 2, 1` are `-1/2, 1/2, -1/2, 1/2`. -/
theorem records_gaps : ∀ j ≤ 3, (exactData sites labels (recGrid j)).radius P -
    (exactData sites labels (recGrid j)).radius Q = (-1:ℝ)^(j+1) / 2 := by
  obtain ⟨a, b, c, d, e, f, g, k⟩ := four_values
  intro j hj
  rw [records_radius, records_radius]
  interval_cases j <;> norm_num [recGrid] <;> simp only [a, b, c, d, e, f, g, k] <;> norm_num

theorem records_changes : changes (fun j => (-1:ℝ)^(j+1) / 2) 2 := by
  intro i hi
  interval_cases i <;> norm_num

/-- Every realization of the four alternating gaps with margin `1/2` on the reciprocal grid,
in any pseudometric space, needs label half range `H ≥ (7 + 5 + 3) / 2 = 15/2`. -/
theorem records_lower {X I : Type*} [PseudoMetricSpace X] [Fintype I] [Nonempty I]
    {d : ℕ → ℝ} {H : ℝ} (x : I → X) (y : I → ℝ) (q : Fin 2 → X)
    (hy : ∀ a b, y b - y a ≤ 2 * H)
    (hgap : ∀ j ≤ 3, (exactData x y (recGrid j)).radius (q 0) -
      (exactData x y (recGrid j)).radius (q 1) = d j)
    (hd : changes d 2) (hγ : ∀ j ≤ 3, 1/2 ≤ |d j|) : 15/2 ≤ H := by
  have h := margin_lower recGrid_strict (fun i hi => (recGrid_pos i hi).1) x y q hy hgap hd hγ
  rw [recGrid_denom.2.2.2] at h
  linarith only [h]

theorem records_labels (i : Fin 4) : -3 ≤ labels i ∧ labels i ≤ 12 := by
  fin_cases i <;> norm_num [labels]

/-- The observed labels have half range `(12 - (-3)) / 2 = 15/2`. -/
theorem records_half_range :
    (univ.sup' univ_nonempty labels - univ.inf' univ_nonempty labels) / 2 = 15/2 := by
  have hs : univ.sup' univ_nonempty labels = 12 :=
    le_antisymm (sup'_le _ _ fun i _ => (records_labels i).2)
      (le_trans (by norm_num [labels]) (le_sup' labels (mem_univ 1)))
  have hi : univ.inf' univ_nonempty labels = -3 :=
    le_antisymm (le_trans (inf'_le labels (mem_univ ⟨3, by decide⟩)) (by norm_num [labels]))
      (le_inf' _ _ fun i _ => (records_labels i).1)
  rw [hs, hi]
  norm_num

/-- The four records realize the reversals with margin `1/2` at the universal optimum
`H = 15/2` of this grid. -/
theorem records_optimal :
    (∀ a b, labels b - labels a ≤ 2 * (15/2 : ℝ)) ∧
    (∀ j ≤ 3, ∀ a b, labels a ≤ labels b + (max (recGrid j) 0)⁻¹ * dist (sites a) (sites b)) ∧
    changes (fun j => (-1:ℝ)^(j+1) / 2) 2 ∧
    (∀ j ≤ 3, 1/2 ≤ |(-1:ℝ)^(j+1) / 2|) ∧
    ∀ H : ℝ, 15/2 ≤ H ∨ ¬ ∀ a b, labels b - labels a ≤ 2 * H := by
  refine ⟨fun a b => ?_, fun j hj a b => ?_, records_changes, fun j _ => ?_, fun H => ?_⟩
  · linarith only [(records_labels a).1, (records_labels b).2]
  · apply records_compatible
    rw [max_eq_left (recGrid_pos j hj).1.le, ← one_div, le_div_iff₀ (recGrid_pos j hj).1, one_mul]
    exact (recGrid_pos j hj).2
  · rw [abs_div, abs_pow, abs_neg, abs_one, one_pow]
    norm_num
  · by_cases h : 15/2 ≤ H
    · exact Or.inl h
    · right
      intro hy
      have := hy ⟨3, by decide⟩ 1
      norm_num [labels] at this
      linarith only [this, h]

theorem dist_sites_P : dist (sites 0) P = 8 ∧ dist (sites 1) P = 12 ∧
    25 ≤ dist (sites ⟨2, by decide⟩) P ∧ dist (sites ⟨3, by decide⟩) P = 34 := by
  have e8 : Real.sqrt 64 = 8 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have e12 : Real.sqrt 144 = 12 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have e34 : Real.sqrt 1156 = 34 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have h : (25 : ℝ) ≤ Real.sqrt 706 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [sites, P, plane_dist, e8, e12, e34]
  exact h

theorem dist_sites_Q : dist (sites 0) Q = 33 ∧ dist (sites 1) Q = 13 ∧
    dist (sites ⟨2, by decide⟩) Q = 9 ∧ dist (sites ⟨3, by decide⟩) Q = 9 := by
  have e33 : Real.sqrt 1089 = 33 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have e13 : Real.sqrt 169 = 13 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have e9 : Real.sqrt 81 = 9 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [sites, Q, plane_dist, e33, e13, e9]

/-- `ρ_{q₁} = 8` and `ρ_{q₂} = 9`. -/
theorem records_nearest : IsNearest sites P 8 ∧ IsNearest sites Q 9 := by
  obtain ⟨p0, p1, p2, p3⟩ := dist_sites_P
  obtain ⟨q0, q1, q2, q3⟩ := dist_sites_Q
  refine ⟨⟨fun a => ?_, 0, p0⟩, ⟨fun a => ?_, ⟨2, by decide⟩, q2⟩⟩
  · fin_cases a
    · exact p0.ge
    · simp only [Fin.mk_one]; rw [p1]; norm_num
    · exact le_trans (by norm_num) p2
    · exact le_trans (by norm_num) p3.ge
  · fin_cases a
    · exact le_trans (by norm_num) q0.ge
    · simp only [Fin.mk_one]; rw [q1]; norm_num
    · exact q2.ge
    · exact q3.ge

/-- `cor:band` for this example: `q₁` is strictly easier for every `L > 15/2`. -/
theorem records_band {L : ℝ} (hL : 15/2 < L) : rad data P L < rad data Q L := by
  have h0 : 0 ≤ L := by linarith only [hL]
  let D : Panel (Fin 4) Plane := ⟨sites, labels, labels, L, h0⟩
  have eP : rad data P L = D.radius P := rfl
  have eQ : rad data Q L = D.radius Q := rfl
  rw [eP, eQ]
  obtain ⟨p0, _, _, _⟩ := dist_sites_P
  have hgap : D.L * dist (D.x 0) P < D.L * 9 - 15/2 := by
    show L * dist (sites 0) P < L * 9 - 15/2
    rw [p0]
    linarith only [hL]
  exact Panel.easier_of_closer D (9/2) (15/2) 9
    (fun i => by have := (records_labels i).1; show _ ≤ labels i; linarith only [this])
    (fun i => by have := (records_labels i).2; show labels i ≤ _; linarith only [this])
    Q P records_nearest.2.1 0 rfl hgap

/-- The four records give three strict reversals at `L = 4, 3, 2, 1`. -/
theorem records_three_reversals : ∀ j < 3,
    ((exactData sites labels (recGrid j)).radius P - (exactData sites labels (recGrid j)).radius Q) *
    ((exactData sites labels (recGrid (j+1))).radius P -
      (exactData sites labels (recGrid (j+1))).radius Q) < 0 := by
  intro j hj
  rw [records_gaps j (by omega), records_gaps (j+1) (by omega)]
  interval_cases j <;> norm_num

/-! ### The worked extremizer of Section `sec:example` -/

/-- The grid `t = (1/8, 1/4, 1/2, 1)` of the bounds `L = 8, 4, 2, 1`. -/
def workGrid (i : ℕ) : ℝ := 1 / 2 ^ (3 - i)

theorem workGrid_strict : ∀ i ≤ 2, workGrid i < workGrid (i+1) := by
  intro i hi
  interval_cases i <;> norm_num [workGrid]

theorem workGrid_pos : ∀ i ≤ 3, 0 < workGrid i ∧ workGrid i ≤ 1 := by
  intro i hi
  interval_cases i <;> norm_num [workGrid]

/-- Each term of the denominator of `eq:fixed` equals three, so `γ_*(t, 1) = 1/9`. -/
theorem worked_weights : (∀ i ≤ 2, weight workGrid i = 3) ∧ denom workGrid 2 = 9 ∧
    gammaStar workGrid 2 1 = 1/9 := by
  have hw : ∀ i ≤ 2, weight workGrid i = 3 := by
    intro i hi
    interval_cases i <;> norm_num [weight, workGrid]
  have hd : denom workGrid 2 = 9 := by
    simp only [denom, sum_range_succ, sum_range_zero, hw 0 (by norm_num), hw 1 (by norm_num),
      hw 2 (by norm_num)]
    norm_num
  exact ⟨hw, hd, by rw [gammaStar, hd]⟩

/-- The optimal gaps `D = (1/9, -1/9, 1/9, -1/9)` have slope differences `(-1/3, 1/3, -1/3)`,
total variation `4/3`, endpoint terms `2/3` and cost exactly `H = 1`. -/
theorem worked_slopes :
    let v := slope workGrid (raw workGrid (fun j => (-1:ℝ)^j * (1/9)))
    v 0 = -1/3 ∧ v 1 = 1/3 ∧ v 2 = -1/3 ∧
    ∑ i ∈ range 2, |v (i+1) - v i| = 4/3 ∧ |v 0| + |v 2| = 2/3 ∧
    cost (slopes workGrid (two (raw workGrid (fun j => (-1:ℝ)^j * (1/9))))) 2 = 1 := by
  intro v
  have h0 : v 0 = -1/3 := by norm_num [v, slope, raw, workGrid]
  have h1 : v 1 = 1/3 := by norm_num [v, slope, raw, workGrid]
  have h2 : v 2 = -1/3 := by norm_num [v, slope, raw, workGrid]
  have hs : ∑ i ∈ range 2, |v (i+1) - v i| = 4/3 := by
    simp only [sum_range_succ, sum_range_zero, h0, h1, h2]
    norm_num [abs_of_pos, abs_of_neg]
  refine ⟨h0, h1, h2, hs, by rw [h0, h2]; norm_num [abs_of_neg], ?_⟩
  have hc := alternating_cost workGrid_strict (fun i hi => (workGrid_pos i hi).1)
    (by norm_num : (0:ℝ) < 1/9)
  rw [hc, worked_weights.2.1]
  norm_num

/-- Three reversals of margin `1/9` are realized with labels in `[-1, 1]`. -/
theorem worked_attained :
    ∃ (x : Index 1 2 → Plane) (q : Fin 2 → Plane),
      (∀ i, |x i 0| ≤ 1) ∧
      (∀ i ≤ 3, (exactData x (fun a => x a 0) (workGrid i)).Fits (fun z => z 0)) ∧
      ∀ j ≤ 3, (exactData x (fun a => x a 0) (workGrid j)).radius (q 0) -
        (exactData x (fun a => x a 0) (workGrid j)).radius (q 1) = (-1:ℝ)^j * (1/9) := by
  obtain ⟨x, q, hx, _, hf, _, hg⟩ := margin_attained workGrid_strict workGrid_pos one_pos
  rw [worked_weights.2.2] at hg
  exact ⟨x, q, hx, hf, hg⟩

/-- Any strictly larger common margin requires a wider range of labels: with half range at most
one, in any pseudometric space, alternating gaps of magnitude at least `γ` force `γ ≤ 1/9`. -/
theorem worked_optimal {X I : Type*} [PseudoMetricSpace X] [Fintype I] [Nonempty I]
    {d : ℕ → ℝ} {γ : ℝ} (x : I → X) (y : I → ℝ) (q : Fin 2 → X)
    (hy : ∀ a b, y b - y a ≤ 2 * 1)
    (hgap : ∀ j ≤ 3, (exactData x y (workGrid j)).radius (q 0) -
      (exactData x y (workGrid j)).radius (q 1) = d j)
    (hd : changes d 2) (hγ : ∀ j ≤ 3, γ ≤ |d j|) : γ ≤ 1/9 := by
  have h := margin_lower workGrid_strict (fun i hi => (workGrid_pos i hi).1) x y q hy hgap hd hγ
  rw [worked_weights.2.1] at h
  linarith only [h]

end
end VCC.Free
