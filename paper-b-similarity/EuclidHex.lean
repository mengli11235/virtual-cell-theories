import EuclidPlane

/-!
# Plane-width of graphs that are not three-colorable

A finite planar set of diameter at most `D` lies in a regular hexagon of width `D` (Pál's
universal cover, proved here for finite sets by the intermediate value theorem). Three half-open
`120°` sectors about the center of the hexagon, cut through the midpoints of alternate sides,
split the set into three parts in which all squared distances are smaller than `3 D² / 4`.
For `D = 2 / √3` all distances inside a part are smaller than one, so a placement of a graph of
diameter at most `2 / √3` with adjacent vertices at least one apart gives a proper
three-coloring. This discharges the plane-width bound of Kamiński, Medvedev and Milanič used in
`planar_gap`, `integer_planar_gap` and `gap_iff`.
-/

namespace VCC.Euclid
noncomputable section
open Finset Set Metric Real
open VCC.Realization
set_option linter.unusedSectionVars false

section Hexagon

/-! ### Elementary trigonometry of the three directions -/

/-- The coordinate of a point of the plane along the direction of angle `θ`. -/
def proj (θ : ℝ) (p : Plane) : ℝ := p 0 * Real.cos θ + p 1 * Real.sin θ

theorem cos_two_thirds : Real.cos (2 * π / 3) = -1 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  norm_num

theorem sin_two_thirds : Real.sin (2 * π / 3) = √3 / 2 := by
  rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]

theorem proj_add_pi (θ : ℝ) (p : Plane) : proj (θ + π) p = -proj θ p := by
  simp only [proj, Real.cos_add_pi, Real.sin_add_pi]
  ring

theorem proj_add_two_pi (θ : ℝ) (p : Plane) : proj (θ + 2 * π) p = proj θ p := by
  simp only [proj, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- The middle direction is the sum of the two outer ones: `u₁ = u₀ + u₂`. -/
theorem proj_third (θ : ℝ) (p : Plane) :
    proj (θ + π / 3) p = proj θ p + proj (θ + 2 * π / 3) p := by
  simp only [proj, Real.cos_add, Real.sin_add, Real.cos_pi_div_three, Real.sin_pi_div_three,
    cos_two_thirds, sin_two_thirds]
  ring

theorem proj_sub_le (θ : ℝ) (p q : Plane) : proj θ p - proj θ q ≤ dist p q := by
  have key : (proj θ p - proj θ q) ^ 2 +
      ((p 0 - q 0) * Real.sin θ - (p 1 - q 1) * Real.cos θ) ^ 2 =
      ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by
    simp only [proj]
    ring
  rw [Real.cos_sq_add_sin_sq, mul_one, ← Lens.d2] at key
  have h2 : (proj θ p - proj θ q) ^ 2 ≤ dist p q ^ 2 := by
    nlinarith [sq_nonneg ((p 0 - q 0) * Real.sin θ - (p 1 - q 1) * Real.cos θ)]
  nlinarith [dist_nonneg (x := p) (y := q)]

/-- Squared distances in the coordinates along `u₀` and `u₂`, at `120°` from each other. -/
theorem dist_sq_proj (θ : ℝ) (p q : Plane) :
    dist p q ^ 2 = 4 / 3 * ((proj θ p - proj θ q) ^ 2 +
      (proj θ p - proj θ q) * (proj (θ + 2 * π / 3) p - proj (θ + 2 * π / 3) q) +
      (proj (θ + 2 * π / 3) p - proj (θ + 2 * π / 3) q) ^ 2) := by
  rw [Lens.d2]
  simp only [proj, Real.cos_add, Real.sin_add, cos_two_thirds, sin_two_thirds]
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcs := Real.cos_sq_add_sin_sq θ
  linear_combination (-((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2)) * hcs +
    (-((-(p 0 - q 0) * Real.sin θ + (p 1 - q 1) * Real.cos θ) ^ 2 / 3)) * h3

/-! ### The hexagon cover -/

variable {I : Type*} [Fintype I] [Nonempty I]

/-- Support function of a finite planar set. -/
def hsup (z : I → Plane) (θ : ℝ) : ℝ := univ.sup' univ_nonempty fun i => proj θ (z i)

theorem proj_le_hsup (z : I → Plane) (θ : ℝ) (i : I) : proj θ (z i) ≤ hsup z θ :=
  le_sup' (fun i => proj θ (z i)) (Finset.mem_univ i)

theorem hsup_congr (z : I → Plane) {a b : ℝ} (h : a = b) : hsup z a = hsup z b := by rw [h]

theorem hsup_continuous (z : I → Plane) : Continuous (hsup z) := by
  unfold hsup
  exact Continuous.finset_sup'_apply _ fun i _ => by unfold proj; fun_prop

theorem hsup_add_two_pi (z : I → Plane) (θ : ℝ) : hsup z (θ + 2 * π) = hsup z θ := by
  unfold hsup
  simp only [proj_add_two_pi]

/-- The width in every direction is at most the diameter. -/
theorem hsup_pair (z : I → Plane) {D : ℝ} (hD : ∀ i j, dist (z i) (z j) ≤ D) (φ : ℝ) :
    hsup z φ + hsup z (φ + π) ≤ D := by
  obtain ⟨i, -, hi⟩ := exists_mem_eq_sup' univ_nonempty (fun i => proj φ (z i))
  obtain ⟨j, -, hj⟩ := exists_mem_eq_sup' univ_nonempty (fun i => proj (φ + π) (z i))
  unfold hsup
  rw [hi, hj, proj_add_pi]
  linarith [proj_sub_le φ (z i) (z j), hD i j]

/-- Sum of the support function over three directions `120°` apart. -/
def hexF (z : I → Plane) (θ : ℝ) : ℝ :=
  hsup z θ + hsup z (θ + 2 * π / 3) + hsup z (θ + 4 * π / 3)

theorem hexF_periodic (z : I → Plane) (θ : ℝ) : hexF z (θ + 2 * π / 3) = hexF z θ := by
  unfold hexF
  rw [hsup_congr z (show θ + 2 * π / 3 + 2 * π / 3 = θ + 4 * π / 3 by ring),
    hsup_congr z (show θ + 2 * π / 3 + 4 * π / 3 = θ + 2 * π by ring), hsup_add_two_pi]
  ring

/-- Intermediate value step: some orientation balances the two alternating triples of
support values. -/
theorem exists_balanced (z : I → Plane) : ∃ θ, hexF z θ = hexF z (θ + π / 3) := by
  let g : ℝ → ℝ := fun θ => hexF z θ - hexF z (θ + π / 3)
  have hc := hsup_continuous z
  have hg : Continuous g := by
    unfold g hexF
    fun_prop
  have hper : g (π / 3) = -g 0 := by
    simp only [g]
    rw [show π / 3 + π / 3 = 0 + 2 * π / 3 by ring, hexF_periodic, zero_add]
    ring
  have h0 : (0 : ℝ) ≤ π / 3 := by positivity
  rcases le_total (g 0) 0 with hn | hp
  · obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc h0 hg.continuousOn
      (show (0 : ℝ) ∈ Icc (g 0) (g (π / 3)) from ⟨hn, by rw [hper]; linarith⟩)
    exact ⟨θ, by simp only [g] at hθ; linarith⟩
  · obtain ⟨θ, -, hθ⟩ := intermediate_value_Icc' h0 hg.continuousOn
      (show (0 : ℝ) ∈ Icc (g (π / 3)) (g 0) from ⟨by rw [hper]; linarith, hp⟩)
    exact ⟨θ, by simp only [g] at hθ; linarith⟩

theorem interval_split {α0 β0 α1 β1 α2 β2 : ℝ} (h0 : α0 ≤ β0) (h2 : α2 ≤ β2)
    (h02 : α0 + α2 ≤ β1) (h1 : α1 ≤ β0 + β2) (h11 : α1 ≤ β1) :
    ∃ s0 s2 : ℝ, α0 ≤ s0 ∧ s0 ≤ β0 ∧ α2 ≤ s2 ∧ s2 ≤ β2 ∧ α1 ≤ s0 + s2 ∧ s0 + s2 ≤ β1 := by
  set t := max (α0 + α2) α1
  have ht1 : t ≤ β1 := max_le h02 h11
  have ht2 : t ≤ β0 + β2 := max_le (by linarith) h1
  have hta : α0 + α2 ≤ t := le_max_left _ _
  have htb : α1 ≤ t := le_max_right _ _
  have hs : max α0 (t - β2) ≤ t - α2 := max_le (by linarith) (by linarith)
  refine ⟨max α0 (t - β2), t - max α0 (t - β2), le_max_left _ _, max_le h0 (by linarith),
    by linarith, by linarith [le_max_right α0 (t - β2)], by linarith, by linarith⟩

/-- **Pál's hexagon for finite sets.** A finite planar set of diameter at most `D` lies in a
regular hexagon of width `D`: in the coordinates along `u₀ = e(θ)`, `u₂ = e(θ + 2π/3)` and
`u₁ = u₀ + u₂`, after subtracting the center, all three coordinates lie in `[-D/2, D/2]`. -/
theorem hexagon_cover (z : I → Plane) {D : ℝ} (hD : ∀ i j, dist (z i) (z j) ≤ D) :
    ∃ θ s0 s2 : ℝ, ∀ i, |proj θ (z i) - s0| ≤ D / 2 ∧
      |proj (θ + 2 * π / 3) (z i) - s2| ≤ D / 2 ∧
      |proj θ (z i) - s0 + (proj (θ + 2 * π / 3) (z i) - s2)| ≤ D / 2 := by
  obtain ⟨θ, hθ⟩ := exists_balanced z
  have p0 := hsup_pair z hD θ
  have p1 := hsup_pair z hD (θ + π / 3)
  have p2 := hsup_pair z hD (θ + 2 * π / 3)
  have e1 : hexF z θ = hsup z θ + hsup z (θ + 2 * π / 3) + hsup z (θ + π / 3 + π) := by
    unfold hexF
    rw [hsup_congr z (show θ + 4 * π / 3 = θ + π / 3 + π by ring)]
  have e2 : hexF z (θ + π / 3) =
      hsup z (θ + π / 3) + hsup z (θ + π) + hsup z (θ + 2 * π / 3 + π) := by
    unfold hexF
    rw [hsup_congr z (show θ + π / 3 + 2 * π / 3 = θ + π by ring),
      hsup_congr z (show θ + π / 3 + 4 * π / 3 = θ + 2 * π / 3 + π by ring)]
  obtain ⟨s0, s2, a0, b0, a2, b2, a1, b1⟩ := interval_split
    (α0 := hsup z θ - D / 2) (β0 := D / 2 - hsup z (θ + π))
    (α1 := hsup z (θ + π / 3) - D / 2) (β1 := D / 2 - hsup z (θ + π / 3 + π))
    (α2 := hsup z (θ + 2 * π / 3) - D / 2) (β2 := D / 2 - hsup z (θ + 2 * π / 3 + π))
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  refine ⟨θ, s0, s2, fun i => ?_⟩
  have hA := proj_le_hsup z θ i
  have hA' := proj_le_hsup z (θ + π) i
  have hC := proj_le_hsup z (θ + 2 * π / 3) i
  have hC' := proj_le_hsup z (θ + 2 * π / 3 + π) i
  have hB := proj_le_hsup z (θ + π / 3) i
  have hB' := proj_le_hsup z (θ + π / 3 + π) i
  rw [proj_add_pi] at hA' hC' hB'
  rw [proj_third] at hB hB'
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩⟩

end Hexagon

section Sectors

/-! ### Three half-open sectors of the unit hexagon -/

/-- The hexagon `|x|, |y|, |x + y| ≤ 1` in the coordinates along `u₀` and `u₂`. -/
def Hex (x y : ℝ) : Prop := -1 ≤ x ∧ x ≤ 1 ∧ -1 ≤ y ∧ y ≤ 1 ∧ -1 ≤ x + y ∧ x + y ≤ 1

/-- The quadratic form of squared distance, up to the factor `4/3`. -/
def Qf (x y : ℝ) : ℝ := x ^ 2 + x * y + y ^ 2

/-- The half-open sector from the ray through the midpoint along `u₀` (included) to the ray
along `u₂` (excluded), together with the center. -/
def Sect (x y : ℝ) : Prop := (0 < 2 * x + y ∧ 0 ≤ x + 2 * y) ∨ (x = 0 ∧ y = 0)

theorem key_ineq {δ e : ℝ} (f1 : e < 3 - δ) (f2 : e ≤ 3 + δ) (f3 : -e < 3 + δ) (f4 : -e ≤ 3 - δ)
    (g1 : -1 ≤ δ) (g2 : δ ≤ 1) : 3 * δ ^ 2 + e ^ 2 < 9 := by
  rcases le_or_lt 0 e with he | he <;> rcases le_or_lt 0 δ with hd | hd
  · nlinarith [mul_pos (show 0 < 3 - δ - e by linarith) (show 0 < 3 - δ + e by linarith),
      mul_nonneg hd (show 0 ≤ 6 - 4 * δ by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ 3 + δ - e by linarith) (show 0 ≤ 3 + δ + e by linarith),
      mul_pos (show 0 < -δ by linarith) (show 0 < 6 + 4 * δ by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ 3 - δ + e by linarith) (show 0 ≤ 3 - δ - e by linarith),
      mul_nonneg hd (show 0 ≤ 6 - 4 * δ by linarith),
      mul_pos (show 0 < -e by linarith) (show 0 < 3 - δ by linarith)]
  · nlinarith [mul_pos (show 0 < 3 + δ + e by linarith) (show 0 < 3 + δ - e by linarith),
      mul_pos (show 0 < -δ by linarith) (show 0 < 6 + 4 * δ by linarith)]

/-- Inside one open-closed sector of the hexagon all squared distances are below `9/4`; the
value `9/4` is reached only by the two midpoints on the bounding rays, and one of them is
excluded. -/
theorem sector_pair {x y x' y' : ℝ} (hp : Hex x y) (hq : Hex x' y')
    (a : 0 < 2 * x + y) (b : 0 ≤ x + 2 * y) (a' : 0 < 2 * x' + y') (b' : 0 ≤ x' + 2 * y') :
    Qf (x - x') (y - y') < 9 / 4 := by
  obtain ⟨-, h1, -, h2, -, h3⟩ := hp
  obtain ⟨-, h1', -, h2', -, h3'⟩ := hq
  have k := key_ineq (δ := (x + y) - (x' + y')) (e := (x - y) - (x' - y'))
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  unfold Qf
  nlinarith [k]

theorem hex_Qf_le {x y : ℝ} (hp : Hex x y) : Qf x y ≤ 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hp
  unfold Qf
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
  · nlinarith [mul_nonneg hx hy]
  · nlinarith [mul_nonneg hx (show 0 ≤ -y by linarith)]
  · nlinarith [mul_nonneg (show 0 ≤ -x by linarith) hy]
  · nlinarith [mul_nonneg (show 0 ≤ -x by linarith) (show 0 ≤ -y by linarith)]

theorem sect_bound {x y x' y' : ℝ} (hp : Hex x y) (hq : Hex x' y') (sp : Sect x y)
    (sq : Sect x' y') : Qf (x - x') (y - y') < 9 / 4 := by
  rcases sp with ⟨a, b⟩ | ⟨rfl, rfl⟩ <;> rcases sq with ⟨a', b'⟩ | ⟨rfl, rfl⟩
  · exact sector_pair hp hq a b a' b'
  · have := hex_Qf_le hp
    simp only [sub_zero]
    linarith
  · have := hex_Qf_le hq
    have e : Qf (0 - x') (0 - y') = Qf x' y' := by unfold Qf; ring
    rw [e]
    linarith
  · unfold Qf
    norm_num

/-- Rotation by `120°` in hexagon coordinates. -/
theorem hex_rot {x y : ℝ} (h : Hex x y) : Hex (-(x + y)) x := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨by linarith, by linarith, h1, h2, by linarith, by linarith⟩

theorem Qf_rot (x y x' y' : ℝ) :
    Qf (-(x + y) - -(x' + y')) (x - x') = Qf (x - x') (y - y') := by
  unfold Qf
  ring

/-- The three rotated sectors cover the hexagon. -/
theorem sect_cover {x y : ℝ} (h1 : ¬ Sect x y) (h2 : ¬ Sect (-(x + y)) x) :
    Sect (-(-(x + y) + x)) (-(x + y)) := by
  unfold Sect at h1 h2 ⊢
  push_neg at h1 h2
  obtain ⟨h1a, h1b⟩ := h1
  obtain ⟨h2a, -⟩ := h2
  left
  by_cases ha : 2 * x + y ≤ 0
  · refine ⟨?_, by linarith⟩
    by_contra hb
    push_neg at hb
    by_cases hc : 0 < 2 * -(x + y) + x
    · have := h2a hc
      linarith
    · have hx : x = 0 := by linarith
      have hy : y = 0 := by linarith
      exact h1b hx hy
  · push_neg at ha
    have hb := h1a ha
    by_cases hc : 0 < 2 * -(x + y) + x
    · have := h2a hc
      linarith
    · linarith

open Classical in
/-- The color of a point of the hexagon: the rotated sector containing it. -/
def col (x y : ℝ) : Fin 3 :=
  if Sect x y then 0 else if Sect (-(x + y)) x then 1 else 2

theorem col_zero {x y : ℝ} (h : col x y = 0) : Sect x y := by
  unfold col at h
  split_ifs at h with h1 h2
  · exact h1
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem col_one {x y : ℝ} (h : col x y = 1) : Sect (-(x + y)) x := by
  unfold col at h
  split_ifs at h with h1 h2
  · exact absurd h (by decide)
  · exact h2
  · exact absurd h (by decide)

theorem col_two {x y : ℝ} (h : col x y = 2) : Sect (-(-(x + y) + x)) (-(x + y)) := by
  unfold col at h
  split_ifs at h with h1 h2
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact sect_cover h1 h2

/-- Two points of the unit hexagon with the same color have `Qf` of their difference below
`9/4`. -/
theorem col_bound {x y x' y' : ℝ} (hp : Hex x y) (hq : Hex x' y') (h : col x y = col x' y') :
    Qf (x - x') (y - y') < 9 / 4 := by
  have hc : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
  rcases hc (col x y) with e | e | e
  · exact sect_bound hp hq (col_zero e) (col_zero (h ▸ e))
  · have := sect_bound (hex_rot hp) (hex_rot hq) (col_one e) (col_one (h ▸ e))
    rwa [Qf_rot] at this
  · have := sect_bound (hex_rot (hex_rot hp)) (hex_rot (hex_rot hq)) (col_two e)
      (col_two (h ▸ e))
    rwa [Qf_rot, Qf_rot] at this

end Sectors

section Partition
variable {I : Type*} [Fintype I]

/-- **Three parts of small diameter.** A finite planar set of diameter at most `D > 0` splits
into three parts in which every squared distance is smaller than `3 D² / 4`. -/
theorem three_parts (z : I → Plane) {D : ℝ} (hD0 : 0 < D) (hD : ∀ i j, dist (z i) (z j) ≤ D) :
    ∃ c : I → Fin 3, ∀ i j, c i = c j → dist (z i) (z j) ^ 2 < 3 * D ^ 2 / 4 := by
  rcases isEmpty_or_nonempty I with hI | hI
  · exact ⟨fun i => hI.elim i, fun i => hI.elim i⟩
  obtain ⟨θ, s0, s2, hcov⟩ := hexagon_cover z hD
  set r := D / 2 with hr
  have hr0 : 0 < r := by positivity
  let x : I → ℝ := fun i => (proj θ (z i) - s0) / r
  let y : I → ℝ := fun i => (proj (θ + 2 * π / 3) (z i) - s2) / r
  have hx : ∀ i, proj θ (z i) - s0 = r * x i := fun i => by
    simp only [x]
    field_simp
  have hy : ∀ i, proj (θ + 2 * π / 3) (z i) - s2 = r * y i := fun i => by
    simp only [y]
    field_simp
  have hhex : ∀ i, Hex (x i) (y i) := by
    intro i
    obtain ⟨c1, c2, c3⟩ := hcov i
    rw [hx] at c1 c3
    rw [hy] at c2 c3
    rw [← mul_add] at c3
    rw [abs_mul, abs_of_pos hr0] at c1 c2 c3
    have d1 := abs_le.mp ((mul_le_iff_le_one_right hr0).mp c1)
    have d2 := abs_le.mp ((mul_le_iff_le_one_right hr0).mp c2)
    have d3 := abs_le.mp ((mul_le_iff_le_one_right hr0).mp c3)
    exact ⟨d1.1, d1.2, d2.1, d2.2, d3.1, d3.2⟩
  refine ⟨fun i => col (x i) (y i), fun i j hij => ?_⟩
  have hq := col_bound (hhex i) (hhex j) hij
  have hd := dist_sq_proj θ (z i) (z j)
  have e1 : proj θ (z i) - proj θ (z j) = r * (x i - x j) := by
    rw [mul_sub, ← hx, ← hx]
    ring
  have e2 : proj (θ + 2 * π / 3) (z i) - proj (θ + 2 * π / 3) (z j) = r * (y i - y j) := by
    rw [mul_sub, ← hy, ← hy]
    ring
  rw [e1, e2] at hd
  have e3 : dist (z i) (z j) ^ 2 = 4 / 3 * r ^ 2 * Qf (x i - x j) (y i - y j) := by
    rw [hd]
    unfold Qf
    ring
  rw [e3, hr]
  have hr2 : 0 < (D / 2) ^ 2 := by positivity
  nlinarith [mul_lt_mul_of_pos_left hq hr2]

/-- For `D = 2 / √3` the parts have all distances smaller than one. -/
theorem three_parts_unit (z : I → Plane) (hD : ∀ i j, dist (z i) (z j) ≤ 2 / √3) :
    ∃ c : I → Fin 3, ∀ i j, c i = c j → dist (z i) (z j) < 1 := by
  obtain ⟨c, hc⟩ := three_parts z (D := 2 / √3) (by positivity) hD
  have h3 : 3 * (2 / √3) ^ 2 / 4 = 1 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨c, fun i j hij => ?_⟩
  have := hc i j hij
  rw [h3] at this
  nlinarith [dist_nonneg (x := z i) (y := z j)]

end Partition

section Planar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {I G : Type*} [Fintype I] [DecidableEq I]
open DesignRisk

/-- A graph with a planar placement of diameter at most `2 / √3` and adjacent vertices at least
one apart is properly three-colorable. -/
theorem colorable_of_placement {a b : G → I} (hp : Placement Plane a b (2 / √3)) :
    Colorable3 a b := by
  obtain ⟨z, hz, hadj⟩ := hp
  obtain ⟨c, hc⟩ := three_parts_unit z hz
  exact ⟨c, fun g he => absurd (hc _ _ he) (not_lt.mpr (hadj g))⟩

/-- **The plane-width bound of Kamiński, Medvedev and Milanič**, now proved: a graph that is not
three-colorable has plane-width larger than `2 / √3`. -/
theorem width_gt_of_not_colorable {a b : G → I} (hab : ∀ g, a g ≠ b g) :
    ¬ Colorable3 a b → 2 / √3 < width Plane a b := by
  intro hn
  rcases isEmpty_or_nonempty G with hG | hG
  · exact absurd ⟨fun _ => 0, fun g => hG.elim g⟩ hn
  by_contra hle
  push_neg at hle
  obtain ⟨z, hz, hadj⟩ := (width_least (F := Plane) (by rw [finrank_plane]; norm_num) hab).1
  exact hn (colorable_of_placement ⟨z, fun i j => (hz i j).trans hle, hadj⟩)

/-- Plane-width one characterizes three-colorable graphs. -/
theorem width_eq_one_iff [Nonempty G] {a b : G → I} (hab : ∀ g, a g ≠ b g) :
    width Plane a b = 1 ↔ Colorable3 a b := by
  refine ⟨fun h => ?_, width_colorable hab⟩
  by_contra hn
  have := width_gt_of_not_colorable hab hn
  rw [h] at this
  linarith [one_lt_two_div_sqrt_three]

/-- **Corollary `cor:planar`, value part, without external hypotheses.** For responses in the
plane and `L = 1`, the optimum is `120` for three-colorable graphs and strictly exceeds
`120 + 1 / 4` otherwise. -/
theorem planar_gap_proved [Fintype G] [Nonempty G] (D : Layout E I G) (a b : G → I)
    (he : ∀ g, D.e g = {a g, b g}) (hab : ∀ g, a g ≠ b g) :
    (Colorable3 a b →
      IsLeast ((fun y => edgeMax D y 1) '' {y : I → Plane | ∀ i j, dist (y i) (y j) ≤ 2}) 120) ∧
    (¬ Colorable3 a b → ∃ v,
      IsLeast ((fun y => edgeMax D y 1) '' {y : I → Plane | ∀ i j, dist (y i) (y j) ≤ 2}) v ∧
      120 + 1 / 4 < v) :=
  planar_gap D a b he hab (width_gt_of_not_colorable hab)

/-- Corollary `cor:planar` on the integer construction, without external hypotheses. -/
theorem integer_planar_gap_proved [Fintype G] [Nonempty G] (a b : G → I)
    (hab : ∀ g, a g ≠ b g) :
    (Colorable3 a b → IsLeast ((fun y => univ.sup' univ_nonempty fun g =>
        minimaxSq IntegerSites.site y 1 (IntegerSites.query {a g, b g})) ''
        {y : I → Plane | ∀ i j, dist (y i) (y j) ≤ 2}) 120) ∧
    (¬ Colorable3 a b → ∃ v, IsLeast ((fun y => univ.sup' univ_nonempty fun g =>
        minimaxSq IntegerSites.site y 1 (IntegerSites.query {a g, b g})) ''
        {y : I → Plane | ∀ i j, dist (y i) (y j) ≤ 2}) v ∧ 120 + 1 / 4 < v) :=
  integer_planar_gap a b hab (width_gt_of_not_colorable hab)

/-- **Corollary `cor:planar`, the decision problem, without external hypotheses.** On the
integer sites with responses in the plane and `L = 1`, the common squared gap `-1` relative to
the singleton reference is feasible exactly for three-colorable graphs. -/
theorem gap_iff_proved (a b : G → I) (hab : ∀ g, a g ≠ b g) (i₀ : I) :
    (∃ y : I → Plane, (∀ i j, dist (y i) (y j) ≤ 2) ∧
      ∀ g, minimaxSq IntegerSites.site y 1 (IntegerSites.query {a g, b g}) -
        minimaxSq IntegerSites.site y 1 (IntegerSites.query {i₀}) = -1) ↔ Colorable3 a b :=
  gap_iff a b hab (width_gt_of_not_colorable hab) i₀

end Planar

end
end VCC.Euclid
