import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Combinatorics.SimpleGraph.Coloring
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Circular approximation of a uniform gap

Proposition `prop:circular` of the appendix. On a finite simple graph `G` with at least one
edge, labels `y` of half range at most one (`RangeTwo`) approximate the uniform half
difference `δ` on all edges with error
`E_G(δ) = min_{H(y) ≤ 1} max_{ij ∈ E} |½ |y_i - y_j| - δ|` (`gapApprox`).
The circular chromatic number `χ_c` (`circChrom`) is the least circumference `r` of a circle
`AddCircle r` on which the vertices can be placed so that adjacent vertices are at circular
distance at least one.

* `gap_attained`: the minimum defining `E_G(δ)` is attained (compactness);
* `circular`: for `0 < δ ≤ 1/2`, `E_G(δ) = δ (1 - 2/χ_c)`, and `χ_c ≥ 2` is attained;
* `circular_one`: if `G` is `(k+1)`-colorable but not `k`-colorable, `E_G(1) = 1 - 1/k`.
-/
namespace VCC.Free
noncomputable section
open Finset Set

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- Labels with half range at most one. -/
def RangeTwo (y : V → ℝ) : Prop := ∀ i j, y i - y j ≤ 2

/-- Every edge request `½ |y_i - y_j| = δ` holds up to `ε`. -/
def Within (δ ε : ℝ) (y : V → ℝ) : Prop := ∀ i j, G.Adj i j → |(1/2) * |y i - y j| - δ| ≤ ε

/-- `E_G(δ)`, the best simultaneous error for the uniform target gap `δ`. -/
def gapApprox (δ : ℝ) : ℝ := sInf {ε | ∃ y, RangeTwo y ∧ Within G δ ε y}

/-- A placement on the circle of circumference `r` with adjacent vertices at circular
distance at least one. -/
def CircPlace (r : ℝ) : Prop := ∃ φ : V → AddCircle r, ∀ i j, G.Adj i j → 1 ≤ ‖φ i - φ j‖

/-- The circular chromatic number `χ_c`. -/
def circChrom : ℝ := sInf {r | 0 < r ∧ CircPlace G r}

omit [Fintype V] in
theorem circ_norm_le {r : ℝ} (hr : 0 < r) (x : ℝ) (z : ℤ) :
    ‖(x : AddCircle r)‖ ≤ |x - z * r| := by
  rw [AddCircle.norm_eq' r hr]
  have h := round_le (r⁻¹ * x) z
  have e : |x - z * r| = r * |r⁻¹ * x - z| := by
    rw [← abs_of_pos hr, ← abs_mul, abs_of_pos hr, mul_sub, mul_inv_cancel_left₀ hr.ne']
    ring_nf
  rw [e]
  exact mul_le_mul_of_nonneg_left h hr.le

omit [Fintype V] in
theorem circ_norm_ge {r x a : ℝ} (hr : 0 < r) (h1 : a ≤ |x|) (h2 : |x| ≤ r - a) :
    a ≤ ‖(x : AddCircle r)‖ := by
  rw [AddCircle.norm_eq]
  rcases eq_or_ne (round (r⁻¹ * x)) 0 with hn | hn
  · rw [hn]
    simpa using h1
  · have h1' : (1:ℝ) ≤ |(round (r⁻¹ * x) : ℝ)| := by
      have := Int.one_le_abs hn
      exact_mod_cast this
    have h := abs_sub_abs_le_abs_sub ((round (r⁻¹ * x) : ℝ) * r) x
    rw [abs_sub_comm, abs_mul, abs_of_pos hr] at h
    nlinarith only [h, h1', hr, h2]

omit [Fintype V] in
/-- From labels with error `ε < δ` to a circular placement of circumference `2δ / (δ - ε)`. -/
theorem to_circle {δ ε : ℝ} (hδ : 0 < δ) (hε : ε < δ) {y : V → ℝ} (hy : Within G δ ε y) :
    CircPlace G (2 * δ / (δ - ε)) := by
  have hs : 0 < δ - ε := sub_pos.mpr hε
  set s := 1 / (δ - ε) with hsdef
  have hspos : 0 < s := one_div_pos.mpr hs
  have hr : 2 * δ / (δ - ε) = 2 * δ * s := by rw [hsdef]; ring
  refine ⟨fun i => ((s * y i / 2 : ℝ) : AddCircle (2 * δ / (δ - ε))), fun i j hij => ?_⟩
  rw [← AddCircle.coe_sub]
  have hw := abs_le.mp (hy i j hij)
  have hx : |s * y i / 2 - s * y j / 2| = s * ((1/2) * |y i - y j|) := by
    rw [show s * y i / 2 - s * y j / 2 = s * ((1/2) * (y i - y j)) by ring, abs_mul,
      abs_of_pos hspos, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  have hsd : s * (δ - ε) = 1 := by rw [hsdef]; field_simp
  apply circ_norm_ge (div_pos (by linarith only [hδ]) hs)
  · rw [hx]
    nlinarith only [hw.1, hspos, hsd]
  · rw [hx, hr]
    nlinarith only [hw.2, hspos, hsd]

omit [Fintype V] in
/-- From a circular placement of circumference `r` to labels with error `δ (1 - 2/r)`. -/
theorem from_circle {δ r : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hr : 0 < r) (hc : CircPlace G r) :
    ∃ y, RangeTwo y ∧ Within G δ (δ * (1 - 2 / r)) y := by
  obtain ⟨φ, hφ⟩ := hc
  haveI : Fact (0 < r) := ⟨hr⟩
  let w : V → ℝ := fun i => (AddCircle.equivIco r 0 (φ i) : ℝ)
  have hw (i : V) : w i ∈ Ico (0:ℝ) (0 + r) := (AddCircle.equivIco r 0 (φ i)).2
  have hcoe (i : V) : ((w i : ℝ) : AddCircle r) = φ i :=
    (AddCircle.equivIco r 0).symm_apply_apply (φ i)
  refine ⟨fun i => 4 * δ / r * w i, fun i j => ?_, fun i j hij => ?_⟩
  · have hi := hw i
    have hj := hw j
    simp only [zero_add, Set.mem_Ico] at hi hj
    have hk : 0 < 4 * δ / r := by positivity
    have : 4 * δ / r * w i - 4 * δ / r * w j ≤ 4 * δ / r * r := by
      rw [← mul_sub]
      exact mul_le_mul_of_nonneg_left (by linarith only [hi, hj]) hk.le
    rw [div_mul_cancel₀ _ hr.ne'] at this
    linarith only [this, hδ']
  · have h1 := hφ i j hij
    rw [← hcoe i, ← hcoe j, ← AddCircle.coe_sub] at h1
    have hi := hw i
    have hj := hw j
    simp only [zero_add, Set.mem_Ico] at hi hj
    set x := w i - w j with hxdef
    have a0 := circ_norm_le hr x 0
    have a1 := circ_norm_le hr x 1
    have a2 := circ_norm_le hr x (-1)
    simp only [Int.cast_zero, zero_mul, sub_zero, Int.cast_one, one_mul, Int.cast_neg,
      neg_mul, sub_neg_eq_add] at a0 a1 a2
    have hlo : 1 ≤ |x| := h1.trans a0
    have hhi : |x| ≤ r - 1 := by
      rcases le_total 0 x with hx | hx
      · rw [abs_of_nonneg hx]
        have : |x - r| = r - x := by rw [abs_of_nonpos (by linarith only [hi, hj, hxdef])]; ring
        linarith only [h1, a1, this]
      · rw [abs_of_nonpos hx]
        have : |x + r| = x + r := abs_of_nonneg (by linarith only [hi, hj, hxdef])
        linarith only [h1, a2, this]
    have hd : (1/2) * |4 * δ / r * w i - 4 * δ / r * w j| = 2 * δ / r * |x| := by
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : 0 < 4 * δ / r)]
      ring
    rw [hd, abs_le]
    have hk : 0 < 2 * δ / r := by positivity
    have e : δ * (1 - 2 / r) = δ - 2 * δ / r := by ring
    rw [e]
    constructor
    · have := mul_le_mul_of_nonneg_left hlo hk.le
      rw [mul_one] at this
      linarith only [this]
    · have := mul_le_mul_of_nonneg_left hhi hk.le
      rw [mul_sub, mul_one, div_mul_cancel₀ _ hr.ne'] at this
      linarith only [this]

omit [Fintype V] in
theorem circ_two {r : ℝ} (hr : 0 < r) (hE : ∃ i j, G.Adj i j) (hc : CircPlace G r) : 2 ≤ r := by
  obtain ⟨φ, hφ⟩ := hc
  obtain ⟨i, j, hij⟩ := hE
  have h := (hφ i j hij).trans (AddCircle.norm_le_half_period r hr.ne')
  rw [abs_of_pos hr] at h
  linarith only [h]

/-- Some circular placement exists: list the vertices on a circle of circumference `2|V|`. -/
theorem circ_exists (hE : ∃ i j, G.Adj i j) : ∃ r, 0 < r ∧ CircPlace G r := by
  obtain ⟨i₀, _, _⟩ := hE
  have hn : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨i₀⟩
  let e := Fintype.equivFin V
  set n : ℝ := (Fintype.card V : ℝ) with hndef
  have hnpos : (1:ℝ) ≤ n := by rw [hndef]; exact_mod_cast hn
  refine ⟨2 * n, by positivity, fun i => (((e i : ℕ) : ℝ) : AddCircle (2 * n)), fun i j hij => ?_⟩
  rw [← AddCircle.coe_sub]
  have hne : (e i : ℕ) ≠ e j := fun h => hij.ne (e.injective (Fin.ext h))
  have hi : ((e i : ℕ) : ℝ) ≤ n - 1 := by
    have := (e i).2
    have : ((e i : ℕ) : ℝ) + 1 ≤ n := by rw [hndef]; exact_mod_cast this
    linarith
  have hj : ((e j : ℕ) : ℝ) ≤ n - 1 := by
    have := (e j).2
    have : ((e j : ℕ) : ℝ) + 1 ≤ n := by rw [hndef]; exact_mod_cast this
    linarith
  have hi0 : (0:ℝ) ≤ ((e i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hj0 : (0:ℝ) ≤ ((e j : ℕ) : ℝ) := Nat.cast_nonneg _
  apply circ_norm_ge (by positivity)
  · rcases lt_or_gt_of_ne hne with h | h
    · have : ((e i : ℕ) : ℝ) + 1 ≤ (e j : ℕ) := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]
      linarith
    · have : ((e j : ℕ) : ℝ) + 1 ≤ (e i : ℕ) := by exact_mod_cast h
      rw [abs_of_pos (by linarith)]
      linarith
  · rw [abs_le]
    constructor <;> linarith

/-- The minimum defining `E_G(δ)` is attained. -/
theorem gap_attained (hE : ∃ i j, G.Adj i j) (δ : ℝ) :
    IsLeast {ε | ∃ y, RangeTwo y ∧ Within G δ ε y} (gapApprox G δ) := by
  classical
  let P := (Finset.univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2)
  obtain ⟨i₀, j₀, h₀⟩ := hE
  have hP : P.Nonempty := ⟨(i₀, j₀), by simp [P, h₀]⟩
  haveI : Nonempty V := ⟨i₀⟩
  let F : (V → ℝ) → ℝ := fun y => P.sup' hP (fun p => |(1/2) * |y p.1 - y p.2| - δ|)
  have hF : Continuous F :=
    Continuous.finset_sup'_apply hP fun p _ => by fun_prop
  let K : Set (V → ℝ) := Set.pi Set.univ (fun _ => Icc (-1) 1)
  have hK : IsCompact K := isCompact_univ_pi fun _ => isCompact_Icc
  have hKne : K.Nonempty := ⟨0, fun i _ => by simp⟩
  obtain ⟨y₀, hy₀, hmin⟩ := hK.exists_isMinOn hKne hF.continuousOn
  have hwithin (y : V → ℝ) : Within G δ (F y) y := fun i j hij =>
    le_sup' (fun p : V × V => |(1/2) * |y p.1 - y p.2| - δ|) (by simp [P, hij] : (i, j) ∈ P)
  have hleast : IsLeast {ε | ∃ y, RangeTwo y ∧ Within G δ ε y} (F y₀) := by
    refine ⟨⟨y₀, fun i j => ?_, hwithin y₀⟩, ?_⟩
    · have hi := hy₀ i (Set.mem_univ _)
      have hj := hy₀ j (Set.mem_univ _)
      simp only [Set.mem_Icc] at hi hj
      linarith only [hi.2, hj.1]
    · rintro ε ⟨y, hy, hw⟩
      let c := (univ.sup' univ_nonempty y + univ.inf' univ_nonempty y) / 2
      let y' := fun i => y i - c
      have hy' : y' ∈ K := by
        intro i _
        obtain ⟨a, _, ha⟩ := exists_mem_eq_sup' (univ_nonempty (α := V)) y
        obtain ⟨b, _, hb⟩ := exists_mem_eq_inf' (univ_nonempty (α := V)) y
        have h1 := le_sup' y (mem_univ i)
        have h2 := inf'_le y (mem_univ i)
        have h3 := hy a b
        simp only [Set.mem_Icc, y', c]
        rw [ha] at h1 ⊢
        rw [hb] at h2 ⊢
        constructor <;> linarith only [h1, h2, h3]
      apply (hmin hy').trans
      apply sup'_le
      intro p hp
      have hadj : G.Adj p.1 p.2 := (Finset.mem_filter.mp hp).2
      have := hw p.1 p.2 hadj
      simp only [y', sub_sub_sub_cancel_right]
      exact this
  have he : gapApprox G δ = F y₀ := hleast.csInf_eq
  rw [he]
  exact hleast

/-- `prop:circular`: for `0 < δ ≤ 1/2`, `E_G(δ) = δ (1 - 2 / χ_c(G))`. The circular chromatic
number is at least two and is attained. -/
theorem circular (hE : ∃ i j, G.Adj i j) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1/2) :
    gapApprox G δ = δ * (1 - 2 / circChrom G) ∧ CircPlace G (circChrom G) ∧ 2 ≤ circChrom G := by
  have hl := gap_attained G hE δ
  set E := gapApprox G δ with hEdef
  obtain ⟨y₀, -, hy₀⟩ := hl.1
  have bound (r : ℝ) (hr : 0 < r) (hc : CircPlace G r) : E ≤ δ * (1 - 2 / r) := by
    obtain ⟨y, hy, hw⟩ := from_circle G hδ hδ' hr hc
    exact hl.2 ⟨y, hy, hw⟩
  obtain ⟨r₁, hr₁, hc₁⟩ := circ_exists G hE
  have hElt : E < δ := by
    have := bound r₁ hr₁ hc₁
    have h2 : 0 < 2 / r₁ := by positivity
    nlinarith only [this, h2, hδ]
  have hs : 0 < δ - E := sub_pos.mpr hElt
  set rs := 2 * δ / (δ - E) with hrs
  have hrspos : 0 < rs := div_pos (by linarith only [hδ]) hs
  have hcs : CircPlace G rs := to_circle G hδ hElt hy₀
  have hleast : IsLeast {r | 0 < r ∧ CircPlace G r} rs := by
    refine ⟨⟨hrspos, hcs⟩, ?_⟩
    rintro r ⟨hr, hc⟩
    have hb := bound r hr hc
    rw [hrs, div_le_iff₀ hs]
    have e : δ * (1 - 2 / r) = δ - 2 * δ / r := by ring
    rw [e] at hb
    have : 2 * δ / r ≤ δ - E := by linarith only [hb]
    rw [div_le_iff₀ hr] at this
    linarith only [this]
  have hchi : circChrom G = rs := hleast.csInf_eq
  refine ⟨?_, hchi ▸ hcs, hchi ▸ circ_two G hrspos hE hcs⟩
  rw [hchi, hrs]
  field_simp
  ring

/-- `prop:circular` at `δ = 1`: if `G` is `(k+1)`-colorable but not `k`-colorable, then
`E_G(1) = 1 - 1/k`. -/
theorem circular_one {k : ℕ} (hk : 1 ≤ k) (hc : G.Colorable (k+1)) (hn : ¬ G.Colorable k) :
    gapApprox G 1 = 1 - 1 / k := by
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk
  have hE : ∃ i j, G.Adj i j := by
    by_contra h
    push_neg at h
    exact hn ⟨SimpleGraph.Coloring.mk (fun _ => ⟨0, hk⟩) fun hij => absurd hij (h _ _)⟩
  have hl := gap_attained G hE 1
  apply le_antisymm
  · obtain ⟨C⟩ := hc
    apply csInf_le hl.bddBelow
    refine ⟨fun i => 2 * ((C i : ℕ) : ℝ) / k, fun i j => ?_, fun i j hij => ?_⟩
    · have hi : ((C i : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ (C i).2
      have hj : (0:ℝ) ≤ ((C j : ℕ) : ℝ) := Nat.cast_nonneg _
      rw [← sub_div, div_le_iff₀ hkpos]
      linarith only [hi, hj]
    · have hne : (C i : ℕ) ≠ C j := fun h => C.valid hij (Fin.ext h)
      have hi : ((C i : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ (C i).2
      have hj : ((C j : ℕ) : ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ (C j).2
      have hi0 : (0:ℝ) ≤ ((C i : ℕ) : ℝ) := Nat.cast_nonneg _
      have hj0 : (0:ℝ) ≤ ((C j : ℕ) : ℝ) := Nat.cast_nonneg _
      have hd : 1 ≤ |((C i : ℕ) : ℝ) - ((C j : ℕ) : ℝ)| := by
        rcases lt_or_gt_of_ne hne with h | h
        · have : ((C i : ℕ) : ℝ) + 1 ≤ (C j : ℕ) := by exact_mod_cast h
          rw [abs_of_neg (by linarith)]
          linarith
        · have : ((C j : ℕ) : ℝ) + 1 ≤ (C i : ℕ) := by exact_mod_cast h
          rw [abs_of_pos (by linarith)]
          linarith
      have hd' : |((C i : ℕ) : ℝ) - ((C j : ℕ) : ℝ)| ≤ k := by
        rw [abs_le]
        constructor <;> linarith
      have e : (1/2) * |2 * ((C i : ℕ) : ℝ) / k - 2 * ((C j : ℕ) : ℝ) / k| =
          |((C i : ℕ) : ℝ) - ((C j : ℕ) : ℝ)| / k := by
        rw [← sub_div, abs_div, abs_of_pos hkpos, ← mul_sub, abs_mul]
        norm_num
        ring
      rw [e, abs_le]
      have h1 : 1 / (k:ℝ) ≤ |((C i : ℕ) : ℝ) - ((C j : ℕ) : ℝ)| / k :=
        div_le_div_of_nonneg_right hd hkpos.le
      have h2 : |((C i : ℕ) : ℝ) - ((C j : ℕ) : ℝ)| / k ≤ 1 := by
        rw [div_le_one hkpos]
        exact hd'
      constructor <;> linarith
  · apply le_csInf ⟨_, hl.1⟩
    rintro ε ⟨y, hy, hw⟩
    by_contra hlt
    push_neg at hlt
    set g := 2 * (1 - ε) with hg
    have hgk : 2 / g < k := by
      have : 1 / (k:ℝ) < 1 - ε := by linarith only [hlt]
      rw [div_lt_iff₀ hkpos] at this
      have hgpos : 0 < g := by
        have : 0 < 1 / (k:ℝ) := by positivity
        rw [hg]
        linarith
      rw [div_lt_iff₀ hgpos, hg]
      linarith
    have hgpos : 0 < g := by
      have : 0 < 1 / (k:ℝ) := by positivity
      rw [hg]
      linarith
    obtain ⟨i₀, _, _⟩ := hE
    haveI : Nonempty V := ⟨i₀⟩
    set m := univ.inf' univ_nonempty y with hm
    have hsep (i j : V) (hij : G.Adj i j) : g ≤ |y i - y j| := by
      have h := abs_le.mp (hw i j hij)
      rw [hg]
      linarith only [h.1]
    have hrange (i : V) : 0 ≤ y i - m ∧ y i - m ≤ 2 := by
      obtain ⟨b, _, hb⟩ := exists_mem_eq_inf' (univ_nonempty (α := V)) y
      have h1 := inf'_le y (mem_univ i)
      have := hy i b
      rw [← hm] at h1
      rw [← hm] at hb
      constructor <;> linarith
    apply hn
    refine ⟨SimpleGraph.Coloring.mk (fun i => ⟨⌊(y i - m) / g⌋₊, ?_⟩) ?_⟩
    · have h0 : 0 ≤ (y i - m) / g := div_nonneg (hrange i).1 hgpos.le
      have h1 : (y i - m) / g ≤ 2 / g := div_le_div_of_nonneg_right (hrange i).2 hgpos.le
      have := (Nat.floor_le h0).trans (h1.trans hgk.le)
      have hlt : ((⌊(y i - m) / g⌋₊ : ℕ) : ℝ) < k := lt_of_le_of_lt (Nat.floor_le h0)
        (lt_of_le_of_lt h1 hgk)
      exact_mod_cast hlt
    · intro i j hij heq
      have heq' : ⌊(y i - m) / g⌋₊ = ⌊(y j - m) / g⌋₊ := congrArg Fin.val heq
      have hi0 : 0 ≤ (y i - m) / g := div_nonneg (hrange i).1 hgpos.le
      have hj0 : 0 ≤ (y j - m) / g := div_nonneg (hrange j).1 hgpos.le
      have a1 := Nat.floor_le hi0
      have a2 := Nat.lt_floor_add_one ((y i - m) / g)
      have b1 := Nat.floor_le hj0
      have b2 := Nat.lt_floor_add_one ((y j - m) / g)
      rw [heq'] at a1 a2
      have hlt : |(y i - m) / g - (y j - m) / g| < 1 := by
        rw [abs_lt]
        constructor <;> linarith
      rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos hgpos, div_lt_one hgpos] at hlt
      exact absurd (hsep i j hij) (not_le.mpr hlt)

/-- `prop:circular` at `δ = 1` with the chromatic number: `E_G(1) = 1 - 1/(χ(G) - 1)`. -/
theorem circular_one_chrom {k : ℕ} (hk : 1 ≤ k) (h : G.chromaticNumber = ((k+1 : ℕ) : ℕ∞)) :
    gapApprox G 1 = 1 - 1 / k := by
  apply circular_one G hk
  · exact SimpleGraph.chromaticNumber_le_iff_colorable.mp h.le
  · intro hc
    have h1 := hc.chromaticNumber_le
    rw [h] at h1
    have : k + 1 ≤ k := by exact_mod_cast h1
    omega

end
end VCC.Free
