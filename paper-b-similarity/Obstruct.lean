import Colour
import Coordinates
import PlaneTransfer

/-! Proposition `prop:obstruct`: critical request systems on fixed training sites.
Odd cycles for scalar labels, odd wheels for planar labels. -/
namespace VCC.Appx
noncomputable section
open Finset DesignRisk VCC.Realization

/-! ### Odd cycles -/

theorem fin_succ_val {k : ℕ} (i : Fin (2*k+1)) :
    ((i+1 : Fin (2*k+1)) : ℕ) = if (i : ℕ) = 2*k then 0 else (i : ℕ) + 1 := by
  rw [Fin.val_add_one]
  by_cases h : i = Fin.last (2*k)
  · rw [if_pos h, if_pos (by rw [h]; rfl)]
  · rw [if_neg h, if_neg (show ¬ ((i:ℕ) = 2*k) from fun e => h (Fin.ext (by simpa using e)))]

/-- An odd cycle has no proper two-colouring. -/
theorem odd_cycle {k : ℕ} (c : Fin (2*k+1) → Bool) (h : ∀ i, c (i+1) ≠ c i) : False := by
  have step (m : ℕ) (hm : m < 2*k+1) :
      c ⟨m,hm⟩ = (c 0 != decide (m % 2 = 1)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have hm' : m < 2*k+1 := by omega
      have e : (⟨m+1,hm⟩ : Fin (2*k+1)) = ⟨m,hm'⟩ + 1 := by
        apply Fin.ext
        rw [fin_succ_val, if_neg (by simp; omega)]
      have hc := h ⟨m,hm'⟩
      rw [← e, ih hm'] at hc
      have hp : (m+1) % 2 = 1 ↔ ¬ (m % 2 = 1) := by omega
      revert hc
      cases c ⟨m+1,hm⟩ <;> cases c 0 <;> by_cases q : m % 2 = 1 <;> simp [q, hp]
  have hl := h ⟨2*k, by omega⟩
  have e : (⟨2*k, by omega⟩ + 1 : Fin (2*k+1)) = 0 := by
    apply Fin.ext
    rw [fin_succ_val, if_pos rfl]
    rfl
  rw [e, step (2*k) (by omega)] at hl
  have : 2*k % 2 = 0 := by omega
  simp [this] at hl

/-- Position along the path left after deleting the edge `{j, j+1}`. -/
def pos {k : ℕ} (j v : Fin (2*k+1)) : ℕ :=
  if (j : ℕ) < v then (v : ℕ) - j - 1 else (v : ℕ) + 2*k - j

theorem pos_succ {k : ℕ} {i j : Fin (2*k+1)} (h : i ≠ j) : pos j (i+1) = pos j i + 1 := by
  have hv : (i : ℕ) ≠ j := fun e => h (Fin.ext e)
  have hi := i.is_lt
  have hj := j.is_lt
  unfold pos
  rw [fin_succ_val]
  split_ifs <;> omega

theorem pos_parity {k : ℕ} {i j : Fin (2*k+1)} (h : i ≠ j) :
    (pos j (i+1) % 2 = 0) ↔ ¬ (pos j i % 2 = 0) := by
  rw [pos_succ h]
  omega

/-! ### Scalar labels -/

theorem pair_gap {X I G : Type*} [PseudoMetricSpace X] [DecidableEq I] (D : Layout X I G) (y : I → ℝ)
    {g : G} {a b : I} (he : D.e g = {a,b}) : D.gap y g = |y a - y b| := by
  have ha : a ∈ D.e g := by rw [he]; simp
  have hb : b ∈ D.e g := by rw [he]; simp
  apply le_antisymm
  · obtain ⟨u,hu,v,hv,e⟩ := D.witnesses y g
    rw [he, mem_insert, mem_singleton] at hu hv
    rw [e]
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
    · simp
    · rw [abs_sub_comm]
      exact le_abs_self _
    · exact le_abs_self _
    · simp
  · exact abs_sub_le_iff.mpr ⟨D.gap_ge y hb ha, D.gap_ge y ha hb⟩

section Cycle
variable {X : Type*} [PseudoMetricSpace X] {k : ℕ}
  (D : Layout X (Fin (2*k+1)) (Option (Fin (2*k+1))))
  (he : ∀ i, D.e (some i) = {i, i+1}) {r : Fin (2*k+1)} (hr : D.e none = {r})
include he hr

theorem cycle_gap {y : Fin (2*k+1) → ℝ} (hy : RangeOne y) (i : Fin (2*k+1)) :
    D.rad y (some i) - D.rad y none = -|y i - y (i+1)| / 2 := by
  rw [D.radius_formula hy, pair_gap D y (he i), D.reference hy hr]
  ring

/-- Every proper subset of the cycle requests is exactly feasible on the same sites. -/
theorem cycle_subsets (F : Finset (Fin (2*k+1))) (hF : F ≠ univ) :
    ∃ y, RangeOne y ∧ ∀ i ∈ F, D.rad y (some i) - D.rad y none = -1 := by
  obtain ⟨j,hj⟩ : ∃ j, j ∉ F := by
    by_contra h
    push_neg at h
    exact hF (eq_univ_of_forall h)
  let y : Fin (2*k+1) → ℝ := fun v => if pos j v % 2 = 0 then 1 else -1
  have hy : RangeOne y := fun v => by
    unfold y
    split_ifs <;> norm_num
  refine ⟨y, hy, fun i hi => ?_⟩
  have hij : i ≠ j := fun e => hj (e ▸ hi)
  rw [cycle_gap D he hr hy i]
  have hp := pos_parity hij
  unfold y
  by_cases q : pos j i % 2 = 0
  · rw [if_pos q, if_neg (fun k => (hp.mp k) q)]
    norm_num
  · rw [if_neg q, if_pos (hp.mpr q)]
    norm_num

/-- The full odd cycle fails by at least `1/2` for every allowed labeling. -/
theorem cycle_fails {y : Fin (2*k+1) → ℝ} (hy : RangeOne y) :
    ∃ i, 1/2 ≤ |(D.rad y (some i) - D.rad y none) - (-1)| := by
  by_contra hn
  push_neg at hn
  apply odd_cycle (fun v => decide (0 ≤ y v))
  intro i hc
  have h := hn i
  rw [cycle_gap D he hr hy i] at h
  have hl : 1 < |y i - y (i+1)| := by
    have := (abs_lt.mp h).2
    linarith
  simp only [decide_eq_decide] at hc
  have := (hy i)
  have := (hy (i+1))
  rcases le_or_lt 0 (y i) with p|p
  · have q := hc.mpr p
    have : |y i - y (i+1)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  · have q : y (i+1) < 0 := lt_of_not_le (fun k => not_le.mpr p (hc.mp k))
    have : |y i - y (i+1)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith

end Cycle

/-- The cycle requests on `2k+1` vertices together with a singleton reference. -/
def cycleEdges (k : ℕ) : Option (Fin (2*k+1)) → Finset (Fin (2*k+1))
  | none => {0}
  | some i => {i, i+1}

theorem cycle_card (k : ℕ) (g : Option (Fin (2*k+1))) :
    1 ≤ (cycleEdges k g).card ∧ (cycleEdges k g).card ≤ 3 := by
  cases g with
  | none => simp [cycleEdges]
  | some i =>
    simp only [cycleEdges]
    exact ⟨card_pos.mpr (insert_nonempty _ _), (card_insert_le _ _).trans (by simp)⟩

/-- Proposition `prop:obstruct`, scalar part, on the integer sites of Lemma `lem:sites`
with `L = H = 1`: for every `k` there are `2k+1` edge requests of gap `-1` against a
singleton reference such that every proper subset is exactly feasible, while every allowed
labeling misses some request of the full system by at least `1/2`. -/
theorem obstruct_scalar (k : ℕ) :
    let D := IntegerSites.model (cycleEdges k) (cycle_card k)
    (∀ F : Finset (Fin (2*k+1)), F ≠ univ →
      ∃ y, RangeOne y ∧ ∀ i ∈ F, D.rad y (some i) - D.rad y none = -1) ∧
    (∀ y, RangeOne y → ∃ i, 1/2 ≤ |(D.rad y (some i) - D.rad y none) - (-1)|) := by
  intro D
  have he (i : Fin (2*k+1)) : D.e (some i) = {i, i+1} := rfl
  have hr : D.e none = {0} := rfl
  exact ⟨fun F hF => cycle_subsets D he hr F hF, fun y hy => cycle_fails D he hr hy⟩

/-! ### Planar labels: odd wheels -/

open Real in
/-- Angles of an odd cycle of directions: all pairwise angles at most `arccos (1/3)` and all
consecutive angles at least `arccos (5/8)` is impossible. -/
theorem odd_angles {k : ℕ} (φ : Fin (2*k+1) → ℝ) (hb : ∀ i, |φ i| < π/2)
    (hall : ∀ i j, 1/3 ≤ cos (φ i - φ j)) (hcon : ∀ i, cos (φ i - φ (i+1)) ≤ 5/8) :
    False := by
  obtain ⟨a,_,ha⟩ := exists_mem_eq_inf' univ_nonempty φ
  obtain ⟨b,_,hb'⟩ := exists_mem_eq_sup' univ_nonempty φ
  set lo := univ.inf' univ_nonempty φ
  set hi := univ.sup' univ_nonempty φ
  have hlo (i : Fin (2*k+1)) : lo ≤ φ i := inf'_le _ (mem_univ i)
  have hhi (i : Fin (2*k+1)) : φ i ≤ hi := le_sup' φ (mem_univ i)
  set δ := (hi - lo)/2 with hδ
  have d0 : 0 ≤ δ := by linarith [hlo a, hhi a]
  have dpi : δ < π/2 := by
    have := abs_lt.mp (hb a)
    have := abs_lt.mp (hb b)
    rw [hδ, ha, hb']
    linarith
  have c2 : 1/3 ≤ cos (2*δ) := by
    have h := hall b a
    rwa [← hb', ← ha, show hi - lo = 2*δ by rw [hδ]; ring] at h
  rw [cos_two_mul] at c2
  have cpos : 0 ≤ cos δ := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], dpi.le⟩
  have cbig : 5/8 < cos δ := by nlinarith
  apply odd_cycle (fun i => decide (φ i ≤ (lo+hi)/2))
  intro i hc
  simp only [decide_eq_decide] at hc
  have close : |φ i - φ (i+1)| ≤ δ := by
    rw [abs_le]
    by_cases p : φ i ≤ (lo+hi)/2
    · have q := hc.mpr p
      constructor <;> linarith [hlo i, hlo (i+1)]
    · have q : ¬ φ (i+1) ≤ (lo+hi)/2 := fun k => p (hc.mp k)
      push_neg at p q
      constructor <;> linarith [hhi i, hhi (i+1)]
  have hcos : cos δ ≤ cos (φ i - φ (i+1)) := by
    rw [← cos_abs (φ i - φ (i+1))]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) close
  linarith [hcon i]

open Complex ComplexConjugate Real in
/-- Rim points at squared distance in `[3,4]` from the hub, pairwise within `2`, cannot have
all consecutive squared distances at least `3` along an odd cycle. -/
theorem wheel_core {k : ℕ} (z : Fin (2*k+1) → ℂ) (hn : ∀ i, 3 ≤ normSq (z i))
    (hn4 : ∀ i, normSq (z i) ≤ 4) (hd : ∀ i j, normSq (z i - z j) ≤ 4)
    (hc : ∀ i, 3 ≤ normSq (z i - z (i+1))) : False := by
  let dot := fun i j => (z i).re * (z j).re + (z i).im * (z j).im
  have nsub (i j : Fin (2*k+1)) :
      normSq (z i - z j) = normSq (z i) + normSq (z j) - 2 * dot i j := by
    simp only [normSq_apply, sub_re, sub_im, dot]
    ring
  have nz (i : Fin (2*k+1)) : z i ≠ 0 := fun e => by
    have := hn i
    rw [e, map_zero] at this
    norm_num at this
  have sq (i : Fin (2*k+1)) : ‖z i‖ ^ 2 = normSq (z i) := Complex.sq_norm (z i)
  have npos (i : Fin (2*k+1)) : 0 < ‖z i‖ := norm_pos_iff.mpr (nz i)
  let w := fun i => z i * conj (z 0)
  have wz (i : Fin (2*k+1)) : w i ≠ 0 := mul_ne_zero (nz i) ((map_ne_zero _).mpr (nz 0))
  have wn (i : Fin (2*k+1)) : ‖w i‖ = ‖z i‖ * ‖z 0‖ := by
    simp only [w, Complex.norm_mul, Complex.norm_conj]
  have dpos (i j : Fin (2*k+1)) : 1 ≤ dot i j := by
    have := hd i j
    rw [nsub] at this
    linarith [hn i, hn j]
  have hb (i : Fin (2*k+1)) : |arg (w i)| < π/2 := by
    apply abs_arg_lt_pi_div_two_iff.mpr
    left
    have e : (w i).re = dot 0 i := by
      simp only [w, mul_re, conj_re, conj_im, dot]
      ring
    rw [e]
    linarith [dpos 0 i]
  have hcos (i j : Fin (2*k+1)) :
      Real.cos (arg (w i) - arg (w j)) = dot i j / (‖z i‖ * ‖z j‖) := by
    rw [Real.cos_sub, cos_arg (wz i), cos_arg (wz j), sin_arg, sin_arg, wn, wn]
    have e : (w i).re * (w j).re + (w i).im * (w j).im = ‖z 0‖ ^ 2 * dot i j := by
      rw [sq 0]
      simp only [w, mul_re, mul_im, conj_re, conj_im, normSq_apply, dot]
      ring
    have h0 := npos 0
    have hi := npos i
    have hj := npos j
    field_simp
    rw [e]
    ring
  apply odd_angles (fun i => arg (w i)) hb
  · intro i j
    rw [hcos]
    have a1 := npos i
    have b1 := npos j
    have da := hd i j
    rw [nsub, ← sq, ← sq] at da
    have h3 := hn i
    have h4 := hn j
    rw [← sq] at h3 h4
    rw [le_div_iff₀ (mul_pos a1 b1)]
    set a := ‖z i‖
    set b := ‖z j‖
    have e1 : 0 ≤ (a - b)^2 := sq_nonneg _
    have e2 : (a - b)^2 = a^2 - 2*(a*b) + b^2 := by ring
    generalize dot i j = D at da ⊢
    linarith
  · intro i
    rw [hcos]
    have a1 := npos i
    have b1 := npos (i+1)
    have da := hc i
    rw [nsub, ← sq, ← sq] at da
    have h3 := hn i
    have h4 := hn (i+1)
    have h5 := hn4 i
    have h6 := hn4 (i+1)
    rw [← sq] at h3 h4 h5 h6
    rw [div_le_iff₀ (mul_pos a1 b1)]
    set a := ‖z i‖
    set b := ‖z (i+1)‖
    have u1 : a ≤ 2 := by nlinarith
    have u2 : b ≤ 2 := by nlinarith
    have l1 : 1/2 ≤ a := by nlinarith
    have l2 : 1/2 ≤ b := by nlinarith
    have p1 := mul_nonneg (sub_nonneg.mpr u1) (sub_nonneg.mpr u2)
    have p2 := mul_nonneg (sub_nonneg.mpr u1) (by linarith : (0:ℝ) ≤ 2*a - 1)
    have p3 := mul_nonneg (sub_nonneg.mpr u2) (by linarith : (0:ℝ) ≤ 2*b - 1)
    have q1 : (2 - a) * (2 - b) = 4 - 2*a - 2*b + a*b := by ring
    have q2 : (2 - a) * (2*a - 1) = 5*a - 2*a^2 - 2 := by ring
    have q3 : (2 - b) * (2*b - 1) = 5*b - 2*b^2 - 2 := by ring
    generalize dot i (i+1) = D at da ⊢
    linarith

/-- Planar version: a hub and an odd rim in the plane with diameter at most two cannot have
all spoke and rim edges of length at least `√3`. -/
theorem wheel_short {k : ℕ} (H : Plane) (P : Fin (2*k+1) → Plane)
    (hd : ∀ i j, dist (P i) (P j) ≤ 2) (hh : ∀ i, dist (P i) H ≤ 2)
    (hs : ∀ i, 3 ≤ dist (P i) H ^ 2) (hr : ∀ i, 3 ≤ dist (P i) (P (i+1)) ^ 2) : False := by
  let z : Fin (2*k+1) → ℂ := fun i => ⟨P i 0 - H 0, P i 1 - H 1⟩
  have n1 (i : Fin (2*k+1)) : Complex.normSq (z i) = dist (P i) H ^ 2 := by
    rw [Lens.d2, Complex.normSq_apply]
    simp only [z]
    ring
  have n2 (i j : Fin (2*k+1)) : Complex.normSq (z i - z j) = dist (P i) (P j) ^ 2 := by
    rw [Lens.d2, Complex.normSq_apply]
    simp only [z, Complex.sub_re, Complex.sub_im]
    ring
  apply wheel_core z
  · intro i
    rw [n1]
    exact hs i
  · intro i
    rw [n1]
    nlinarith [hh i, dist_nonneg (x := P i) (y := H)]
  · intro i j
    rw [n2]
    nlinarith [hd i j, dist_nonneg (x := P i) (y := P j)]
  · intro i
    rw [n2]
    exact hr i

/-- The squared minimax radius of a planar response at query `g`. -/
def sqRad {X I G : Type*} [PseudoMetricSpace X] [DecidableEq I] (D : Layout X I G)
    (y : I → Plane) (g : G) : ℝ :=
  sInf {B | VectorRisk.bounded D y g B}

section Squared
variable {X I G : Type*} [PseudoMetricSpace X] [DecidableEq I] (D : Layout X I G)

theorem sqRad_pair {g : G} {a b : I} (he : D.e g = {a,b}) {y : I → Plane}
    (hy : VectorRisk.diam y 2) : sqRad D y g = 121 - dist (y a) (y b) ^ 2 / 4 := by
  have e : {B | VectorRisk.bounded D y g B} = Set.Ici (Lens.risk (y a) (y b)) := by
    ext B
    simp only [Set.mem_setOf_eq, Set.mem_Ici]
    unfold VectorRisk.bounded
    simp_rw [VectorRisk.possible_iff D he hy]
    exact Lens.exact _ _ (hy a b) B
  rw [sqRad, e, csInf_Ici]
  rfl

theorem sqRad_single {g : G} {r : I} (he : D.e g = {r}) {y : I → Plane}
    (hy : VectorRisk.diam y 2) : sqRad D y g = 121 := by
  have poss (z : Plane) : VectorRisk.possible D y g z ↔ dist z (y r) ≤ 11 := by
    have hin : dist (D.x r) (D.q g) = 11 := D.inside g r (by rw [he]; simp)
    constructor
    · intro h
      exact (h r).trans hin.le
    · intro h i
      by_cases hi : i ∈ D.e g
      · rw [he, mem_singleton] at hi
        rw [hi, hin]
        exact h
      · linarith only [dist_triangle z (y r) (y i), hy r i, h, D.outside g i hi]
  have e : {B | VectorRisk.bounded D y g B} = Set.Ici 121 := by
    ext B
    simp only [Set.mem_setOf_eq, Set.mem_Ici]
    unfold VectorRisk.bounded
    simp_rw [poss]
    constructor
    · rintro ⟨p,hp⟩
      have h1 := hp (pt (y r 0 + 11) (y r 1)) (by
        have : dist (pt (y r 0 + 11) (y r 1)) (y r) ^ 2 = 121 := by
          rw [Lens.d2]
          change (y r 0 + 11 - y r 0)^2 + (y r 1 - y r 1)^2 = 121
          ring
        nlinarith [dist_nonneg (x := pt (y r 0 + 11) (y r 1)) (y := y r)])
      have h2 := hp (pt (y r 0 - 11) (y r 1)) (by
        have : dist (pt (y r 0 - 11) (y r 1)) (y r) ^ 2 = 121 := by
          rw [Lens.d2]
          change (y r 0 - 11 - y r 0)^2 + (y r 1 - y r 1)^2 = 121
          ring
        nlinarith [dist_nonneg (x := pt (y r 0 - 11) (y r 1)) (y := y r)])
      rw [Lens.d2] at h1 h2
      change (y r 0 + 11 - p 0)^2 + (y r 1 - p 1)^2 ≤ B at h1
      change (y r 0 - 11 - p 0)^2 + (y r 1 - p 1)^2 ≤ B at h2
      nlinarith [sq_nonneg (y r 0 - p 0), sq_nonneg (y r 1 - p 1)]
    · intro hB
      exact ⟨y r, fun z hz => by nlinarith [dist_nonneg (x := z) (y := y r)]⟩
  rw [sqRad, e, csInf_Ici]

end Squared

/-- Vertices of the wheel: `none` is the hub. Requests: `none` is the singleton reference,
`some (inl i)` the rim edge `{i, i+1}`, `some (inr i)` the spoke to `i`. -/
def wheelEdges (k : ℕ) : Option (Fin (2*k+1) ⊕ Fin (2*k+1)) → Finset (Option (Fin (2*k+1)))
  | none => {none}
  | some (Sum.inl i) => {some i, some (i+1)}
  | some (Sum.inr i) => {none, some i}

theorem wheel_card (k : ℕ) (g : Option (Fin (2*k+1) ⊕ Fin (2*k+1))) :
    1 ≤ (wheelEdges k g).card ∧ (wheelEdges k g).card ≤ 3 := by
  rcases g with _|i|i
  · simp [wheelEdges]
  · simp only [wheelEdges]
    exact ⟨card_pos.mpr (insert_nonempty _ _), (card_insert_le _ _).trans (by simp)⟩
  · simp only [wheelEdges]
    exact ⟨card_pos.mpr (insert_nonempty _ _), (card_insert_le _ _).trans (by simp)⟩

/-- Three labels with pairwise distance two. -/
def tri (c : Fin 3) : Plane :=
  if c = 0 then pt 0 0 else if c = 1 then pt 2 0 else pt 1 (Real.sqrt 3)

theorem tri_dist (a b : Fin 3) : dist (tri a) (tri b) = if a = b then 0 else 2 := by
  have s3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e4 : Real.sqrt 4 = 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]
  fin_cases a <;> fin_cases b <;> simp [tri, plane_dist] <;> rw [← e4] <;> congr 1 <;>
    nlinarith [s3]

theorem fin_ne_succ {k : ℕ} (hk : 1 ≤ k) (i : Fin (2*k+1)) : i + 1 ≠ i := by
  intro e
  have := congrArg Fin.val e
  rw [fin_succ_val] at this
  split_ifs at this <;> omega

section Wheel
variable {X : Type*} [PseudoMetricSpace X] {k : ℕ}
  (D : Layout X (Option (Fin (2*k+1))) (Option (Fin (2*k+1) ⊕ Fin (2*k+1))))
  (he : ∀ g, D.e g = wheelEdges k g)
include he

/-- Every proper subset of the wheel requests is exactly feasible with planar labels. -/
theorem wheel_subsets (hk : 1 ≤ k) (F : Finset (Fin (2*k+1) ⊕ Fin (2*k+1))) (hF : F ≠ univ) :
    ∃ y, VectorRisk.diam y 2 ∧ ∀ g ∈ F, sqRad D y (some g) - sqRad D y none = -1 := by
  obtain ⟨g0,hg0⟩ : ∃ g, g ∉ F := by
    by_contra h
    push_neg at h
    exact hF (eq_univ_of_forall h)
  obtain ⟨col,hcol⟩ : ∃ col : Option (Fin (2*k+1)) → Fin 3, ∀ g, g ≠ g0 →
      match g with
      | Sum.inl i => col (some i) ≠ col (some (i+1))
      | Sum.inr i => col none ≠ col (some i) := by
    rcases g0 with j|j
    · refine ⟨fun v => match v with
        | none => 2
        | some v => if pos j v % 2 = 0 then 0 else 1, ?_⟩
      rintro (i|i) hi
      · have hij : i ≠ j := fun e => hi (by rw [e])
        have hp := pos_parity hij
        dsimp only
        by_cases q : pos j i % 2 = 0
        · rw [if_pos q, if_neg (fun k => (hp.mp k) q)]
          decide
        · rw [if_neg q, if_pos (hp.mpr q)]
          decide
      · dsimp only
        split_ifs <;> decide
    · refine ⟨fun v => match v with
        | none => 0
        | some v => if v = j then 0 else if pos j v % 2 = 0 then 1 else 2, ?_⟩
      rintro (i|i) hi
      · dsimp only
        by_cases e1 : i = j
        · rw [if_pos e1, if_neg (by rw [e1]; exact fin_ne_succ hk j)]
          split_ifs <;> decide
        · by_cases e2 : i + 1 = j
          · rw [if_neg e1, if_pos e2]
            split_ifs <;> decide
          · have hp := pos_parity e1
            rw [if_neg e1, if_neg e2]
            by_cases q : pos j i % 2 = 0
            · rw [if_pos q, if_neg (fun k => (hp.mp k) q)]
              decide
            · rw [if_neg q, if_pos (hp.mpr q)]
              decide
      · have hij : i ≠ j := fun e => hi (by rw [e])
        dsimp only
        rw [if_neg hij]
        split_ifs <;> decide
  let y := fun v => tri (col v)
  have hy : VectorRisk.diam y 2 := fun u v => by
    simp only [y, tri_dist]
    split_ifs <;> norm_num
  refine ⟨y, hy, fun g hg => ?_⟩
  have hgg : g ≠ g0 := fun e => hg0 (e ▸ hg)
  have href := sqRad_single D (he none) hy
  rw [href]
  rcases g with i|i
  · rw [sqRad_pair D (he (some (Sum.inl i))) hy]
    have h := hcol (Sum.inl i) hgg
    simp only [y, tri_dist, if_neg h]
    norm_num
  · rw [sqRad_pair D (he (some (Sum.inr i))) hy]
    have h := hcol (Sum.inr i) hgg
    simp only [y, tri_dist, if_neg h]
    norm_num

/-- The full odd wheel fails by more than `1/4` in squared radius, for every labeling. -/
theorem wheel_fails {y : Option (Fin (2*k+1)) → Plane} (hy : VectorRisk.diam y 2) :
    ∃ g, 1/4 < |(sqRad D y (some g) - sqRad D y none) - (-1)| := by
  by_contra hn
  push_neg at hn
  have href := sqRad_single D (he none) hy
  have long (a b : Option (Fin (2*k+1))) (g : Fin (2*k+1) ⊕ Fin (2*k+1))
      (hg : wheelEdges k (some g) = {a,b}) : 3 ≤ dist (y a) (y b) ^ 2 := by
    have h := hn g
    rw [sqRad_pair D ((he (some g)).trans hg) hy, href] at h
    have := (abs_le.mp h).2
    have := (abs_le.mp h).1
    nlinarith [hy a b, dist_nonneg (x := y a) (y := y b)]
  apply wheel_short (y none) (fun i => y (some i))
  · exact fun i j => hy _ _
  · exact fun i => hy _ _
  · intro i
    rw [dist_comm]
    exact long none (some i) (Sum.inr i) rfl
  · intro i
    exact long (some i) (some (i+1)) (Sum.inl i) rfl

end Wheel

/-- Proposition `prop:obstruct`, planar part, on the integer sites of Lemma `lem:sites` with
`L = 1`, label diameter two and squared loss: for every `k ≥ 1`, the `4k+2` requests of squared
gap `-1` on an odd wheel are such that every proper subset is exactly feasible, while every
planar labeling misses some request of the full system by more than `1/4`. -/
theorem obstruct_planar (k : ℕ) (hk : 1 ≤ k) :
    let D := IntegerSites.model (wheelEdges k) (wheel_card k)
    (∀ F : Finset (Fin (2*k+1) ⊕ Fin (2*k+1)), F ≠ univ →
      ∃ y, VectorRisk.diam y 2 ∧ ∀ g ∈ F, sqRad D y (some g) - sqRad D y none = -1) ∧
    (∀ y, VectorRisk.diam y 2 →
      ∃ g, 1/4 < |(sqRad D y (some g) - sqRad D y none) - (-1)|) := by
  intro D
  have he (g : Option (Fin (2*k+1) ⊕ Fin (2*k+1))) : D.e g = wheelEdges k g := rfl
  exact ⟨fun F hF => wheel_subsets D he hk F hF, fun y hy => wheel_fails D he hy⟩

end
end VCC.Appx
