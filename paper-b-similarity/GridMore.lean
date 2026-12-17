import Colour
import Coordinates
import GridSound
import TwoTargets
import Joint

/-! Non-complexity content of Corollary `cor:hard` and Theorem `thm:two`. -/
namespace VCC.Appx
noncomputable section
open Finset DesignRisk Budget Fixed

/-! ### Corollary `cor:hard` -/
section Hard
variable {X I E : Type*} [PseudoMetricSpace X] [Fintype I] [Nonempty I]

/-- The layout of the edge queries alone, forgetting the reference query `none`. -/
def edgesOnly (D : Layout X I (Option E)) : Layout X I E where
  x := D.x
  q g := D.q (some g)
  e g := D.e (some g)
  inhabited g := D.inhabited (some g)
  inside g := D.inside (some g)
  outside g := D.outside (some g)
  apart := D.apart

variable (D : Layout X I (Option E)) {r : I} (hr : D.e none = {r})
include hr

/-- Corollary `cor:hard` at `H = L = 1`: the gaps `r_1(q_e) - r_1(q_*) = -1` are all exactly
realizable precisely for weakly two-colourable hypergraphs; otherwise every allowed labeling
misses some gap by at least `1/2`. -/
theorem hard_gap :
    ((edgesOnly D).hasColours 2 ↔
      ∃ y, RangeOne y ∧ ∀ f, D.rad y (some f) - D.rad y none = -1) ∧
    (¬ (edgesOnly D).hasColours 2 → ∀ y, RangeOne y →
      ∃ f, 1/2 ≤ |(D.rad y (some f) - D.rad y none) - (-1)|) := by
  have ref (y : I → ℝ) (hy : RangeOne y) : D.rad y none = 11 := D.reference hy hr
  have same (y : I → ℝ) (f : E) : (edgesOnly D).rad y f = D.rad y (some f) := rfl
  constructor
  · rw [Layout.bicolour_iff]
    constructor
    · rintro ⟨y,hy,h⟩
      exact ⟨y, hy, fun f => by rw [ref y hy, ← same, h f]; norm_num⟩
    · rintro ⟨y,hy,h⟩
      exact ⟨y, hy, fun f => by have := h f; rw [ref y hy, ← same] at this; linarith⟩
  · intro hn y hy
    obtain ⟨f,hf⟩ := (edgesOnly D).gap_half hn hy
    refine ⟨f, ?_⟩
    rw [ref y hy, ← same]
    rw [abs_of_nonneg (by linarith)]
    linarith

end Hard

section EveryL
variable {X I G : Type*} [PseudoMetricSpace X] [Fintype I] [Nonempty I]

/-- Lemma `lem:spread` at every `L = 1/t ≥ 1`: `r_L(q_e) = 11 L - osc_e(y)/2`. -/
theorem spread_all (D : Layout X I G) {y : I → ℝ} (hy : RangeOne y) {t : ℝ} (ht : 0 < t)
    (h1 : t ≤ 1) (g : G) :
    (exactData D.x y t).radius (D.q g) = 11 / t - D.gap y g / 2 := by
  obtain ⟨i,hi⟩ := D.inhabited g
  have hn : 0 ≤ D.gap y g := by simpa using D.gap_ge y hi hi
  have hd (a : I) : 11 ≤ dist (D.x a) (D.q g) := by
    by_cases ha : a ∈ D.e g
    · exact (D.inside g a ha).ge
    · linarith only [D.outside g a ha]
  have hp : profile D.x y (D.q g) t = 11 - t * (D.gap y g / 2) := by
    apply (contact_iff D.x y (D.q g) ht _).2
    constructor
    · intro a b
      unfold bound
      have e1 := (hy a)
      have e2 := (hy b)
      have p1 := mul_le_mul_of_nonneg_left (show y b - y a ≤ 2 by linarith) ht.le
      have p2 := mul_nonneg ht.le hn
      by_cases ha : a ∈ D.e g
      · by_cases hb : b ∈ D.e g
        · have := mul_nonneg ht.le (sub_nonneg.mpr (D.gap_ge y ha hb))
          rw [D.inside g a ha, D.inside g b hb]
          nlinarith
        · nlinarith [D.outside g b hb, hd a]
      · nlinarith [D.outside g a ha, hd b]
    · obtain ⟨a,ha,b,hb,e⟩ := D.witnesses y g
      exact ⟨a,b,by unfold bound; rw [D.inside g a ha, D.inside g b hb, e]; ring⟩
  have e : profile D.x y (D.q g) t = t * (exactData D.x y t).radius (D.q g) := rfl
  rw [e] at hp
  field_simp
  nlinarith [hp]

/-- In the yes case of Corollary `cor:hard` one labeling realizes the gap `-1` at every `L ≥ 1`. -/
theorem hard_every_L {E : Type*} (D : Layout X I (Option E)) {r : I} (hr : D.e none = {r})
    {y : I → ℝ} (hy : RangeOne y) (hg : ∀ f, D.rad y (some f) - D.rad y none = -1)
    {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) (f : E) :
    (exactData D.x y t).radius (D.q (some f)) - (exactData D.x y t).radius (D.q none) = -1 := by
  rw [spread_all D hy ht h1, spread_all D hy ht h1]
  have a := hg f
  rw [D.radius_formula hy, D.radius_formula hy] at a
  have b : D.gap y none = 0 := by
    obtain ⟨u,hu,v,hv,e⟩ := D.witnesses y none
    rw [hr, mem_singleton] at hu hv
    rw [e, hu, hv, sub_self]
  rw [b] at a ⊢
  linarith

end EveryL

/-- The free table of Corollary `cor:hard` (normalized gaps `-t` against the reference) costs
exactly one on every strict grid with at least two nodes. -/
theorem free_cost_one {n : ℕ} {t : ℕ → ℝ} (ht : ∀ i ≤ n, t i < t (i+1)) :
    cost (slopes t (fun g : Fin 2 => fun i => if g = 0 then 0 else -t i)) n = 1 := by
  have sl (g : Fin 2) (i : ℕ) (hi : i ≤ n) :
      slopes t (fun g : Fin 2 => fun i => if g = 0 then 0 else -t i) g i =
        if g = 0 then 0 else -1 := by
    simp only [slopes, slope]
    have hd := (sub_pos.mpr (ht i hi)).ne'
    split_ifs
    · simp
    · field_simp
      ring
  rw [jumps_sum]
  have col (j : ℕ) (hj : j < n+2) :
      univ.sup' univ_nonempty (fun g : Fin 2 =>
        jump (slopes t (fun g : Fin 2 => fun i => if g = 0 then 0 else -t i) g) n j) =
      if j = n+1 then 1 else 0 := by
    have hv (g : Fin 2) : jump (slopes t (fun g : Fin 2 => fun i => if g = 0 then 0 else -t i) g)
        n j = if g = 0 then 0 else (if j = 0 then -1 else if j = n+1 then 1 else 0) := by
      unfold jump
      by_cases h0 : j = 0
      · rw [if_pos h0, if_pos h0, sl g 0 (by omega)]
      · rw [if_neg h0, if_neg h0]
        by_cases h1 : j = n+1
        · rw [if_pos h1, if_pos h1, sl g n le_rfl]
          split_ifs <;> norm_num
        · rw [if_neg h1, if_neg h1, sl g j (by omega), sl g (j-1) (by omega)]
          split_ifs <;> norm_num
    simp only [hv]
    apply le_antisymm
    · apply sup'_le
      intro g _
      split_ifs <;> norm_num
    · by_cases h : j = n+1
      · rw [if_pos h]
        refine le_trans ?_ (le_sup' _ (mem_univ (1 : Fin 2)))
        simp [h]
      · rw [if_neg h]
        exact le_trans (by simp) (le_sup' _ (mem_univ (0 : Fin 2)))
  rw [sum_congr rfl fun j hj => col j (mem_range.mp hj)]
  rw [sum_ite_eq' (range (n+2)) (n+1) (fun _ => (1:ℝ))]
  simp

/-! ### Theorem `thm:two` -/
section Two
open GridGap

/-- The coordinate sum decides the parity class of a lattice point. -/
def psum (p : Point) : ℤ := p.1 + p.2

theorem psum_turn (v : Bool) (p : Point) : psum (turn v p) = psum p := by
  cases v <;> simp [turn, psum, add_comm]

theorem psum_right (p : Point) : psum (right p) = psum p + 1 := by
  simp [right, psum]
  ring

theorem query_parity {I : Type*} {x : I → Point} {a b : I} (q : Query x a b) :
    (Even (psum (x a)) ↔ ¬ Even (psum (x b))) := by
  rcases q.ends with ⟨h1,h2⟩|⟨h1,h2⟩
  · have e1 := congrArg psum h1
    have e2 := congrArg psum h2
    rw [psum_turn] at e1 e2
    rw [psum_right] at e2
    rw [e1, e2, Int.even_add_one, not_not]
  · have e1 := congrArg psum h1
    have e2 := congrArg psum h2
    rw [psum_turn] at e1 e2
    rw [psum_right] at e2
    rw [e1, e2, Int.even_add_one]

variable {I : Type*} [Fintype I] [Nonempty I] {x : I → Point} {r : I}

theorem residual_zero (hi : Function.Injective x) {y : I → ℝ} (hy : ∀ i, Box (y i))
    (miss : ∀ i, x i ≠ right (x r)) {w : ℝ} {a b : I} (q : Query x a b) :
    residual x y r w q = 0 ↔ Step 0 w (y a) (y b) := by
  have h := local_iff hi hy miss w 0 q
  rw [mul_zero] at h
  rw [← h]
  constructor
  · intro e
    exact e.le
  · intro e
    exact le_antisymm e (abs_nonneg _)

/-- Theorem `thm:two`, second sentence: any one common target `-w/2 ∈ [-3,0]` is exactly
feasible for every selection of adjacent pairs, by the two parity classes of the grid. -/
theorem common_target (hi : Function.Injective x) (miss : ∀ i, x i ≠ right (x r)) {w : ℝ}
    (hw : 0 ≤ w ∧ w ≤ 6) :
    ∃ y : I → ℝ, (∀ i, Box (y i)) ∧ (∃ f, (exactData (site ∘ x) y 1).Fits f) ∧
      ∀ (a b : I) (q : Query x a b), residual x y r w q = 0 := by
  let y : I → ℝ := fun i => if Even (psum (x i)) then 0 else w
  have hy (i : I) : Box (y i) := by
    simp only [y, Box]
    split_ifs <;> constructor <;> linarith [hw.1, hw.2]
  refine ⟨y, hy, grid_compatible x hi y hy, fun a b q => ?_⟩
  rw [residual_zero hi hy miss q]
  refine ⟨hy a, hy b, ?_⟩
  have hp := query_parity q
  simp only [y]
  by_cases ha : Even (psum (x a))
  · rw [if_pos ha, if_neg (hp.mp ha)]
    simp [abs_of_nonneg hw.1]
  · rw [if_neg ha, if_pos (by by_contra h; exact ha (hp.mpr h))]
    simp [abs_of_nonneg hw.1]

/-- Routed edges without attachments (Theorem `thm:two`): route `ρ` runs from `src ρ` to
`tgt ρ` in `2 len ρ + 2` lattice steps; the first step has weight one, all others weight three.
Distinct routes have distinct interior sites. -/
structure TwoRoutes (V : Type) where
  R : Type
  fin : Fintype R
  src : R → V
  tgt : R → V
  len : R → ℕ

attribute [instance] TwoRoutes.fin

namespace TwoRoutes
variable {V : Type} [Fintype V] (T : TwoRoutes V)

/-- Original vertices and route interiors. -/
abbrev Sites := V ⊕ (Σ ρ : T.R, Fin (2 * T.len ρ + 1))

/-- The `p`-th vertex along route `ρ`. -/
def pos (ρ : T.R) (p : ℕ) : T.Sites :=
  if p = 0 then Sum.inl (T.src ρ)
  else if h : p < 2 * T.len ρ + 2 then Sum.inr ⟨ρ, ⟨p - 1, by omega⟩⟩
  else Sum.inl (T.tgt ρ)

/-- Step weights: one for the first step, three otherwise (targets `-1/2`, `-3/2`). -/
def wgt (p : ℕ) : ℝ := if p = 0 then 1 else 3

/-- A grid drawing of the routes: an injective placement in the lattice, an exposed reference
site, and one lattice query for every step. -/
structure Drawing where
  x : T.Sites → Point
  inj : Function.Injective x
  ref : T.Sites
  miss : ∀ i, x i ≠ right (x ref)
  step : ∀ ρ p, p < 2 * T.len ρ + 2 → Query x (T.pos ρ p) (T.pos ρ (p+1))

variable [Nonempty V] {T}

/-- All comparisons with discrepancy at most `ε`, labels in `[0,6]`, compatible data. -/
def Comparable (L : T.Drawing) (ε : ℝ) : Prop :=
  ∃ y : T.Sites → ℝ, (∀ i, Box (y i)) ∧ (∃ f, (exactData (site ∘ L.x) y 1).Fits f) ∧
    ∀ ρ p (hp : p < 2 * T.len ρ + 2), GridGap.residual L.x y L.ref (wgt p) (L.step ρ p hp) ≤ ε

omit [Fintype V] [Nonempty V] in
theorem pos_cases (ρ : T.R) (p : ℕ) (hp : p ≤ 2 * T.len ρ + 2) :
    (p = 0 ∧ T.pos ρ p = Sum.inl (T.src ρ)) ∨
    (p = 2 * T.len ρ + 2 ∧ T.pos ρ p = Sum.inl (T.tgt ρ)) ∨
    (∃ h : 0 < p ∧ p < 2 * T.len ρ + 2, T.pos ρ p = Sum.inr ⟨ρ, ⟨p - 1, by omega⟩⟩) := by
  unfold pos
  by_cases h0 : p = 0
  · left
    simp [h0]
  · by_cases h1 : p < 2 * T.len ρ + 2
    · right; right
      exact ⟨⟨by omega, h1⟩, by simp [h0, h1]⟩
    · right; left
      exact ⟨by omega, by simp [h0, h1]⟩

omit [Fintype V] [Nonempty V] in
/-- Labels given along routes. -/
theorem along (f : V → ℝ) (lab : T.R → ℕ → ℝ) (h0 : ∀ ρ, lab ρ 0 = f (T.src ρ))
    (h1 : ∀ ρ, lab ρ (2 * T.len ρ + 2) = f (T.tgt ρ)) (ρ : T.R) (p : ℕ)
    (hp : p ≤ 2 * T.len ρ + 2) :
    (Sum.elim f (fun k => lab k.1 (k.2.val + 1)) : T.Sites → ℝ) (T.pos ρ p) = lab ρ p := by
  rcases pos_cases ρ p hp with ⟨e,h⟩|⟨e,h⟩|⟨hh,h⟩
  · rw [h, e, h0]
    rfl
  · rw [h, e, h1]
    rfl
  · rw [h]
    simp only [Sum.elim_inr]
    congr 1
    omega

theorem step_cases (p : ℕ) : p = 0 ∨ p = 1 ∨ (∃ t, p = 2*t + 2) ∨ (∃ t, p = 2*t + 3) := by
  rcases Nat.even_or_odd p with ⟨t,ht⟩|⟨t,ht⟩
  · rcases t with _|t
    · left; omega
    · right; right; left; exact ⟨t, by omega⟩
  · rcases t with _|t
    · right; left; omega
    · right; right; right; exact ⟨t, by omega⟩

/-- A return point at distance three from each level, inside `[0,6]`. -/
def ret (j : Fin 3) : ℝ := if j = 0 then 4 else if j = 1 then 0 else 2

theorem ret_step (j : Fin 3) : Step 0 3 (level j) (ret j) ∧ Step 0 3 (ret j) (level j) := by
  fin_cases j <;> norm_num [Step, Box, level, ret]

/-- Theorem `thm:two`, the reduction on routed grid drawings: the requests with targets in
`{-1/2, -3/2}` are exactly feasible precisely when the original graph is three-colourable. -/
theorem two_exact (L : T.Drawing) :
    Comparable L 0 ↔ ∃ c : V → Fin 3, ∀ ρ, c (T.src ρ) ≠ c (T.tgt ρ) := by
  haveI : Nonempty T.Sites := ⟨L.ref⟩
  constructor
  · rintro ⟨y,hy,_,hres⟩
    have st (ρ : T.R) (p : ℕ) (hp : p < 2 * T.len ρ + 2) :
        Step 0 (wgt p) (y (T.pos ρ p)) (y (T.pos ρ (p+1))) := by
      have := (local_iff L.inj hy L.miss (wgt p) 0 (L.step ρ p hp)).mp (hres ρ p hp)
      rwa [mul_zero] at this
    refine ⟨fun v => tone (y (Sum.inl v)), fun ρ => ?_⟩
    have first : tone (y (T.pos ρ 0)) ≠ tone (y (T.pos ρ 2)) := by
      have a := st ρ 0 (by omega)
      have b := st ρ 1 (by omega)
      simp only [wgt, if_pos, one_ne_zero, if_false] at a b
      exact one_three a b
    have carry (t : ℕ) (ht : t ≤ T.len ρ) :
        tone (y (T.pos ρ 2)) = tone (y (T.pos ρ (2*t+2))) := by
      induction t with
      | zero => rfl
      | succ t ih =>
        have a := st ρ (2*t+2) (by omega)
        have b := st ρ (2*t+3) (by omega)
        simp only [wgt, show 2*t+2 ≠ 0 by omega, show 2*t+3 ≠ 0 by omega, if_false] at a b
        rw [show 2*t+2+1 = 2*t+3 by ring] at a
        rw [show 2*t+3+1 = 2*(t+1)+2 by ring] at b
        rw [ih (by omega), two_three a b]
    have e0 : T.pos ρ 0 = Sum.inl (T.src ρ) := by simp [pos]
    have e1 : T.pos ρ (2 * T.len ρ + 2) = Sum.inl (T.tgt ρ) := by simp [pos]
    have c := carry (T.len ρ) le_rfl
    rw [e1] at c
    rw [e0, c] at first
    exact first
  · rintro ⟨c,hc⟩
    let m : T.R → ℝ := fun ρ => Classical.choose (bridge (c (T.src ρ)) (c (T.tgt ρ)) (hc ρ))
    have hm (ρ : T.R) := Classical.choose_spec (bridge (c (T.src ρ)) (c (T.tgt ρ)) (hc ρ))
    let lab : T.R → ℕ → ℝ := fun ρ p =>
      if p = 0 then level (c (T.src ρ)) else if p = 1 then m ρ
      else if p % 2 = 0 then level (c (T.tgt ρ)) else ret (c (T.tgt ρ))
    let y : T.Sites → ℝ := Sum.elim (fun v => level (c v)) (fun k => lab k.1 (k.2.val + 1))
    have hl (ρ : T.R) (p : ℕ) (hp : p ≤ 2 * T.len ρ + 2) : y (T.pos ρ p) = lab ρ p :=
      along _ lab (fun ρ => by simp [lab]) (fun ρ => by
        simp only [lab, if_neg (show 2 * T.len ρ + 2 ≠ 0 by omega),
          if_neg (show 2 * T.len ρ + 2 ≠ 1 by omega),
          if_pos (show (2 * T.len ρ + 2) % 2 = 0 by omega)]) ρ p hp
    have labBox (ρ : T.R) (p : ℕ) : Box (lab ρ p) := by
      simp only [lab]
      split_ifs
      · exact in_box _
      · exact (hm ρ).1.2.1
      · exact in_box _
      · exact (ret_step _).1.2.1
    have hy (i : T.Sites) : Box (y i) := by
      rcases i with v|⟨ρ,k⟩
      · exact in_box _
      · exact labBox ρ (k.val + 1)
    refine ⟨y, hy, grid_compatible L.x L.inj y hy, fun ρ p hp => ?_⟩
    apply (local_iff L.inj hy L.miss (wgt p) 0 (L.step ρ p hp)).mpr
    rw [mul_zero, hl ρ p hp.le, hl ρ (p+1) hp]
    rcases step_cases p with rfl|rfl|⟨t,rfl⟩|⟨t,rfl⟩
    · simp only [wgt, lab, if_pos, one_ne_zero, if_false]
      exact (hm ρ).1
    · simp only [wgt, lab, one_ne_zero, if_false, if_true, show (1+1) % 2 = 0 by rfl,
        show 1 + 1 ≠ 0 by omega, show 1 + 1 ≠ 1 by omega]
      exact (hm ρ).2
    · simp only [wgt, lab, show 2*t+2 ≠ 0 by omega, show 2*t+2 ≠ 1 by omega,
        show (2*t+2) % 2 = 0 by omega, show 2*t+2+1 ≠ 0 by omega, show 2*t+2+1 ≠ 1 by omega,
        show (2*t+2+1) % 2 ≠ 0 by omega, if_false, if_true]
      exact (ret_step _).1
    · simp only [wgt, lab, show 2*t+3 ≠ 0 by omega, show 2*t+3 ≠ 1 by omega,
        show (2*t+3) % 2 ≠ 0 by omega, show 2*t+3+1 ≠ 0 by omega, show 2*t+3+1 ≠ 1 by omega,
        show (2*t+3+1) % 2 = 0 by omega, if_false, if_true]
      exact (ret_step _).2

/-- "Why this shorter construction needs exactness": when every route has at least `s₀ ≥ 1`
pairs after its first two steps, all gap errors can be made at most `1/(2 s₀)`, for every
graph, three-colourable or not. -/
theorem two_drift (L : T.Drawing) {s₀ : ℕ} (hs : 1 ≤ s₀) (hl : ∀ ρ, s₀ ≤ T.len ρ) :
    Comparable L (1 / (2 * s₀)) := by
  haveI : Nonempty T.Sites := ⟨L.ref⟩
  have spos : (0:ℝ) < s₀ := by exact_mod_cast hs
  let U : T.R → ℕ → ℝ := fun ρ t => 3 - 2 * (t:ℝ) / T.len ρ
  let lab : T.R → ℕ → ℝ := fun ρ p =>
    if p = 0 then 1 else if p = 1 then 0
    else if p % 2 = 0 then U ρ (p/2 - 1) else (U ρ ((p-3)/2) + U ρ ((p-3)/2 + 1)) / 2 + 3
  have lpos (ρ : T.R) : (0:ℝ) < T.len ρ := by
    have := hl ρ
    exact_mod_cast (show 0 < T.len ρ by omega)
  have ub (ρ : T.R) (t : ℕ) (ht : t ≤ T.len ρ) : 1 ≤ U ρ t ∧ U ρ t ≤ 3 := by
    have h1 : (t:ℝ) ≤ T.len ρ := by exact_mod_cast ht
    have h2 : 2 * (t:ℝ) / T.len ρ ≤ 2 := by
      rw [div_le_iff₀ (lpos ρ)]
      linarith
    have h3 : 0 ≤ 2 * (t:ℝ) / T.len ρ := by positivity
    constructor <;> simp only [U] <;> linarith
  have du (ρ : T.R) (t : ℕ) : U ρ t - U ρ (t+1) = 2 / T.len ρ := by
    simp only [U]
    push_cast
    field_simp
    ring
  have small (ρ : T.R) : 1 / (T.len ρ : ℝ) ≤ 1 / s₀ :=
    one_div_le_one_div_of_le spos (by exact_mod_cast hl ρ)
  let y : T.Sites → ℝ := Sum.elim (fun _ => 1) (fun k => lab k.1 (k.2.val + 1))
  have hlab (ρ : T.R) (p : ℕ) (hp : p ≤ 2 * T.len ρ + 2) : y (T.pos ρ p) = lab ρ p := by
    apply along _ lab (fun ρ => by simp [lab]) (fun ρ => ?_) ρ p hp
    simp only [lab, show 2 * T.len ρ + 2 ≠ 0 by omega, show 2 * T.len ρ + 2 ≠ 1 by omega,
      show (2 * T.len ρ + 2) % 2 = 0 by omega, if_false, if_true,
      show (2 * T.len ρ + 2) / 2 - 1 = T.len ρ by omega, U]
    rw [mul_div_assoc, div_self (lpos ρ).ne']
    norm_num
  have box (ρ : T.R) (p : ℕ) (hp : p ≤ 2 * T.len ρ + 2) : Box (lab ρ p) := by
    simp only [lab, Box]
    split_ifs with h0 h1 h2
    · norm_num
    · norm_num
    · have := ub ρ (p/2 - 1) (by omega)
      constructor <;> linarith
    · have a := ub ρ ((p-3)/2) (by omega)
      have b := ub ρ ((p-3)/2 + 1) (by omega)
      constructor <;> linarith
  have hy (i : T.Sites) : Box (y i) := by
    rcases i with v|⟨ρ,k⟩
    · show Box 1
      exact ⟨by norm_num, by norm_num⟩
    · exact box ρ (k.val+1) (by omega)
  refine ⟨y, hy, grid_compatible L.x L.inj y hy, fun ρ p hp => ?_⟩
  apply (local_iff L.inj hy L.miss (wgt p) _ (L.step ρ p hp)).mpr
  rw [hlab ρ p hp.le, hlab ρ (p+1) hp]
  refine ⟨box ρ p hp.le, box ρ (p+1) hp, ?_⟩
  have tol : 2 * (1 / (2 * (s₀:ℝ))) = 1 / s₀ := by field_simp
  rw [tol]
  have s0 : 0 ≤ 1 / (s₀:ℝ) := by positivity
  rcases step_cases p with rfl|rfl|⟨t,rfl⟩|⟨t,rfl⟩
  · simp only [wgt, lab, if_pos, one_ne_zero, if_false]
    norm_num
  · simp only [wgt, lab, one_ne_zero, if_false, if_true, show (1+1) % 2 = 0 by rfl,
      show 1 + 1 ≠ 0 by omega, show 1 + 1 ≠ 1 by omega, show (1+1)/2 - 1 = 0 by rfl, U]
    norm_num
  · simp only [wgt, lab, show 2*t+2 ≠ 0 by omega, show 2*t+2 ≠ 1 by omega,
      show (2*t+2) % 2 = 0 by omega, show 2*t+2+1 ≠ 0 by omega, show 2*t+2+1 ≠ 1 by omega,
      show (2*t+2+1) % 2 ≠ 0 by omega, if_false, if_true, show (2*t+2)/2 - 1 = t by omega,
      show (2*t+2+1-3)/2 = t by omega]
    have d := du ρ t
    have e : U ρ t - ((U ρ t + U ρ (t+1)) / 2 + 3) = -(3 - 1 / T.len ρ) := by
      rw [show U ρ (t+1) = U ρ t - 2 / T.len ρ by linarith]
      ring
    have q : 0 ≤ 3 - 1 / (T.len ρ : ℝ) := by
      have : 1 / (T.len ρ : ℝ) ≤ 1 := by
        rw [div_le_iff₀ (lpos ρ)]
        have := hl ρ
        have : (1:ℝ) ≤ T.len ρ := by exact_mod_cast (show 1 ≤ T.len ρ by omega)
        linarith
      linarith
    rw [e, abs_neg, abs_of_nonneg q, show 3 - 1 / (T.len ρ : ℝ) - 3 = -(1 / T.len ρ) by ring,
      abs_neg, abs_of_nonneg (by positivity)]
    exact small ρ
  · simp only [wgt, lab, show 2*t+3 ≠ 0 by omega, show 2*t+3 ≠ 1 by omega,
      show (2*t+3) % 2 ≠ 0 by omega, show 2*t+3+1 ≠ 0 by omega, show 2*t+3+1 ≠ 1 by omega,
      show (2*t+3+1) % 2 = 0 by omega, if_false, if_true, show (2*t+3-3)/2 = t by omega,
      show (2*t+3+1)/2 - 1 = t + 1 by omega]
    have d := du ρ t
    have e : (U ρ t + U ρ (t+1)) / 2 + 3 - U ρ (t+1) = 3 + 1 / T.len ρ := by
      rw [show U ρ (t+1) = U ρ t - 2 / T.len ρ by linarith]
      ring
    rw [e, abs_of_nonneg (show (0:ℝ) ≤ 3 + 1 / T.len ρ by positivity),
      show 3 + 1 / (T.len ρ : ℝ) - 3 = 1 / T.len ρ by ring,
      abs_of_nonneg (show (0:ℝ) ≤ 1 / T.len ρ by positivity)]
    exact small ρ

end TwoRoutes

end Two

end
end VCC.Appx
