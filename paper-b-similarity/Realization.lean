import Prediction
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Prescribing the order of pointwise minimax radii

All contexts live in one Euclidean plane. Training locations and labels are
fixed across all tested budgets. The labels are the first coordinate.
The budget changes the admissible comparison class, not the observed data.
-/
namespace VCC
namespace Realization
noncomputable section
open Finset
abbrev Plane := EuclideanSpace ℝ (Fin 2)
def pt (x y : ℝ) : Plane := !₂[x, y]

theorem plane_dist (x y u v : ℝ) :
    dist (pt x y) (pt u v) = Real.sqrt ((x-u)^2+(y-v)^2) := by
  simp only [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]
  rfl

/-- The score rows index queries. Columns index prescribed slope budgets. -/
structure Design (m : ℕ) (J : Type*) where
  s : J → ℝ
  cap : ℝ
  gap : ℝ
  a : Fin (m+1) → J → ℝ
  pos : 0 < gap
  one : ∀ j, 1 ≤ s j
  bound : ∀ j, s j ≤ cap
  sep : ∀ j k, j ≠ k → gap ≤ (s j - s k)^2
  scores : ∀ g j, 0 ≤ a g j ∧ a g j ≤ gap

namespace Design
variable {m : ℕ} {J : Type*} (D : Design m J)
abbrev Anchor (m : ℕ) (J : Type*) := Fin (m+1) × J × Bool
def B := D.cap ^ 2 + D.gap + 1
def R := D.B + 2
def r (j : J) := D.R - 2 * D.s j
def c (g : Fin (m+1)) (j : J) := D.B - D.s j ^ 2 - D.a g j
def posY (g : Fin (m+1)) := 3 * D.R * (g.val : ℝ)
def target (g : Fin (m+1)) := pt 0 (D.posY g)
def anchor (i : Anchor m J) :=
  let g := i.1
  let j := i.2.1
  pt (if i.2.2 then D.c g j else -D.c g j)
    (D.posY g + Real.sqrt (D.r j ^ 2 - D.c g j ^ 2))

def panel (L : ℝ) (hL : 0 ≤ L) : Panel (Anchor m J) Plane where
  x := D.anchor
  lo i := D.anchor i 0
  hi i := D.anchor i 0
  L := L
  nonneg := hL

def base (t : ℝ) := D.R * t - t ^ 2 - D.B

theorem c_pos (g : Fin (m+1)) (j : J) : 0 < D.c g j := by
  have hh := pow_le_pow_left₀ (show 0 ≤ D.s j by linarith [D.one j]) (D.bound j) 2
  unfold c B
  linarith only [hh, (D.scores g j).2]

theorem c_le_r (g : Fin (m+1)) (j : J) : D.c g j + 1 ≤ D.r j := by
  unfold c r R
  linarith only [sq_nonneg (D.s j - 1), (D.scores g j).1]

theorem r_pos (j : J) : 0 < D.r j := by
  linarith only [D.c_pos 0 j, D.c_le_r 0 j]

theorem r_le (j : J) : D.r j ≤ D.R := by
  unfold r
  linarith only [D.one j]

theorem R_pos : 0 < D.R := by
  unfold R B
  linarith only [sq_nonneg D.cap, D.pos]

theorem local_dist (g : Fin (m+1)) (j : J) (b : Bool) :
    dist (D.anchor (g,j,b)) (D.target g) = D.r j := by
  have hsq : 0 ≤ D.r j ^ 2 - D.c g j ^ 2 :=
    sub_nonneg.mpr (pow_le_pow_left₀ (D.c_pos g j).le (by linarith [D.c_le_r g j]) 2)
  cases b <;> simp only [anchor, target, plane_dist, Bool.false_eq_true, if_false, if_true,
    sub_zero, add_sub_cancel_left, neg_sq, Real.sq_sqrt hsq, add_sub_cancel, Real.sqrt_sq (D.r_pos j).le]

theorem opposite_dist (g : Fin (m+1)) (j : J) :
    dist (D.anchor (g,j,true)) (D.anchor (g,j,false)) = 2 * D.c g j := by
  simp only [anchor, plane_dist, Bool.false_eq_true, if_false, if_true, sub_self, sub_neg_eq_add,
    zero_pow (by decide : 2 ≠ 0), add_zero, ← two_mul]
  exact Real.sqrt_sq (by linarith [D.c_pos g j])

theorem target_separation {g k : Fin (m+1)} (h : g ≠ k) :
    3 * D.R ≤ dist (D.target g) (D.target k) := by
  have hv := PiLp.dist_apply_le (D.target g) (D.target k) 1
  rw [Real.dist_eq] at hv
  change |D.posY g - D.posY k| ≤ _ at hv
  apply le_trans _ hv
  have hu : g.val ≠ k.val := fun e => h (Fin.ext e)
  unfold posY
  rcases lt_or_gt_of_ne hu with he | he
  · have ht : (g.val : ℝ) + 1 ≤ k.val := by exact_mod_cast he
    apply le_trans _ (neg_le_abs _)
    nlinarith only [mul_le_mul_of_nonneg_left ht D.R_pos.le]
  · have ht : (k.val : ℝ) + 1 ≤ g.val := by exact_mod_cast he
    apply le_trans _ (le_abs_self _)
    nlinarith only [mul_le_mul_of_nonneg_left ht D.R_pos.le]

theorem remote_dist {g k : Fin (m+1)} (h : g ≠ k) (j : J) (b : Bool) :
    2 * D.R ≤ dist (D.anchor (k,j,b)) (D.target g) := by
  have he := dist_triangle (D.target k) (D.anchor (k,j,b)) (D.target g)
  rw [dist_comm (D.target k) (D.anchor _), D.local_dist] at he
  linarith only [D.target_separation (Ne.symm h), he, D.r_le j]

theorem truth_fits (L : ℝ) (hL : 0 ≤ L) (hl : 1 ≤ L) :
    (D.panel L hL).Fits (fun z => z 0) := by
  refine ⟨?_, fun _ => ⟨le_rfl, le_rfl⟩⟩
  rw [stable_iff_abs]
  intro x y
  change |x 0 - y 0| ≤ L * dist x y
  rw [← Real.dist_eq]
  exact (PiLp.dist_apply_le x y 0).trans (le_mul_of_one_le_left dist_nonneg hl)

theorem compatible_iff [Nonempty J] (L : ℝ) (hL : 0 ≤ L) :
    (D.panel L hL).Compatible ↔ 1 ≤ L := by
  constructor
  · intro h
    obtain ⟨j⟩ := ‹Nonempty J›
    have he := h (0,j,true) (0,j,false)
    change D.c 0 j ≤ -D.c 0 j + L * dist (D.anchor (0,j,true)) (D.anchor (0,j,false)) at he
    rw [D.opposite_dist] at he
    apply le_of_mul_le_mul_right _ (D.c_pos 0 j)
    linarith only [he]
  · exact fun hl => (D.panel L hL).necessary (D.truth_fits L hL hl)

theorem tangency (g : Fin (m+1)) (j k : J) :
    D.s j * D.r k - D.c g k =
      D.base (D.s j) + (D.s j - D.s k)^2 + D.a g k := by
  unfold r c base
  ring

theorem cone_floor (g : Fin (m+1)) (j : J) (i : Anchor m J) :
    D.base (D.s j) + D.a g j ≤ D.s j * dist (D.anchor i) (D.target g) - D.c i.1 i.2.1 := by
  obtain ⟨k,l,b⟩ := i
  have hs : 0 ≤ D.s j := by linarith [D.one j]
  by_cases h : g = k
  · subst k
    rw [D.local_dist, D.tangency]
    by_cases hh : j = l
    · subst l
      simp
    · linarith only [D.sep j l hh, (D.scores g j).2, (D.scores g l).1]
  · have hd := D.remote_dist h l b
    have hu := D.c_le_r k l
    have ht := D.tangency g j j
    have hv := mul_le_mul_of_nonneg_left
      (show D.r j + D.R ≤ dist (D.anchor (k,l,b)) (D.target g) by linarith [D.r_le j, hd]) hs
    have hr := mul_le_mul_of_nonneg_right (D.one j) D.R_pos.le
    change _ ≤ _ - D.c k l
    linarith only [ht, hu, hv, hr, D.c_pos g j, D.r_le l]

theorem budget_nonneg (j : J) : 0 ≤ D.s j := le_trans zero_le_one (D.one j)
def atBudget (j : J) := D.panel (D.s j) (D.budget_nonneg j)

variable [Fintype J] [Nonempty J]

theorem endpoints (g : Fin (m+1)) (j : J) :
    (D.atBudget j).lower (D.target g) = -(D.base (D.s j) + D.a g j) ∧
    (D.atBudget j).upper (D.target g) = D.base (D.s j) + D.a g j := by
  have he : D.s j * D.r j - D.c g j = D.base (D.s j) + D.a g j := by
    simpa using D.tangency g j j
  constructor
  · apply le_antisymm
    · apply sup'_le
      intro i _
      have hi : D.anchor i 0 ≤ D.c i.1 i.2.1 := by
        change (if i.2.2 then D.c i.1 i.2.1 else -D.c i.1 i.2.1) ≤ _
        split
        · exact le_rfl
        · exact neg_le_self (D.c_pos _ _).le
      change D.anchor i 0 - D.s j * dist (D.anchor i) (D.target g) ≤ _
      linarith only [hi, D.cone_floor g j i]
    · have hl := (D.atBudget j).lower_ge (D.target g) (g,j,true)
      change D.c g j - D.s j * dist (D.anchor (g,j,true)) (D.target g) ≤ _ at hl
      rw [D.local_dist] at hl
      linarith only [he, hl]
  · apply le_antisymm
    · have hu := (D.atBudget j).upper_le (D.target g) (g,j,false)
      change _ ≤ -D.c g j + D.s j * dist (D.anchor (g,j,false)) (D.target g) at hu
      rw [D.local_dist] at hu
      linarith only [he, hu]
    · apply le_inf'
      intro i _
      have hi : -D.c i.1 i.2.1 ≤ D.anchor i 0 := by
        change _ ≤ (if i.2.2 then D.c i.1 i.2.1 else -D.c i.1 i.2.1)
        split
        · exact neg_le_self (D.c_pos _ _).le
        · exact le_rfl
      change _ ≤ D.anchor i 0 + D.s j * dist (D.anchor i) (D.target g)
      linarith only [hi, D.cone_floor g j i]

theorem radius_formula (g : Fin (m+1)) (j : J) :
    (D.atBudget j).radius (D.target g) = D.base (D.s j) + D.a g j := by
  rw [Panel.radius, (D.endpoints g j).1, (D.endpoints g j).2]
  ring

theorem exact_game (g : Fin (m+1)) (j : J) (u : ℝ) :
    (∃ t : ℝ, ∀ f, (D.atBudget j).Fits f → |t - f (D.target g)| ≤ u) ↔
    D.base (D.s j) + D.a g j ≤ u := by
  have h : (D.atBudget j).Compatible :=
    (D.compatible_iff _ _).mpr (D.one j)
  rw [(D.atBudget j).guarantee_iff h, D.radius_formula]

theorem radius_order (g k : Fin (m+1)) (j : J) :
    (D.atBudget j).radius (D.target g) ≤ (D.atBudget j).radius (D.target k) ↔
    D.a g j ≤ D.a k j := by
  rw [D.radius_formula, D.radius_formula, add_le_add_iff_left]

theorem center_exact (g : Fin (m+1)) (j : J) :
    (D.atBudget j).center (D.target g) = D.target g 0 := by
  rw [Panel.center, (D.endpoints g j).1, (D.endpoints g j).2]
  change _ = (0 : ℝ)
  ring

/-- Even the distance to the nearest training control is the same for all queries. -/
theorem nearest_common (g : Fin (m+1)) :
    univ.inf' univ_nonempty (fun i => dist (D.anchor i) (D.target g)) =
      univ.inf' univ_nonempty D.r := by
  apply le_antisymm
  · apply le_inf'
    intro j _
    have he := inf'_le (fun i => dist (D.anchor i) (D.target g)) (mem_univ (g,j,true))
    rwa [D.local_dist] at he
  · apply le_inf'
    rintro ⟨k,j,b⟩ _
    refine (inf'_le D.r (mem_univ j)).trans ?_
    by_cases h : g = k
    · subst k
      exact (D.local_dist g j b).ge
    · linarith only [D.remote_dist h j b, D.r_le j, D.R_pos]
end Design

variable {m : ℕ} {J : Type*} [Fintype J] [Nonempty J]

theorem finite_gap (s : J → ℝ) (hinj : Function.Injective s) :
    ∃ e : ℝ, 0 < e ∧ ∀ j k, j ≠ k → e ≤ (s j - s k)^2 := by
  classical
  let v := fun p : J × J => if p.1 = p.2 then (1:ℝ) else (s p.1 - s p.2)^2
  obtain ⟨p, _, hmin⟩ := univ.exists_min_image v univ_nonempty
  refine ⟨v p, ?_, ?_⟩
  · unfold v
    split
    · exact zero_lt_one
    · rename_i hn
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr (hinj.ne hn))
  · intro j k h
    simpa [v, h] using hmin (j,k) (mem_univ _)

/-- Any finite separated list of budgets and any normalized score table.
A single exact-label design realizes every weak ordering, including ties. -/
theorem arbitrary_orders (s : J → ℝ) (hone : ∀ j, 1 ≤ s j) (hinj : Function.Injective s)
    (w : Fin (m+1) → J → ℝ) (hw : ∀ g j, 0 ≤ w g j ∧ w g j ≤ 1) :
    ∃ D : Design m J, D.s = s ∧
      (∀ j g k, (D.atBudget j).radius (D.target g) ≤ (D.atBudget j).radius (D.target k) ↔
        w g j ≤ w k j) ∧
      (∀ j g, (D.atBudget j).center (D.target g) = 0) ∧
      (∀ L (hl : 0 ≤ L), (D.panel L hl).Compatible ↔ 1 ≤ L) := by
  obtain ⟨e, he, hs⟩ := finite_gap s hinj
  let D : Design m J := {
    s := s, cap := univ.sup' univ_nonempty s, gap := e, a := fun g j => e * w g j,
    pos := he, one := hone, bound := fun j => le_sup' s (mem_univ j), sep := hs,
    scores := fun g j => ⟨mul_nonneg he.le (hw g j).1, mul_le_of_le_one_right he.le (hw g j).2⟩ }
  refine ⟨D, rfl, ?_, fun j g => D.center_exact g j, D.compatible_iff⟩
  intro j g k
  rw [D.radius_order]
  exact ⟨fun h => le_of_mul_le_mul_left h he, fun h => mul_le_mul_of_nonneg_left h he.le⟩
end
end Realization
end VCC
