import Certificate
import Mathlib.Tactic.FinCases
/-!
# Exact training labels on the real line
There are at most two strict reversals for a fixed pair of targets.
We compare all positive compatible budgets, not just a preselected grid.
-/
namespace VCC
namespace OneDim
noncomputable section
open Finset
variable {A : Type*} [Fintype A] [Nonempty A]

theorem two_sites (x : A → ℝ) (q : ℝ) :
    ∃ i j, ∀ k, dist (x k) q = dist (x k) (x i) + dist (x i) q ∨
                     dist (x k) q = dist (x k) (x j) + dist (x j) q := by
  classical
  have left : ∃ i, ∀ k, x k ≤ q → x k ≤ x i ∧ x i ≤ q := by
    let S := univ.filter (fun k => x k ≤ q)
    by_cases h : S.Nonempty
    · obtain ⟨i, hi, hm⟩ := S.exists_max_image x h
      exact ⟨i, fun k hk => ⟨hm k (mem_filter.mpr ⟨mem_univ _, hk⟩), (mem_filter.mp hi).2⟩⟩
    · exact ⟨Classical.arbitrary A, fun k hk => False.elim
        (h ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩)⟩
  have right : ∃ i, ∀ k, q ≤ x k → x i ≤ x k ∧ q ≤ x i := by
    let S := univ.filter (fun k => q ≤ x k)
    by_cases h : S.Nonempty
    · obtain ⟨i, hi, hm⟩ := S.exists_min_image x h
      exact ⟨i, fun k hk => ⟨hm k (mem_filter.mpr ⟨mem_univ _, hk⟩), (mem_filter.mp hi).2⟩⟩
    · exact ⟨Classical.arbitrary A, fun k hk => False.elim
        (h ⟨k, mem_filter.mpr ⟨mem_univ _, hk⟩⟩)⟩
  obtain ⟨i, hi⟩ := left
  obtain ⟨j, hj⟩ := right
  refine ⟨i, j, fun k => ?_⟩
  simp only [Real.dist_eq]
  rcases le_total (x k) q with hk | hk
  · left
    rw [abs_of_nonpos (sub_nonpos.mpr hk), abs_of_nonpos (sub_nonpos.mpr (hi k hk).1),
      abs_of_nonpos (sub_nonpos.mpr (hi k hk).2)]
    ring
  · right
    rw [abs_of_nonneg (sub_nonneg.mpr hk), abs_of_nonneg (sub_nonneg.mpr (hj k hk).1),
      abs_of_nonneg (sub_nonneg.mpr (hj k hk).2)]
    ring

def experiment (x y : A → ℝ) (L : ℝ) (h : 0 ≤ L) : Panel A ℝ := ⟨x,y,y,L,h⟩

theorem reduce (x y : A → ℝ) (q : ℝ) (i j : A)
    (hs : ∀ k, dist (x k) q = dist (x k) (x i) + dist (x i) q ∨
                    dist (x k) q = dist (x k) (x j) + dist (x j) q)
    (L : ℝ) (h : 0 ≤ L) (hc : (experiment x y L h).Compatible) :
    2 * (experiment x y L h).radius q =
      min (2 * min (dist (x i) q) (dist (x j) q) * L)
        ((dist (x i) q + dist (x j) q) * L - |y i - y j|) := by
  let D := experiment x y L h
  have lower : D.lower q = max (y i - L * dist (x i) q) (y j - L * dist (x j) q) := by
    apply le_antisymm
    · apply sup'_le
      intro k _
      change y k - L * dist (x k) q ≤ _
      rcases hs k with he | he
      · apply le_trans _ (le_max_left _ _)
        rw [he]
        have hk : y k ≤ y i + L * dist (x k) (x i) := hc k i
        linarith only [hk]
      · apply le_trans _ (le_max_right _ _)
        rw [he]
        have hk : y k ≤ y j + L * dist (x k) (x j) := hc k j
        linarith only [hk]
    · exact max_le (D.lower_ge q i) (D.lower_ge q j)
  have upper : D.upper q = min (y i + L * dist (x i) q) (y j + L * dist (x j) q) := by
    apply le_antisymm
    · exact le_min (D.upper_le q i) (D.upper_le q j)
    · apply le_inf'
      intro k _
      change _ ≤ y k + L * dist (x k) q
      rcases hs k with he | he
      · apply le_trans (min_le_left _ _) _
        rw [he, dist_comm (x k) (x i)]
        have hk : y i ≤ y k + L * dist (x i) (x k) := hc i k
        linarith only [hk]
      · apply le_trans (min_le_right _ _) _
        rw [he, dist_comm (x k) (x j)]
        have hk : y j ≤ y k + L * dist (x j) (x k) := hc j k
        linarith only [hk]
  change 2 * D.radius q = _
  rw [Panel.radius, lower, upper]
  generalize dist (x i) q = a
  generalize dist (x j) q = b
  generalize y i = u
  generalize y j = v
  have he : 2 * min a b * L = min (2*L*a) (2*L*b) := by
    rw [show 2 * min a b * L = 2*L * min a b by ring, mul_min_of_nonneg _ _ (by linarith : 0 ≤ 2*L)]
  rw [he, abs_eq_max_neg]
  apply le_antisymm
  · have h₁ := min_le_left (u + L*a) (v + L*b)
    have h₂ := min_le_right (u + L*a) (v + L*b)
    have h₃ := le_max_left (u - L*a) (v - L*b)
    have h₄ := le_max_right (u - L*a) (v - L*b)
    apply le_min
    · apply le_min <;> linarith only [h₁,h₂,h₃,h₄]
    · rw [le_sub_iff_add_le, add_max]
      apply max_le <;> linarith only [h₁,h₂,h₃,h₄]
  · let r := min (min (2*L*a) (2*L*b)) ((a+b)*L - max (u-v) (-(u-v)))
    have ha : r ≤ 2*L*a := (min_le_left _ _).trans (min_le_left _ _)
    have hb : r ≤ 2*L*b := (min_le_left _ _).trans (min_le_right _ _)
    have hc' : r ≤ (a+b)*L - max (u-v) (-(u-v)) := min_le_right _ _
    have hd := le_max_left (u-v) (-(u-v))
    have he' := le_max_right (u-v) (-(u-v))
    have hx : r + max (u-L*a) (v-L*b) ≤ min (u+L*a) (v+L*b) := by
      rw [add_max]
      apply max_le <;> apply le_min <;> linarith only [ha,hb,hc',hd,he']
    change r ≤ _
    linarith only [hx]

structure Hinge where
  a : ℝ
  b : ℝ
  c : ℝ
  hc : 0 ≤ c

def Hinge.line (f : Hinge) (t : ℝ) := f.b * t - f.c
def Hinge.v (f : Hinge) (t : ℝ) := min (f.a * t) (f.line t)

theorem hinge_form (x y : A → ℝ) (q : ℝ) :
    ∃ f : Hinge, ∀ L (h : 0 ≤ L), (experiment x y L h).Compatible →
       2 * (experiment x y L h).radius q = f.v L := by
  obtain ⟨i,j,hs⟩ := two_sites x q
  exact ⟨⟨2 * min (dist (x i) q) (dist (x j) q), dist (x i) q + dist (x j) q,
    |y i - y j|, abs_nonneg _⟩, reduce x y q i j hs⟩

theorem switch {f g : Hinge} {t u : ℝ} (ht : 0 < t) (hu : t < u)
    (ha : f.v t < g.v t) (hb : g.v u < f.v u) : f.line t < g.line t := by
  have hx : f.a * t < g.v t → False := by
    intro h
    have h₁ : f.a * t < g.a * t := lt_of_lt_of_le h (min_le_left _ _)
    have h₂ : f.a * t < g.b * t - g.c := lt_of_lt_of_le h (min_le_right _ _)
    have h₃ : f.a < g.a := lt_of_mul_lt_mul_right h₁ ht.le
    have h₄ : f.a < g.b := lt_of_mul_lt_mul_right (by linarith only [h₂,g.hc] :
      f.a * t < g.b * t) ht.le
    have hv : f.a * u ≤ g.v u := by
      apply le_min
      · exact mul_le_mul_of_nonneg_right h₃.le (ht.trans hu).le
      · unfold Hinge.line
        linarith only [h₂, mul_nonneg (sub_nonneg.mpr h₄.le) (sub_nonneg.mpr hu.le)]
    exact (not_le.mpr hb) ((min_le_left _ _).trans hv)
  rcases min_lt_iff.mp ha with h | h
  · exact (hx h).elim
  · exact lt_of_lt_of_le h (min_le_right _ _)

theorem no_three_switches (f g : Hinge) {t u v w : ℝ}
    (ht : 0 < t) (hu : t < u) (hv : u < v) (hw : v < w)
    (h₁ : f.v t < g.v t) (h₂ : g.v u < f.v u)
    (h₃ : f.v v < g.v v) (h₄ : g.v w < f.v w) : False := by
  have a := switch ht hu h₁ h₂
  have b := switch (ht.trans hu) hv h₂ h₃
  have c := switch ((ht.trans hu).trans hv) hw h₃ h₄
  unfold Hinge.line at a b c
  rcases le_total f.b g.b with h | h
  · linarith only [a,b,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hu.le)]
  · linarith only [b,c,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hv.le)]

/-- All budgets are positive and compatible. Swapping the queries covers the other orientation. -/
theorem one_dimensional_limit (x y : A → ℝ) (p q : ℝ) :
    ∃ F G : ℝ → ℝ,
      (∀ L (h : 0 ≤ L), (experiment x y L h).Compatible →
        F L = (experiment x y L h).radius p ∧ G L = (experiment x y L h).radius q) ∧
      (∀ t u v w : ℝ, 0 < t → t < u → u < v → v < w →
        F t < G t → G u < F u → F v < G v → G w < F w → False) := by
  obtain ⟨f,hf⟩ := hinge_form x y p
  obtain ⟨g,hg⟩ := hinge_form x y q
  refine ⟨fun t => f.v t / 2, fun t => g.v t / 2, ?_, ?_⟩
  · intro L h hc
    dsimp only
    rw [← hf L h hc, ← hg L h hc]
    constructor <;> ring
  · intro t u v w ht hu hv hw h₁ h₂ h₃ h₄
    exact no_three_switches f g ht hu hv hw (by linarith only [h₁])
      (by linarith only [h₂]) (by linarith only [h₃]) (by linarith only [h₄])

def sx (i : Fin 4) : ℝ := if i.val = 0 then -2 else if i.val = 1 then 6 else if i.val = 2 then 17 else 23
def sy (i : Fin 4) : ℝ := if i.val = 0 then 0 else if i.val = 3 then 13 else 8

theorem test_compatible {L : ℝ} (h : 0 ≤ L) (hh : 1 ≤ L) :
    (experiment sx sy L h).Compatible := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [experiment, sx, sy, Real.dist_eq] <;> linarith

theorem test_formula {L : ℝ} (h : 0 ≤ L) (hh : 1 ≤ L) :
    2 * (experiment sx sy L h).radius 0 = min (4 * L) (8 * L - 8) ∧
    2 * (experiment sx sy L h).radius 20 = min (6 * L) (6 * L - 5) := by
  constructor
  · have he := reduce sx sy 0 0 1 (by intro k; fin_cases k <;> norm_num [sx,Real.dist_eq])
      L h (test_compatible h hh)
    norm_num [sx,sy,Real.dist_eq] at he
    exact he
  · have he := reduce sx sy 20 ⟨2, by decide⟩ ⟨3, by decide⟩ (by intro k; fin_cases k <;> norm_num [sx,Real.dist_eq])
      L h (test_compatible h hh)
    norm_num [sx,sy,Real.dist_eq] at he
    rw [min_eq_right (by linarith : 6 * L - 5 ≤ 6 * L)]
    exact he

theorem two_reversals :
    let r := fun (L : ℝ) (h : 0 ≤ L) => (experiment sx sy L h).radius
    r 1 (by norm_num) 0 < r 1 (by norm_num) 20 ∧
    r 2 (by norm_num) 20 < r 2 (by norm_num) 0 ∧
    r 3 (by norm_num) 0 < r 3 (by norm_num) 20 := by
  have h₁ := test_formula (L := 1) (by norm_num) (by norm_num)
  have h₂ := test_formula (L := 2) (by norm_num) (by norm_num)
  have h₃ := test_formula (L := 3) (by norm_num) (by norm_num)
  norm_num at h₁ h₂ h₃
  dsimp only
  exact ⟨by linarith only [h₁], by linarith only [h₂], by linarith only [h₃]⟩
end
end OneDim
end VCC

namespace VCC
namespace OneDim
noncomputable section
open Finset
variable {A : Type*} [Fintype A] [Nonempty A]
def blur (x y : A → ℝ) (W L : ℝ) (h : 0 ≤ L) : Panel A ℝ :=
  ⟨x, fun i => y i - W, fun i => y i + W, L, h⟩

/-- Uniform padding adds the same constant, even to the formal expression
below the minimum budget at which the reported centers can be interpolated. -/
theorem padding (x y : A → ℝ) (W L : ℝ) (h : 0 ≤ L) (q : ℝ) :
    (blur x y W L h).radius q = (experiment x y L h).radius q + W := by
  let D := experiment x y L h
  let E := blur x y W L h
  have hu : E.upper q = D.upper q + W := by
    apply le_antisymm
    · obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' univ_nonempty (fun i => y i + L * dist (x i) q)
      change D.upper q = _ at hi
      have hv : E.upper q ≤ y i + W + L * dist (x i) q := E.upper_le q i
      linarith only [hi,hv]
    · apply le_inf'
      intro i _
      have hv : D.upper q ≤ y i + L * dist (x i) q := D.upper_le q i
      change _ ≤ y i + W + L * dist (x i) q
      linarith only [hv]
  have hl : E.lower q = D.lower q - W := by
    apply le_antisymm
    · apply sup'_le
      intro i _
      have hv : y i - L * dist (x i) q ≤ D.lower q := D.lower_ge q i
      change y i - W - L * dist (x i) q ≤ _
      linarith only [hv]
    · obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' univ_nonempty (fun i => y i - L * dist (x i) q)
      change D.lower q = _ at hi
      have hv : y i - W - L * dist (x i) q ≤ E.lower q := E.lower_ge q i
      linarith only [hi,hv]
  change E.radius q = D.radius q + W
  rw [Panel.radius, Panel.radius, hu, hl]
  ring

theorem compatible_centers_limit (x y : A → ℝ) (p q W : ℝ) :
    ∃ F G : ℝ → ℝ,
      (∀ L (h : 0 ≤ L), (experiment x y L h).Compatible →
        F L = (blur x y W L h).radius p ∧ G L = (blur x y W L h).radius q) ∧
      (∀ t u v w : ℝ, 0 < t → t < u → u < v → v < w →
        F t < G t → G u < F u → F v < G v → G w < F w → False) := by
  obtain ⟨f,g,hf,hg⟩ := one_dimensional_limit x y p q
  refine ⟨fun t => f t + W, fun t => g t + W, ?_, ?_⟩
  · intro L h hc
    dsimp only
    rw [padding, padding, (hf L h hc).1, (hf L h hc).2]
    exact ⟨rfl,rfl⟩
  · intro t u v w ht hu hv hw h₁ h₂ h₃ h₄
    dsimp only at h₁ h₂ h₃ h₄
    exact hg t u v w ht hu hv hw (by linarith only [h₁])
      (by linarith only [h₂]) (by linarith only [h₃]) (by linarith only [h₄])
end
end OneDim
end VCC
