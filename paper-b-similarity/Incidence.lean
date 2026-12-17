import Fixed

/-! Two input distance levels. All radii below are evaluated at L=1. -/
namespace DesignRisk
noncomputable section
open Finset Budget Fixed
variable {X I G : Type*} [PseudoMetricSpace X] [Fintype I] [Nonempty I]

structure Layout (X I G : Type*) [PseudoMetricSpace X] where
  x : I → X
  q : G → X
  e : G → Finset I
  inhabited : ∀ g, (e g).Nonempty
  inside : ∀ g i, i ∈ e g → dist (x i) (q g) = 11
  outside : ∀ g i, i ∉ e g → 13 ≤ dist (x i) (q g)
  apart : ∀ i j, i ≠ j → 2 ≤ dist (x i) (x j)

def RangeOne (y : I → ℝ) := ∀ i, -1 ≤ y i ∧ y i ≤ 1

namespace Layout
variable (D : Layout X I G)
def rad (y : I → ℝ) (g : G) := profile D.x y (D.q g) 1

def gap (y : I → ℝ) (g : G) :=
  (D.e g).sup' (D.inhabited g) y - (D.e g).inf' (D.inhabited g) y

omit [Fintype I] [Nonempty I] in
theorem gap_ge (y : I → ℝ) {g : G} {a b : I} (ha : a ∈ D.e g) (hb : b ∈ D.e g) :
    y b - y a ≤ D.gap y g :=
  sub_le_sub (le_sup' y hb) (inf'_le y ha)

omit [Fintype I] [Nonempty I] in
theorem witnesses (y : I → ℝ) (g : G) :
    ∃ a ∈ D.e g, ∃ b ∈ D.e g, D.gap y g = y b - y a := by
  obtain ⟨a,ha,ea⟩ := exists_mem_eq_inf' (D.inhabited g) y
  obtain ⟨b,hb,eb⟩ := exists_mem_eq_sup' (D.inhabited g) y
  exact ⟨a,ha,b,hb,by rw [gap, ea, eb]⟩

theorem compatible {y : I → ℝ} (hy : RangeOne y) :
    ∃ f, (exactData D.x y 1).Fits f := by
  apply (fit_iff D.x y (by norm_num : (0:ℝ) < 1)).2
  intro a b
  by_cases h : a = b
  · subst b
    simp
  · linarith only [(hy b).2,(hy a).1,D.apart a b h]

theorem radius_formula {y : I → ℝ} (hy : RangeOne y) (g : G) :
    D.rad y g = 11 - D.gap y g / 2 := by
  obtain ⟨i,hi⟩ := D.inhabited g
  have hn : 0 ≤ D.gap y g := by simpa using D.gap_ge y hi hi
  have hd (a : I) : 11 ≤ dist (D.x a) (D.q g) := by
    by_cases ha : a ∈ D.e g
    · exact (D.inside g a ha).ge
    · linarith only [D.outside g a ha]
  apply (contact_iff D.x y (D.q g) (by norm_num : (0:ℝ) < 1) _).2
  constructor
  · intro a b
    unfold bound
    by_cases ha : a ∈ D.e g
    · by_cases hb : b ∈ D.e g
      · linarith only [hd a, hd b, D.gap_ge y ha hb]
      · linarith only [hd a, D.outside g b hb,hn,(hy b).2,(hy a).1]
    · linarith only [D.outside g a ha, hd b, hn, (hy b).2,(hy a).1]
  · obtain ⟨a,ha,b,hb,e⟩ := D.witnesses y g
    exact ⟨a,b,by unfold bound; linarith only [e,D.inside g a ha,D.inside g b hb]⟩

theorem minimum {y : I → ℝ} (hy : RangeOne y) (g : G) : 10 ≤ D.rad y g := by
  obtain ⟨a,_,b,_,e⟩ := D.witnesses y g
  rw [D.radius_formula hy]
  linarith only [(hy a).1,(hy b).2,e]

theorem reference {y : I → ℝ} (hy : RangeOne y) {g : G} {i : I}
    (he : D.e g = {i}) : D.rad y g = 11 := by
  obtain ⟨a,ha,b,hb,e⟩ := D.witnesses y g
  rw [he, mem_singleton] at ha hb
  rw [D.radius_formula hy,e,ha,hb]
  ring
end Layout
end
end DesignRisk
