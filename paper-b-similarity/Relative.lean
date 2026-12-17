import Coordinates
import Colour
namespace IntegerSites
noncomputable section
open Budget DesignRisk Fixed Finset
variable {I G : Type*} [Fintype I] [DecidableEq I] [Nonempty I]

theorem anchored {y : I → ℝ} (hy : RangeOne y) (a : I) :
    profile site y (query {a}) 1 = 11 := by
  let D := model (fun _ : Unit => ({a} : Finset I)) (by simp)
  exact D.reference hy (g := ()) (i := a) rfl

theorem relative_iff (e : G → Finset I) (h : ∀ g, 1 ≤ (e g).card ∧ (e g).card ≤ 3)
    (a : I) :
    (model e h).hasColours 2 ↔
    ∃ y : I → ℝ, RangeOne y ∧ (∃ f, (exactData site y 1).Fits f) ∧
      ∀ g, profile site y (query (e g)) 1 - profile site y (query {a}) 1 = -1 := by
  rw [(model e h).bicolour_iff]
  constructor
  · rintro ⟨y,hy,hg⟩
    refine ⟨y,hy,(model e h).compatible hy,fun g => ?_⟩
    rw [anchored hy]
    change (model e h).rad y g - 11 = -1
    rw [hg]
    norm_num
  · rintro ⟨y,hy,_,hg⟩
    refine ⟨y,hy,fun g => ?_⟩
    have ht := hg g
    rw [anchored hy] at ht
    change profile site y (query (e g)) 1 = 10
    linarith only [ht]

theorem relative_no (e : G → Finset I) (h : ∀ g, 1 ≤ (e g).card ∧ (e g).card ≤ 3)
    (a : I) (hn : ¬(model e h).hasColours 2) {y : I → ℝ} (hy : RangeOne y) :
    ∃ g, 1/2 ≤ |profile site y (query (e g)) 1 - profile site y (query {a}) 1 - (-1)| := by
  obtain ⟨g,hg⟩ := (model e h).gap_half hn hy
  refine ⟨g,?_⟩
  rw [anchored hy]
  apply le_trans _ (le_abs_self _)
  change 21 / 2 ≤ profile site y (query (e g)) 1 at hg
  linarith only [hg]

end
end IntegerSites
