import Fixed

/-! Three steps that keep a label close to one of three well separated levels. -/
namespace GridGap
noncomputable section

def Box (x : ℝ) := 0 ≤ x ∧ x ≤ 6
def level (i : Fin 3) : ℝ := if i = 0 then 1 else if i = 1 then 3 else 5
def Step (δ w x y : ℝ) := Box x ∧ Box y ∧ abs (|x-y| - w) ≤ δ
def Guard (δ x : ℝ) :=
  ∃ a b c, Step δ 1 x a ∧ Step δ 2 a b ∧ Step δ 6 b c

theorem in_box (i : Fin 3) : Box (level i) := by
  fin_cases i <;> norm_num [Box,level]

theorem separation {i j : Fin 3} (h : i ≠ j) : 2 ≤ |level i - level j| := by
  fin_cases i <;> fin_cases j <;> norm_num [level] at h ⊢

theorem guard_exact (i : Fin 3) : Guard 0 (level i) := by
  fin_cases i
  · exact ⟨2,0,6,by norm_num [Step,Box,level]⟩
  · exact ⟨2,0,6,by norm_num [Step,Box,level]⟩
  · exact ⟨4,6,0,by norm_num [Step,Box,level]⟩

theorem signed_step {δ w x y : ℝ} (h : Step δ w x y) :
    (w-δ ≤ x-y ∧ x-y ≤ w+δ) ∨ (w-δ ≤ y-x ∧ y-x ≤ w+δ) := by
  have e := abs_le.mp h.2.2
  rcases le_total y x with l|l
  · rw [abs_of_nonneg (sub_nonneg.mpr l)] at e
    left
    constructor <;> linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr l)] at e
    right
    constructor <;> linarith

theorem near_end {δ b c : ℝ} (h : Step δ 6 b c) : b ≤ δ ∨ 6-δ ≤ b := by
  rcases signed_step h with hb|hb
  · right
    linarith only [hb.1,h.2.1.1]
  · left
    linarith only [hb.1,h.2.1.2]

theorem next_level {δ a b c : ℝ} (d : δ < 1/7)
    (p : Step δ 2 a b) (q : Step δ 6 b c) :
    |a-2| ≤ 2*δ ∨ |a-4| ≤ 2*δ := by
  have a0 := p.1.1
  have a6 := p.1.2
  have b0 := p.2.1.1
  have b6 := p.2.1.2
  rcases near_end q with l|l <;> rcases signed_step p with h|h
  · left
    apply abs_le.mpr
    constructor <;> linarith
  · exfalso
    linarith
  · exfalso
    linarith
  · right
    apply abs_le.mpr
    constructor <;> linarith

theorem decode {δ x : ℝ} (d : δ < 1/7) (h : Guard δ x) :
    ∃ i : Fin 3, |x-level i| ≤ 3*δ := by
  obtain ⟨a,b,c,h1,h2,h6⟩ := h
  rcases next_level d h2 h6 with l|l <;> have hl := abs_le.mp l <;>
    rcases signed_step h1 with s|s
  · refine ⟨1, ?_⟩
    norm_num [level]
    apply abs_le.mpr
    constructor <;> linarith
  · refine ⟨0, ?_⟩
    norm_num [level]
    apply abs_le.mpr
    constructor <;> linarith
  · refine ⟨2, ?_⟩
    change |x-5| ≤ 3*δ
    apply abs_le.mpr
    constructor <;> linarith
  · refine ⟨1, ?_⟩
    norm_num [level]
    apply abs_le.mpr
    constructor <;> linarith

theorem guard_mono {δ x : ℝ} (d : 0 ≤ δ) (h : Guard 0 x) : Guard δ x := by
  obtain ⟨a,b,c,h1,h2,h6⟩ := h
  exact ⟨a,b,c,⟨h1.1,h1.2.1,h1.2.2.trans d⟩,⟨h2.1,h2.2.1,h2.2.2.trans d⟩,
    h6.1,h6.2.1,h6.2.2.trans d⟩

end
end GridGap
