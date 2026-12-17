import Links

/-! The threshold is attained, even on arbitrarily long routings. -/
namespace GridGap
noncomputable section
def near (b : Bool) : ℝ := if b then 24/7 else 18/7

theorem near_guard (b : Bool) : Guard (1/7) (near b) := by
  cases b
  · exact ⟨26/7,41/7,0,by norm_num [near,Step,Box,abs_div]⟩
  · exact ⟨16/7,1/7,6,by norm_num [near,Step,Box,abs_div]⟩

theorem sharp_switch : Switch (1/7) (near false) (near true) := by
  refine ⟨15/7,1,27/7,⟨17/7,?_,16/7,?_,15/7,?_,rfl⟩,?_,?_,
    ⟨26/7,?_,25/7,?_,24/7,?_,rfl⟩⟩ <;> norm_num [Step,Box,near,abs_div]

theorem to_hub (b : Bool) : Run (1/7) 4 (near b) 3 := by
  cases b
  · refine ⟨19/7,?_,20/7,?_,3,?_,3,?_,rfl⟩ <;> norm_num [near,Step,Box,abs_div]
  · refine ⟨23/7,?_,22/7,?_,3,?_,3,?_,rfl⟩ <;> norm_num [near,Step,Box,abs_div]

theorem from_hub (b : Bool) : Run (1/7) 4 3 (near b) := by
  cases b
  · refine ⟨3,?_,20/7,?_,19/7,?_,18/7,?_,rfl⟩ <;> norm_num [near,Step,Box,abs_div]
  · refine ⟨3,?_,22/7,?_,23/7,?_,24/7,?_,rfl⟩ <;> norm_num [near,Step,Box,abs_div]

theorem run_add {m n : ℕ} {δ x y z : ℝ}
    (p : Run δ m x y) (q : Run δ n y z) : Run δ (n+m) x z := by
  induction m generalizing x with
  | zero =>
    change x=y at p
    rw [p]
    exact q
  | succ k ih =>
    obtain ⟨a,f,g⟩ := p
    exact ⟨a,f,ih g⟩

variable {P : Type*} (N : Net P)
def Oriented := ∃ b : P → Bool, ∀ i j, N.diff i j → b i = false ∧ b j = true

theorem sharp_upper (h : Oriented N) : Realizes N (1/7) := by
  obtain ⟨b,hb⟩ := h
  refine ⟨near ∘ b,fun i => near_guard _,fun i j _ => run_add (to_hub (b i)) (from_hub (b j)),?_⟩
  intro i j e
  simp only [Function.comp_apply,(hb i j e).1,(hb i j e).2]
  exact sharp_switch

def Optimal (ε : ℝ) := 0 ≤ ε ∧ Realizes N (2*ε) ∧
  ∀ t : ℝ, 0 ≤ t → Realizes N (2*t) → ε ≤ t

theorem sharp_dichotomy (h : Oriented N) :
    (Colourable N ∧ Optimal N 0) ∨ (¬Colourable N ∧ Optimal N (1/14)) := by
  by_cases hc : Colourable N
  · left
    refine ⟨hc,le_rfl,?_,fun _ ht _ => ht⟩
    rw [mul_zero]
    exact exact_lift N hc
  · right
    refine ⟨hc,by norm_num,?_,fun _ _ r => robust_no N hc r⟩
    rw [show (2:ℝ)*(1/14)=1/7 by norm_num]
    exact sharp_upper N h
end
end GridGap
