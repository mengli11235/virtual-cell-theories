import Links

/-! A path of even length. Just its first step has weight one. -/
namespace GridGap
noncomputable section

def tone (x : ℝ) : Fin 3 :=
  ⟨(⌊x⌋ / 2 % 3).toNat,by omega⟩

theorem floor_diff {x y : ℝ} {k : ℤ} (h : x-y=k) : ⌊x⌋-⌊y⌋ = k := by
  rw [show x=y+k by linarith,Int.floor_add_intCast]
  ring

theorem floor_step {x y : ℝ} {k : ℤ} (h : Step 0 (k:ℝ) x y) :
    ⌊x⌋-⌊y⌋ = k ∨ ⌊y⌋-⌊x⌋ = k := by
  rcases signed_step h with e|e
  · left
    apply floor_diff
    linarith
  · right
    apply floor_diff
    linarith

theorem two_three {x a y : ℝ} (u : Step 0 3 x a) (v : Step 0 3 a y) :
    tone x = tone y := by
  have f := floor_step (k:=3) (by simpa using u : Step 0 ((3:ℤ):ℝ) x a)
  have g := floor_step (k:=3) (by simpa using v : Step 0 ((3:ℤ):ℝ) a y)
  apply Fin.ext
  simp only [tone]
  omega

theorem one_three {x a y : ℝ} (u : Step 0 1 x a) (v : Step 0 3 a y) :
    tone x ≠ tone y := by
  have f := floor_step (k:=1) (by simpa using u : Step 0 ((1:ℤ):ℝ) x a)
  have g := floor_step (k:=3) (by simpa using v : Step 0 ((3:ℤ):ℝ) a y)
  intro he
  have eq := congrArg Fin.val he
  simp only [tone] at eq
  omega

def Carry : ℕ → ℝ → ℝ → Prop
  | 0,x,y => x=y
  | n+1,x,y => ∃ a b, Step 0 3 x a ∧ Step 0 3 a b ∧ Carry n b y

theorem carry_colour {n : ℕ} {x y : ℝ} (h : Carry n x y) : tone x = tone y := by
  induction n generalizing x with
  | zero =>
    change x=y at h
    rw [h]
  | succ n ih =>
    obtain ⟨a,b,s,t,u⟩ := h
    exact (two_three s t).trans (ih u)

theorem carry_lift (i : Fin 3) (n : ℕ) : Carry n (level i) (level i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hp : ∃ a, Step 0 3 (level i) a ∧ Step 0 3 a (level i) := by
      fin_cases i
      · exact ⟨4,by norm_num [Step,level,Box]⟩
      · exact ⟨0,by norm_num [Step,level,Box]⟩
      · exact ⟨2,by norm_num [Step,level,Box]⟩
    obtain ⟨a,f,g⟩ := hp
    exact ⟨a,level i,f,g,ih⟩

theorem two_targets_iff {V : Type*} (E : V → V → Prop) (extra : V → V → ℕ) :
    (∃ c : V → Fin 3, ∀ i j, E i j → c i ≠ c j) ↔
    (∃ x : V → ℝ, (∀ i, Box (x i)) ∧ ∀ i j, E i j →
      ∃ a b, Step 0 1 (x i) a ∧ Step 0 3 a b ∧ Carry (extra i j) b (x j)) := by
  constructor
  · rintro ⟨c,h⟩
    refine ⟨level ∘ c,fun i => in_box _,?_⟩
    intro i j e
    obtain ⟨a,f,g⟩ := bridge _ _ (h i j e)
    exact ⟨a,level (c j),f,g,carry_lift _ _⟩
  · rintro ⟨x,_,h⟩
    refine ⟨tone ∘ x,?_⟩
    intro i j e
    obtain ⟨a,b,f,g,t⟩ := h i j e
    exact fun eq => one_three f g (Eq.trans eq (carry_colour t).symm)
end
end GridGap
