import Loom

/-! Compile a loom to one family of variables, including all internal vertices. -/
namespace GridGap.Corner
noncomputable section

variable {P H A S : Type*} (D : Loom P H A S)
abbrev Sites (P H A S : Type*) :=
  (P × Fin 9) ⊕ H ⊕ (A × Fin 3) ⊕ (S × Fin 7)

def tileAt (p : P) (i : Fin 9) : Sites P H A S := .inl (p,i)
def hubAt (h : H) : Sites P H A S := .inr (.inl h)
def armAt (a : A) (i : Fin 3) : Sites P H A S := .inr (.inr (.inl (a,i)))
def passAt (s : S) (i : Fin 7) : Sites P H A S := .inr (.inr (.inr (s,i)))

variable {I : Type*}

def squareOn (M : ℝ → I → I → Prop) (x a b y : I) :=
  M 1 x a ∧ M 1 a b ∧ M 1 b y ∧ M 3 x y
def tileOn (M : ℝ → I → I → Prop) (t : Fin 9 → I) :=
  M 1 (t 0) (t 1) ∧ squareOn M (t 2) (t 1) (t 4) (t 5) ∧
  squareOn M (t 2) (t 3) (t 6) (t 7) ∧ squareOn M (t 1) (t 2) (t 3) (t 8)
def armOn (M : ℝ → I → I → Prop) (x : I) (a : Fin 3 → I) (z : I) :=
  M 3 x (a 0) ∧ M 3 (a 0) (a 1) ∧ M 3 (a 1) (a 2) ∧ M 3 (a 2) z
def passOn (M : ℝ → I → I → Prop) (x : I) (v : Fin 7 → I) (y : I) :=
  M 3 x (v 0) ∧ M 3 (v 0) (v 1) ∧ M 1 (v 1) (v 2) ∧ M 3 (v 2) (v 3) ∧
  M 3 (v 3) (v 4) ∧ M 3 (v 4) (v 5) ∧ M 3 (v 5) (v 6) ∧ M 3 (v 6) y

def Pattern (M : ℝ → Sites P H A S → Sites P H A S → Prop) :=
  (∀ p, tileOn M (tileAt p)) ∧
  (∀ a, armOn M (tileAt (D.foot a) 0) (armAt a) (hubAt (D.hub a))) ∧
  (∀ s, passOn M (tileAt (D.left s) 0) (passAt s) (tileAt (D.right s) 0))

variable {δ : ℝ}
theorem tile_values {x : ℝ} (h : Tile δ x) :
    ∃ v : Fin 9 → ℝ, v 0 = x ∧ (∀ i, Box (v i)) ∧ tileOn (Step δ) v := by
  obtain ⟨a,p,b,u,l,w,y,r,h0,f,g,k⟩ := h
  refine ⟨![x,a,p,b,u,l,w,y,r],rfl,?_,h0,f,g,k⟩
  intro i
  fin_cases i
  · exact h0.1
  · exact h0.2.1
  · exact f.1.1
  · exact g.1.2.1
  · exact f.2.1.2.1
  · exact f.2.2.2.2.1
  · exact g.2.1.2.1
  · exact g.2.2.2.2.1
  · exact k.2.2.2.2.1

theorem arm_values {x z : ℝ} (h : Track δ 2 x z) :
    ∃ v : Fin 3 → ℝ, (∀ i, Box (v i)) ∧ armOn (Step δ) x v z := by
  obtain ⟨a,b,f,g,c,t,j,k,ht⟩ := h
  change t=z at ht
  subst t
  refine ⟨![a,b,c],?_,f,g,j,k⟩
  intro i
  fin_cases i
  · exact f.2.1
  · exact g.2.1
  · exact j.2.1

theorem pass_values {x y : ℝ} (h : Pass δ x y) :
    ∃ v : Fin 7 → ℝ, (∀ i, Box (v i)) ∧ passOn (Step δ) x v y := by
  obtain ⟨b,c,d,⟨a,t,f,g,ht⟩,j,k,e,m,u,v,q,l,r,s,hl⟩ := h
  change t=b at ht
  change l=y at hl
  subst t
  subst l
  refine ⟨![a,b,c,d,e,m,q],?_,f,g,j,k,u,v,r,s⟩
  intro i
  fin_cases i
  · exact f.2.1
  · exact g.2.1
  · exact j.2.1
  · exact k.2.1
  · exact u.2.1
  · exact v.2.1
  · exact r.2.1

def LengthFit (δ : ℝ) :=
  ∃ y : Sites P H A S → ℝ, (∀ i, Box (y i)) ∧
    Pattern D (fun w i j => Step δ w (y i) (y j))

theorem assemble (h : Admits D δ) : LengthFit D δ := by
  obtain ⟨x,z,hz,ht,ha,hs⟩ := h
  choose t et bt ft using fun p => tile_values (ht p)
  choose a ba fa using fun i => arm_values (ha i)
  choose v bv fv using fun i => pass_values (hs i)
  let y : Sites P H A S → ℝ := Sum.elim (fun p => t p.1 p.2)
    (Sum.elim z (Sum.elim (fun p => a p.1 p.2) (fun p => v p.1 p.2)))
  refine ⟨y,?_,fun p => ft p,?_,?_⟩
  · rintro (p|h|i|s)
    · exact bt p.1 p.2
    · exact hz h
    · exact ba i.1 i.2
    · exact bv s.1 s.2
  · intro i
    change armOn (Step δ) (t (D.foot i) 0) (a i) (z (D.hub i))
    rw [et]
    exact fa i
  · intro s
    change passOn (Step δ) (t (D.left s) 0) (v s) (t (D.right s) 0)
    rw [et,et]
    exact fv s

theorem disassemble (h : LengthFit D δ) : Admits D δ := by
  obtain ⟨y,hy,ht,ha,hs⟩ := h
  refine ⟨fun p => y (tileAt p 0),fun u => y (hubAt u),fun _ => hy _,?_,?_,?_⟩
  · intro p
    let f : Fin 9 → ℝ := fun i => y (tileAt p i)
    exact ⟨f 1,f 2,f 3,f 4,f 5,f 6,f 7,f 8,ht p⟩
  · intro i
    let f : Fin 3 → ℝ := fun k => y (armAt i k)
    obtain ⟨a,b,c,d⟩ := ha i
    exact ⟨f 0,f 1,a,b,f 2,_,c,d,rfl⟩
  · intro s
    let f : Fin 7 → ℝ := fun k => y (passAt s k)
    obtain ⟨a,b,c,d,e,g,j,k⟩ := hs s
    exact ⟨f 1,f 2,f 3,⟨f 0,f 1,a,b,rfl⟩,c,d,f 4,f 5,e,g,f 6,_,j,k,rfl⟩
end
end GridGap.Corner
