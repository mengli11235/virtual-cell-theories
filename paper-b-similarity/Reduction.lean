import RobustGrid

/-! Port colourings and colourings of the graph before subdivision. -/
namespace GridGap.Corner
noncomputable section
variable {P H A S V : Type*} (D : Loom P H A S)

def Together (p q : P) := ∃ a b, D.foot a = p ∧ D.foot b = q ∧ D.hub a = D.hub b

/-- The owner of each port is the endpoint reached without crossing a special passage.
Isolated vertices can be discarded before constructing the routing. -/
structure Subdivision (V : Type*) where
  owner : P → V
  rep : V → P
  section_eq : ∀ v, owner (rep v) = v
  joints : ∀ a b, D.hub a = D.hub b → owner (D.foot a) = owner (D.foot b)
  joined : ∀ p, Relation.EqvGen (Together D) p (rep (owner p))

variable (T : Subdivision D V)

def Original := ∃ c : V → Fin 3, ∀ s, c (T.owner (D.left s)) ≠ c (T.owner (D.right s))

theorem const_on {c : P → Fin 3} (h : ∀ a b, D.hub a = D.hub b →
    c (D.foot a) = c (D.foot b)) {i j : P} (p : Relation.EqvGen (Together D) i j) :
    c i = c j := by
  induction p with
  | rel _ _ e =>
    obtain ⟨a,b,rfl,rfl,hab⟩ := e
    exact h a b hab
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jk => exact ih.trans jk

theorem transfer : Paint D ↔ Original D T := by
  constructor
  · rintro ⟨c,h,k⟩
    refine ⟨c ∘ T.rep,fun s e => k s ?_⟩
    exact (const_on D h (T.joined _)).trans (e.trans (const_on D h (T.joined _)).symm)
  · rintro ⟨c,h⟩
    exact ⟨c ∘ T.owner,fun a b e => congrArg c (T.joints a b e),h⟩

variable [Fintype P] [Fintype H] [Fintype A] [Fintype S] [Nonempty P] (L : Drawing D)

theorem robust_reduction (o : Sides D) :
    (Original D T ∧ Best D L 0) ∨ (¬Original D T ∧ Best D L (1/14)) := by
  rw [← transfer D T]
  exact grid_dichotomy D L o

theorem decision {ε : ℝ} (a : 0 ≤ ε) (b : ε < 1/14) :
    Compares D L ε ↔ Original D T :=
  (below_iff D L a b).trans (transfer D T)

end
end GridGap.Corner
