import Assembly
import GridSound
namespace GridGap.Corner
noncomputable section
open Budget

variable {P H A S : Type*} (D : Loom P H A S)
local notation "V" => Sites P H A S

/-- Lift two pointwise hypotheses to all the required edges. -/
theorem pattern_map {F G K : ℝ → V → V → Prop}
    (f : ∀ w i j, F w i j → G w i j → K w i j)
    (h : Pattern D F) (g : Pattern D G) : Pattern D K := by
  have sq {i a b j : V} (s : squareOn F i a b j) (t : squareOn G i a b j) :
      squareOn K i a b j :=
    ⟨f _ _ _ s.1 t.1,f _ _ _ s.2.1 t.2.1,f _ _ _ s.2.2.1 t.2.2.1,f _ _ _ s.2.2.2 t.2.2.2⟩
  refine ⟨?_,?_,?_⟩
  · intro i
    obtain ⟨a,b,c,d⟩ := h.1 i
    obtain ⟨e,l,m,n⟩ := g.1 i
    exact ⟨f _ _ _ a e,sq b l,sq c m,sq d n⟩
  · intro i
    obtain ⟨a,b,c,d⟩ := h.2.1 i
    obtain ⟨e,l,m,n⟩ := g.2.1 i
    exact ⟨f _ _ _ a e,f _ _ _ b l,f _ _ _ c m,f _ _ _ d n⟩
  · intro s
    obtain ⟨a,b,c,d,e,l,m,n⟩ := h.2.2 s
    obtain ⟨u,v,w,x,y,z,p,q⟩ := g.2.2 s
    exact ⟨f _ _ _ a u,f _ _ _ b v,f _ _ _ c w,f _ _ _ d x,
      f _ _ _ e y,f _ _ _ l z,f _ _ _ m p,f _ _ _ n q⟩

structure Drawing where
  x : V → Point
  inj : Function.Injective x
  ref : V
  missing : ∀ i, x i ≠ right (x ref)
  layout : Pattern D (fun _ i j => Nonempty (Query x i j))

variable [Fintype P] [Fintype H] [Fintype A] [Fintype S] [Nonempty P] (L : Drawing D)

def Compares (ε : ℝ) :=
  ∃ y : V → ℝ, (∀ i, Box (y i)) ∧
    (∃ f, (exactData (site ∘ L.x) y 1).Fits f) ∧
    Pattern D (fun w i j => ∀ q : Query L.x i j, residual L.x y L.ref w q ≤ ε)

theorem comparison_iff (ε : ℝ) : Compares D L ε ↔ Admits D (2*ε) := by
  constructor
  · rintro ⟨y,hy,_,hw⟩
    apply disassemble D
    refine ⟨y,hy,pattern_map D ?_ L.layout hw⟩
    rintro w i j ⟨q⟩ h
    exact (local_iff L.inj hy L.missing w ε q).mp (h q)
  · intro h
    obtain ⟨y,hy,hw⟩ := assemble D h
    refine ⟨y,hy,grid_compatible L.x L.inj y hy,pattern_map D ?_ L.layout hw⟩
    intro w i j _ s q
    exact (local_iff L.inj hy L.missing w ε q).mpr s

def Best (ε : ℝ) := IsLeast {t : ℝ | 0 ≤ t ∧ Compares D L t} ε

theorem grid_dichotomy (ho : Sides D) :
    (Paint D ∧ Best D L 0) ∨ (¬Paint D ∧ Best D L (1/14)) := by
  by_cases h : Paint D
  · left
    refine ⟨h,⟨le_rfl,?_⟩,fun _ ht => ht.1⟩
    rw [comparison_iff,mul_zero]
    exact lift_paint D h
  · right
    refine ⟨h,⟨by norm_num,?_⟩,?_⟩
    · rw [comparison_iff,show (2:ℝ)*(1/14)=1/7 by norm_num]
      exact saturate D ho
    · intro t ht
      exact no_below D h ((comparison_iff D L t).mp ht.2)

theorem below_iff {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε < 1/14) :
    Compares D L ε ↔ Paint D := by
  constructor
  · intro h
    exact recover_paint D (by linarith only [h1]) ((comparison_iff D L ε).mp h)
  · intro h
    have e : Compares D L 0 := by
      rw [comparison_iff,mul_zero]
      exact lift_paint D h
    obtain ⟨y,hy,hf,hs⟩ := e
    exact ⟨y,hy,hf,pattern_map D (fun _ _ _ _ t q => (t q).trans h0) hs hs⟩
end
end GridGap.Corner
