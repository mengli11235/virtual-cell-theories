import RobustGrid

/-! The two copies of the corner inside a coarse grid cell. Slot zero is the port. -/
namespace GridGap.Corner
noncomputable section
def offset (vertical : Bool) (i : Fin 9) : Point :=
  turn vertical (![ (4,0),(4,1),(4,2),(5,2),(3,1),(3,2),(5,3),(4,3),(5,1) ] i)

def shift (z u : Point) : Point := (8*z.1+u.1,8*z.2+u.2)
def slot (z : Point) (v : Bool) (i : Fin 9) : Point := shift z (offset v i)

def Adj (a b : Point) := (b = right a ∨ a = right b) ∨
    (b.swap = right a.swap ∨ a.swap = right b.swap)

theorem unit_edges (v : Bool) :
    tileOn (fun _ => Adj) (offset v) := by
  cases v <;> unfold tileOn squareOn <;> repeat' apply And.intro
  all_goals unfold Adj; decide

theorem offset_bounds : ∀ (v : Bool) (i : Fin 9),
    0 ≤ (offset v i).1 ∧ (offset v i).1 < 8 ∧ 0 ≤ (offset v i).2 ∧ (offset v i).2 < 8 := by
  decide

theorem interior : ∀ (v : Bool) (i : Fin 9), i ≠ 0 →
    0 < (offset v i).1 ∧ 0 < (offset v i).2 := by
  decide

set_option maxRecDepth 4096 in
set_option maxHeartbeats 900000 in
theorem offset_unique : ∀ (v w : Bool) (i j : Fin 9),
    offset v i = offset w j → v=w ∧ i=j := by
  decide

theorem no_overlap {z u : Point} {v w : Bool} {i j : Fin 9}
    (h : slot z v i = slot u w j) : z=u ∧ v=w ∧ i=j := by
  have a := offset_bounds v i
  have b := offset_bounds w j
  simp only [slot,shift,Prod.mk.injEq] at h
  exact ⟨Prod.ext (by omega) (by omega),offset_unique v w i j (Prod.ext (by omega) (by omega))⟩

theorem off_lines (z : Point) (v : Bool) {i : Fin 9} (hi : i ≠ 0) :
    (slot z v i).1 % 8 ≠ 0 ∧ (slot z v i).2 % 8 ≠ 0 := by
  have a := offset_bounds v i
  have b := interior v i hi
  simp only [slot,shift]
  omega
end
end GridGap.Corner
