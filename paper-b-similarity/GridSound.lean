import GridSites
import Links

/-! From the actual minimax comparisons on a routed grid to a three colouring. -/
namespace GridGap
noncomputable section
open Budget

variable {I P : Type*}
structure Query (x : I → Point) (i j : I) where
  axis : Bool
  base : Point
  ends : (turn axis (x i) = base ∧ turn axis (x j) = right base) ∨
         (turn axis (x j) = base ∧ turn axis (x i) = right base)

def Chain (M : ℝ → I → I → Prop) : ℕ → I → I → Prop
  | 0, i, j => i = j
  | n+1, i, j => ∃ k, M 0 i k ∧ Chain M n k j

structure Route (N : Net P) (M : ℝ → I → I → Prop) where
  port : P → I
  branch : ∀ p, ∃ a b c, M 1 (port p) a ∧ M 2 a b ∧ M 6 b c
  straight : ∀ p q, N.same p q → Chain M 8 (port p) (port q)
  special : ∀ p q, N.diff p q → ∃ a z b,
    Chain M 3 (port p) a ∧ M 1 a z ∧ M 3 z b ∧ Chain M 3 b (port q)

variable {N : Net P} {M : ℝ → I → I → Prop} {y : I → ℝ} {δ : ℝ}

theorem along (m : ∀ w i j, M w i j → Step δ w (y i) (y j))
    {n : ℕ} {i j : I} (h : Chain M n i j) : Run δ n (y i) (y j) := by
  induction n generalizing i with
  | zero =>
    change i = j at h
    rw [h]
    rfl
  | succ n ih =>
    obtain ⟨k,hk,r⟩ := h
    exact ⟨y k,m _ _ _ hk,ih r⟩

theorem realize_route (R : Route N M) (m : ∀ w i j, M w i j → Step δ w (y i) (y j)) :
    Realizes N δ := by
  refine ⟨y ∘ R.port,?_,fun i j h => along m (R.straight i j h),?_⟩
  · intro p
    obtain ⟨a,b,c,f,g,h⟩ := R.branch p
    exact ⟨y a,y b,y c,m _ _ _ f,m _ _ _ g,m _ _ _ h⟩
  · intro p q h
    obtain ⟨a,z,b,f,g,k,l⟩ := R.special p q h
    exact ⟨y a,y z,y b,along m f,m _ _ _ g,m _ _ _ k,along m l⟩

variable [Fintype I] [Nonempty I] {x : I → Point} {r : I}

def residual (x : I → Point) (y : I → ℝ) (r : I) (w : ℝ) {i j : I} (q : Query x i j) :=
  |profile (site ∘ x) y (centre q.axis q.base) 1 -
   profile (site ∘ x) y (horizontal (x r)) 1 - (-w/2)|

theorem local_iff (hi : Function.Injective x) (hy : ∀ i, Box (y i))
    (miss : ∀ i, x i ≠ right (x r)) (w ε : ℝ) {i j : I} (q : Query x i j) :
    residual x y r w q ≤ ε ↔ Step (2*ε) w (y i) (y j) := by
  rcases q.ends with h|h
  · exact gap_step x hi y hy _ _ i j r h.1 h.2 miss w ε
  · unfold residual
    rw [gap_step x hi y hy _ _ j i r h.1 h.2 miss w ε,Step,Step,abs_sub_comm (y j) (y i)]
    tauto

theorem grid_obstruction (R : Route N M) (no : ¬Colourable N)
    (hi : Function.Injective x) (hy : ∀ i, Box (y i))
    (miss : ∀ i, x i ≠ right (x r))
    (Q : ∀ w i j, M w i j → Query x i j) (ε : ℝ)
    (ok : ∀ w i j (h : M w i j), residual x y r w (Q w i j h) ≤ ε) :
    1/14 ≤ ε := by
  apply robust_no N no
  apply realize_route (y:=y) R
  intro w i j h
  exact (local_iff hi hy miss w ε (Q w i j h)).mp (ok w i j h)

end
end GridGap
