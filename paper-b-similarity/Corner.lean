import SharpGrid
import TwoTargets

/-! A port attached to three unit cells. Only lengths one and three occur. -/
namespace GridGap.Corner
noncomputable section

/-- A long edge closed by three short edges. -/
def Cell (δ x a b y : ℝ) :=
  Step δ 1 x a ∧ Step δ 1 a b ∧ Step δ 1 b y ∧ Step δ 3 x y

/-- The same edge P-A or P-B may be traversed in either direction. -/
def Tile (δ t : ℝ) := ∃ a p b u x v y r : ℝ,
  Step δ 1 t a ∧ Cell δ p a u x ∧ Cell δ p b v y ∧ Cell δ a p b r

theorem cell_order {δ x a b y : ℝ} (d : δ < 1/2) (h : Cell δ x a b y) :
    (x < a ∧ a < b ∧ b < y ∧ 3-δ ≤ y-x) ∨
    (y < b ∧ b < a ∧ a < x ∧ 3-δ ≤ x-y) := by
  obtain ⟨i,j,k,l⟩ := h
  rcases signed_step l with s|s
  · right
    rcases signed_step i with f|f <;> rcases signed_step j with g|g <;>
      rcases signed_step k with m|m <;> first | exfalso; linarith only [s,f,g,m,d] |
        exact ⟨by linarith,by linarith,by linarith,s.1⟩
  · left
    rcases signed_step i with f|f <;> rcases signed_step j with g|g <;>
      rcases signed_step k with m|m <;> first | exfalso; linarith only [s,f,g,m,d] |
        exact ⟨by linarith,by linarith,by linarith,s.1⟩

theorem pin {δ a p b u x v y r : ℝ} (d : δ < 1/2) (h : Cell δ p a u x)
    (k : Cell δ p b v y) (l : Cell δ a p b r) : |p-3| ≤ δ := by
  have hx := h.2.2.2.2.1
  have hy := k.2.2.2.2.1
  unfold Box at hx hy
  rcases cell_order d l with q|q <;> rcases cell_order d h with s|s <;>
    rcases cell_order d k with t|t <;> apply abs_le.mpr <;>
      constructor <;> linarith only [hx,hy,q,s,t]

theorem decode_tile {δ t : ℝ} (d : δ < 1/2) (h : Tile δ t) :
    ∃ i : Fin 3, |t-level i| ≤ 3*δ := by
  obtain ⟨a,p,b,u,x,v,y,r,ta,f,g,j⟩ := h
  have hp := abs_le.mp (pin d f g j)
  rcases signed_step ta with e|e <;> rcases signed_step j.1 with k|k
  · refine ⟨2,?_⟩
    change |t-5| ≤ 3*δ
    apply abs_le.mpr
    constructor <;> linarith only [hp,e,k]
  · refine ⟨1,?_⟩
    change |t-3| ≤ 3*δ
    apply abs_le.mpr
    constructor <;> linarith only [hp,e,k]
  · refine ⟨1,?_⟩
    change |t-3| ≤ 3*δ
    apply abs_le.mpr
    constructor <;> linarith only [hp,e,k]
  · refine ⟨0,?_⟩
    change |t-1| ≤ 3*δ
    apply abs_le.mpr
    constructor <;> linarith only [hp,e,k]

theorem exact_tile (i : Fin 3) : Tile 0 (level i) := by
  fin_cases i
  · exact ⟨2,3,4,1,0,5,6,5,by norm_num [level,Cell,Step,Box]⟩
  · exact ⟨2,3,4,1,0,5,6,5,by norm_num [level,Cell,Step,Box]⟩
  · exact ⟨4,3,2,5,6,1,0,1,by norm_num [level,Cell,Step,Box]⟩

theorem boundary_tile (s : Bool) : Tile (1/7) (near s) := by
  cases s
  · exact ⟨26/7,20/7,14/7,34/7,6,1,0,6/7,
      by norm_num [near,Cell,Step,Box,abs_div]⟩
  · exact ⟨16/7,22/7,28/7,8/7,0,5,6,36/7,
      by norm_num [near,Cell,Step,Box,abs_div]⟩

end
end GridGap.Corner
