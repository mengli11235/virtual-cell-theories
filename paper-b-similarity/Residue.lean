import Corner

/-! Propagation modulo six, including a track with one short step. -/
namespace GridGap.Corner
noncomputable section

/-- n pairs of consecutive edges, each of weight three. -/
def Track (δ : ℝ) : ℕ → ℝ → ℝ → Prop
  | 0,x,y => x=y
  | n+1,x,y => ∃ a b, Step δ 3 x a ∧ Step δ 3 a b ∧ Track δ n b y

/-- The sole short edge is the third of eight. -/
def Pass (δ x y : ℝ) := ∃ a m b,
    Track δ 1 x a ∧ Step δ 1 a m ∧ Step δ 3 m b ∧ Track δ 2 b y

theorem pair_shift {δ x a y : ℝ} (u : Step δ 3 x a) (v : Step δ 3 a y) :
    ∃ k : ℤ, |x-y-6*k| ≤ 2*δ := by
  rcases signed_step u with p|p <;> rcases signed_step v with q|q
  · refine ⟨1,?_⟩
    norm_num
    apply abs_le.mpr
    constructor <;> linarith
  · refine ⟨0,?_⟩
    norm_num
    apply abs_le.mpr
    constructor <;> linarith
  · refine ⟨0,?_⟩
    norm_num
    apply abs_le.mpr
    constructor <;> linarith
  · refine ⟨-1,?_⟩
    norm_num
    apply abs_le.mpr
    constructor <;> linarith

theorem track_shift {δ x y : ℝ} {n : ℕ} (h : Track δ n x y) :
    ∃ k : ℤ, |x-y-6*k| ≤ 2*n*δ := by
  induction n generalizing x with
  | zero =>
    change x=y at h
    exact ⟨0,by simp [h]⟩
  | succ n ih =>
    obtain ⟨a,b,s,t,u⟩ := h
    obtain ⟨i,hi⟩ := pair_shift s t
    obtain ⟨j,hj⟩ := ih u
    refine ⟨i+j,?_⟩
    push_cast
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp hi,abs_le.mp hj]

theorem span (i j : Fin 3) : |level i - level j| ≤ 4 := by
  fin_cases i <;> fin_cases j <;> norm_num [level]

theorem same_hub {δ x y z : ℝ} {i j : Fin 3} (d : δ < 1/7)
    (hx : |x-level i| ≤ 3*δ) (hy : |y-level j| ≤ 3*δ)
    (a : Track δ 2 x z) (b : Track δ 2 y z) : i = j := by
  obtain ⟨k,hk⟩ := track_shift a
  obtain ⟨l,hl⟩ := track_shift b
  norm_num at hk hl
  have hd : ((k:ℝ) + 1 ≤ l) ∨ k=l ∨ ((l:ℝ)+1 ≤ k) := by
    exact_mod_cast (show k+1 ≤ l ∨ k=l ∨ l+1 ≤ k by omega)
  have hq := abs_le.mp (span i j)
  rcases hd with f|f|f
  · exfalso
    linarith only [f,hq,d,abs_le.mp hx,abs_le.mp hy,abs_le.mp hk,abs_le.mp hl]
  · subst l
    by_contra hn
    have hs := separation hn
    rcases le_total (level i) (level j) with e|e
    · rw [abs_of_nonpos (sub_nonpos.mpr e)] at hs
      linarith only [hs,d,abs_le.mp hx,abs_le.mp hy,abs_le.mp hk,abs_le.mp hl]
    · rw [abs_of_nonneg (sub_nonneg.mpr e)] at hs
      linarith only [hs,d,abs_le.mp hx,abs_le.mp hy,abs_le.mp hk,abs_le.mp hl]
  · exfalso
    linarith only [f,hq,d,abs_le.mp hx,abs_le.mp hy,abs_le.mp hk,abs_le.mp hl]

theorem special {δ x y : ℝ} {i j : Fin 3} (d : δ < 1/7)
    (hx : |x-level i| ≤ 3*δ) (hy : |y-level j| ≤ 3*δ) (h : Pass δ x y) : i ≠ j := by
  rintro rfl
  obtain ⟨a,m,b,s,t,u,v⟩ := h
  obtain ⟨k,hk⟩ := track_shift s
  obtain ⟨l,hl⟩ := track_shift v
  norm_num at hk hl
  have hd : ((k:ℝ) + l ≤ -1) ∨ (k:ℝ)+l=0 ∨ 1 ≤ (k:ℝ)+l := by
    exact_mod_cast (show k+l ≤ -1 ∨ k+l=0 ∨ 1 ≤ k+l by omega)
  rcases hd with f|f|f <;> rcases signed_step t with p|p <;> rcases signed_step u with q|q <;>
    linarith only [p,q,f,d,abs_le.mp hx,abs_le.mp hy,abs_le.mp hk,abs_le.mp hl]

theorem track_exact (i : Fin 3) (n : ℕ) : Track 0 n (level i) (level i) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,b,s,t,h⟩ := carry_lift i 1
    change b = level i at h
    subst b
    exact ⟨a,level i,s,t,ih⟩

theorem pass_exact {i j : Fin 3} (h : i ≠ j) : Pass 0 (level i) (level j) := by
  obtain ⟨m,s,t⟩ := bridge i j h
  exact ⟨level i,m,level j,track_exact _ _,s,t,track_exact _ _⟩

theorem track_boundary (s : Bool) : Track (1/7) 2 (near s) 3 := by
  cases s
  · refine ⟨40/7,20/7,?_,?_,6,3,?_,?_,rfl⟩ <;>
      norm_num [near,Step,Box,abs_div]
  · refine ⟨2/7,22/7,?_,?_,0,3,?_,?_,rfl⟩ <;> norm_num [near,Step,Box,abs_div]

theorem pass_boundary : Pass (1/7) (near false) (near true) := by
  refine ⟨16/7,8/7,28/7,⟨38/7,16/7,?_,?_,rfl⟩,?_,?_,
    6/7,26/7,?_,?_,4/7,24/7,?_,?_,rfl⟩ <;> norm_num [near,Step,Box,abs_div]
end
end GridGap.Corner
