import Guard
namespace GridGap
noncomputable section

def Run (δ : ℝ) : ℕ → ℝ → ℝ → Prop
  | 0, x, y => x = y
  | n+1, x, y => ∃ z, Step δ 0 x z ∧ Run δ n z y

def Switch (δ x y : ℝ) := ∃ a m b,
  Run δ 3 x a ∧ Step δ 1 a m ∧ Step δ 3 m b ∧ Run δ 3 b y

theorem run_exact (x : ℝ) (hx : Box x) (n : ℕ) : Run 0 n x x := by
  induction n with
  | zero => rfl
  | succ n h => exact ⟨x,⟨hx,hx,by norm_num⟩,h⟩

theorem run_bound {δ x y : ℝ} {n : ℕ} (h : Run δ n x y) :
    |x-y| ≤ (n:ℝ)*δ := by
  induction n generalizing x with
  | zero =>
    change x = y at h
    simp [h]
  | succ n ih =>
    obtain ⟨z,s,t⟩ := h
    have hs : |x-z| ≤ δ := by simpa using s.2.2
    push_cast
    linarith only [abs_sub_le x z y,hs,ih t]

theorem bridge (i j : Fin 3) (h : i ≠ j) :
    ∃ m, Step 0 1 (level i) m ∧ Step 0 3 m (level j) := by
  fin_cases i <;> fin_cases j <;> norm_num [level] at h ⊢
  · exact ⟨0,by norm_num [Step,Box]⟩
  · exact ⟨2,by norm_num [Step,Box]⟩
  · exact ⟨4,by norm_num [Step,Box]⟩
  · exact ⟨2,by norm_num [Step,Box]⟩
  · exact ⟨4,by norm_num [Step,Box]⟩
  · exact ⟨6,by norm_num [Step,Box]⟩

theorem switch_exact {i j : Fin 3} (h : i ≠ j) : Switch 0 (level i) (level j) := by
  obtain ⟨m,a,b⟩ := bridge i j h
  exact ⟨level i,m,level j,run_exact _ (in_box i) 3,a,b,run_exact _ (in_box j) 3⟩

theorem switch_bound {δ x y : ℝ} (h : Switch δ x y) : 2-8*δ ≤ |x-y| := by
  obtain ⟨a,m,b,ha,h1,h3,hb⟩ := h
  have ax : |a-x| ≤ 3*δ := by rw [abs_sub_comm]; simpa using run_bound ha
  have yb : |y-b| ≤ 3*δ := by rw [abs_sub_comm]; simpa using run_bound hb
  have ma : |m-a| ≤ 1+δ := by rw [abs_sub_comm]; linarith only [(abs_le.mp h1.2.2).2]
  linarith only [(abs_le.mp h3.2.2).1,ma,ax,yb,abs_sub_le m a b,
    abs_sub_le a x b,abs_sub_le x y b]

theorem keep {δ x y : ℝ} {i j : Fin 3} (d : δ < 1/7)
    (hx : |x-level i| ≤ 3*δ) (hy : |y-level j| ≤ 3*δ) (h : Run δ 8 x y) :
    i = j := by
  have bound : |x-y| ≤ 8*δ := by simpa using run_bound h
  rw [abs_sub_comm] at hx
  by_contra he
  linarith only [abs_sub_le (level i) x (level j),abs_sub_le x y (level j),
    separation he,hx,hy,bound,d]

theorem change_colour {δ x y : ℝ} {i j : Fin 3} (d : δ < 1/7)
    (hx : |x-level i| ≤ 3*δ) (hy : |y-level j| ≤ 3*δ) (h : Switch δ x y) :
    i ≠ j := by
  rintro rfl
  rw [abs_sub_comm] at hy
  linarith only [abs_sub_le x (level i) y,hx,hy,switch_bound h,d]

structure Net (P : Type*) where
  same : P → P → Prop
  diff : P → P → Prop

variable {P : Type*} (N : Net P)

def Colourable := ∃ c : P → Fin 3,
  (∀ i j, N.same i j → c i = c j) ∧ (∀ i j, N.diff i j → c i ≠ c j)
def Realizes (δ : ℝ) := ∃ x : P → ℝ, (∀ i, Guard δ (x i)) ∧
  (∀ i j, N.same i j → Run δ 8 (x i) (x j)) ∧
  (∀ i j, N.diff i j → Switch δ (x i) (x j))

theorem exact_lift (hc : Colourable N) : Realizes N 0 := by
  obtain ⟨c,eq,ne⟩ := hc
  refine ⟨fun i => level (c i),fun _ => guard_exact _,?_,fun i j h => switch_exact (ne i j h)⟩
  intro i j h
  change Run 0 8 (level (c i)) (level (c j))
  rw [eq i j h]
  exact run_exact _ (in_box _) _

theorem round {δ : ℝ} (d : δ < 1/7) (h : Realizes N δ) : Colourable N := by
  obtain ⟨x,hx,e,u⟩ := h
  choose c hc using fun i => decode d (hx i)
  exact ⟨c,fun i j h => keep d (hc i) (hc j) (e i j h),
    fun i j h => change_colour d (hc i) (hc j) (u i j h)⟩

theorem zero_iff : Realizes N 0 ↔ Colourable N :=
  ⟨round N (by norm_num),exact_lift N⟩

theorem robust_no (h : ¬ Colourable N) {ε : ℝ} (r : Realizes N (2*ε)) :
    1/14 ≤ ε := by
  by_contra! hs
  exact h (round N (by linarith) r)

end
end GridGap
