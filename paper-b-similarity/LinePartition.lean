import Fixed

/-! A path with two pairs of prescribed end lengths realizes a signed partition. -/
namespace LinePartition
noncomputable section

def Inside (S x : ℝ) := 0 ≤ x ∧ x ≤ 2*S
def Walk (S : ℝ) : List ℝ → ℝ → ℝ → Prop
  | [], x, y => x = y ∧ Inside S x
  | a::l, x, y => Inside S x ∧ ∃ z, |z-x| = a ∧ Walk S l z y

def Signed : List ℝ → ℝ → Prop
  | [], t => t = 0
  | a::l, t => 0 ≤ a ∧ (Signed l (t-a) ∨ Signed l (t+a))

variable {S x y z : ℝ} {l : List ℝ}

theorem start (h : Walk S l x y) : Inside S x := by
  cases l with
  | nil => exact h.2
  | cons => exact h.1

theorem split (l k : List ℝ) : Walk S (l ++ k) x y ↔ ∃ z, Walk S l x z ∧ Walk S k z y := by
  induction l generalizing x with
  | nil =>
    constructor
    · intro h
      exact ⟨x,⟨rfl,start h⟩,h⟩
    · rintro ⟨z,⟨e,_⟩,h⟩
      exact e.symm ▸ h
  | cons a l ih =>
    rw [List.cons_append,Walk]
    constructor
    · rintro ⟨hx,u,hu,h⟩
      obtain ⟨v,f,g⟩ := ih.mp h
      exact ⟨v,⟨hx,u,hu,f⟩,g⟩
    · rintro ⟨v,⟨hx,u,hu,f⟩,g⟩
      exact ⟨hx,u,hu,ih.mpr ⟨v,f,g⟩⟩

theorem pin {a b : ℝ} (ha : Inside S a) (hb : Inside S b) (hz : Inside S z)
    (h : |b-a| = 2*S) (g : |z-b| = S) : z = S := by
  unfold Inside at *
  rcases le_total a b with e|e
  · rw [abs_of_nonneg (sub_nonneg.mpr e)] at h
    rw [abs_of_nonpos (by linarith : z-b ≤ 0)] at g
    linarith
  · rw [abs_of_nonpos (sub_nonpos.mpr e)] at h
    rw [abs_of_nonneg (by linarith : 0 ≤ z-b)] at g
    linarith

theorem signed_of_walk (h : Walk S l x y) : Signed l (y-x) := by
  induction l generalizing x with
  | nil =>
    change x = y ∧ _ at h
    exact sub_eq_zero.mpr h.1.symm
  | cons a l ih =>
    obtain ⟨_,z,hz,h⟩ := h
    unfold Signed
    refine ⟨hz ▸ abs_nonneg _,?_⟩
    rcases le_total x z with e|e
    · rw [abs_of_nonneg (sub_nonneg.mpr e)] at hz
      left
      rw [show y-x-a=y-z by linarith]
      exact ih h
    · rw [abs_of_nonpos (sub_nonpos.mpr e)] at hz
      right
      rw [show y-x+a=y-z by linarith]
      exact ih h

theorem walk_of_signed (pos : ∀ a ∈ l, 0 ≤ a)
    (lo : l.sum ≤ x) (hi : x+l.sum ≤ 2*S) (h : Signed l (y-x)) : Walk S l x y := by
  induction l generalizing x with
  | nil =>
    simp only [List.sum_nil,add_zero] at lo hi
    change y-x=0 at h
    exact ⟨(sub_eq_zero.mp h).symm,lo,hi⟩
  | cons a l ih =>
    rw [List.sum_cons] at lo hi
    have pl : ∀ b ∈ l, 0 ≤ b := fun b hb => pos b (List.mem_cons_of_mem a hb)
    have ns : 0 ≤ l.sum := List.sum_nonneg pl
    obtain ⟨ha,hp⟩ := h
    refine ⟨⟨by linarith,by linarith⟩,?_⟩
    rcases hp with p|p
    · refine ⟨x+a,by simpa using abs_of_nonneg ha,ih pl (by linarith) (by linarith) ?_⟩
      rw [show y-(x+a) = y-x-a by ring]
      exact p
    · refine ⟨x-a,by rw [show x-a-x= -a by ring,abs_neg,abs_of_nonneg ha],
        ih pl (by linarith) (by linarith) ?_⟩
      rw [show y-(x-a)=y-x+a by ring]
      exact p

theorem partition_iff (pos : ∀ a ∈ l, 0 ≤ a) (sum : l.sum = S) :
    (∃ u v, Walk S (2*S :: S :: (l ++ [S,2*S])) u v) ↔ Signed l 0 := by
  have s : 0 ≤ S := sum ▸ List.sum_nonneg pos
  constructor
  · rintro ⟨u,v,hu,a,hua,ha,b,hab,hb⟩
    have first := pin hu ha (start hb) hua hab
    obtain ⟨c,p,hc,d,hcd,hd,w,hdw,_,hw⟩ := (split l [S,2*S]).mp hb
    rw [abs_sub_comm] at hdw hcd
    have last := pin hw hd hc hdw hcd
    have e := signed_of_walk p
    rwa [first,last,sub_self] at e
  · intro h
    have h0 : Inside S 0 := ⟨le_rfl,by linarith⟩
    have h2 : Inside S (2*S) := ⟨by linarith,le_rfl⟩
    have h1 : Inside S S := ⟨s,by linarith⟩
    have m : Walk S l S S := walk_of_signed pos sum.le (by linarith) (by rwa [sub_self])
    refine ⟨0,0,h0,2*S,?_,h2,S,?_,(split l [S,2*S]).mpr
      ⟨S,m,h1,2*S,?_,h2,0,?_,rfl,h0⟩⟩
    all_goals first | rw [abs_of_nonneg (by linarith)] <;> linarith
                    | rw [abs_of_nonpos (by linarith)]; linarith

end
end LinePartition
