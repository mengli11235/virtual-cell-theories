import Binary
namespace Budget
noncomputable section
open Finset
variable {G : Type*} [Fintype G] [Nonempty G]
def paired (s : G → ℕ → ℝ) (a b : G) := two (fun i => s a i - s b i)

omit [Fintype G] [Nonempty G] in
theorem column_gap (s : G → ℕ → ℝ) (a b : G) {i n : ℕ} (hi : i ≤ n) :
    s a i - s b i ≤ cost (paired s a b) n := by
  have h := (shift_bounds (paired s a b) 0 hi).1
  have k := (shift_bounds (paired s a b) 1 hi).2
  change 0 ≤ shift (paired s a b) i - (s a i - s b i) at h
  change shift (paired s a b) i - 0 ≤ _ at k
  linarith only [h,k]

theorem by_columns (s : G → ℕ → ℝ) (n : ℕ) (P : ℝ)
    (hp : ∀ a b, cost (paired s a b) n ≤ P) :
    cost s n ≤ ((n:ℝ)+1)*P := by
  have h (i : ℕ) (hi : i ≤ n) (g : G) : shift s i ≤ s g i + ((i:ℝ)+1)*P := by
    induction i generalizing g with
    | zero =>
      simp only [shift, range_zero, sum_empty, add_zero, Nat.cast_zero, zero_add, one_mul]
      apply sup'_le
      intro a _
      linarith only [column_gap s a g hi, hp a g]
    | succ i ih =>
      rw [shift_succ,add_comm, ← le_sub_iff_add_le]
      apply sup'_le
      intro a _
      push_cast
      linarith only [column_gap s a g hi, hp a g, ih (by omega) a]
  obtain ⟨g,_,hg⟩ := exists_mem_eq_inf' univ_nonempty (fun k => s k n)
  unfold cost
  rw [hg]
  linarith only [h n le_rfl g]

def jump (f : ℕ → ℝ) (n j : ℕ) :=
  if j = 0 then f 0 else if j = n+1 then -f n else f j - f (j-1)

theorem jumps_sum (s : G → ℕ → ℝ) (n : ℕ) :
    cost s n = ∑ j ∈ range (n+2), univ.sup' univ_nonempty (fun g => jump (s g) n j) := by
  rw [sum_range_succ,sum_range_succ']
  have hd : (∑ i ∈ range n, univ.sup' univ_nonempty (fun g => jump (s g) n (i+1))) =
      ∑ i ∈ range n, univ.sup' univ_nonempty (fun g => s g (i+1) - s g i) := by
    apply sum_congr rfl
    intro i hi
    have h : i ≠ n := (mem_range.mp hi).ne
    simp [jump,h]
  have hn : univ.sup' univ_nonempty (fun g => -s g n) =
      -(univ.inf' univ_nonempty (fun g => s g n)) := by
    apply le_antisymm
    · exact sup'_le _ _ fun g _ => neg_le_neg (inf'_le (fun k => s k n) (mem_univ g))
    · obtain ⟨g,_,hg⟩ := exists_mem_eq_inf' univ_nonempty (fun k => s k n)
      rw [hg]
      exact le_sup' (fun k => -s k n) (mem_univ g)
  rw [hd]
  simp only [jump,Nat.succ_ne_zero,if_false,if_true,hn,cost,shift]
  ring

omit [Fintype G] [Nonempty G] in
theorem jump_pair (s : G → ℕ → ℝ) (a b : G) (n j : ℕ) :
    univ.sup' univ_nonempty (fun g => jump (paired s a b g) n j) =
      max (jump (s a) n j - jump (s b) n j) 0 := by
  convert two_sup (fun k => jump (s a) n k - jump (s b) n k) j using 2
  simp only [paired,jump,two]
  split_ifs <;> ring

theorem jump_zero (s : ℕ → ℝ) (n : ℕ) : ∑ j ∈ range (n+2), jump s n j = 0 := by
  rw [sum_range_succ,sum_range_succ']
  have hd : (∑ i ∈ range n, jump s n (i+1)) = ∑ i ∈ range n, (s (i+1)-s i) := by
    apply sum_congr rfl
    intro i hi
    have h : i ≠ n := (mem_range.mp hi).ne
    simp [jump,h]
  rw [hd,sum_range_sub]
  simp [jump]

theorem by_rows (s : G → ℕ → ℝ) (n : ℕ) (P : ℝ)
    (hp : ∀ a b, cost (paired s a b) n ≤ P) :
    cost s n ≤ ((Fintype.card G - 1 : ℕ):ℝ) * P := by
  classical
  let r := Classical.arbitrary G
  let F := univ.erase r
  let u := fun a j => max (jump (s a) n j - jump (s r) n j) 0
  have hj (j : ℕ) : univ.sup' univ_nonempty (fun a => jump (s a) n j)
      ≤ jump (s r) n j + ∑ a ∈ F, u a j := by
    apply sup'_le
    intro a _
    have hb := single_le_sum (s := univ) (f := fun b => u b j)
      (fun b _ => le_max_right _ _) (mem_univ a)
    have he : (∑ b ∈ univ, u b j) = ∑ b ∈ F, u b j := by
      rw [← sum_erase_add _ _ (mem_univ r)]
      simp [F,u]
    rw [he] at hb
    have hu : jump (s a) n j - jump (s r) n j ≤ u a j := le_max_left _ _
    linarith only [hu,hb]
  rw [jumps_sum]
  apply le_trans (sum_le_sum (fun j _ => hj j))
  rw [sum_add_distrib,jump_zero,zero_add,sum_comm]
  have hc : F.card = Fintype.card G - 1 := card_erase_of_mem (mem_univ r)
  have aux (a : G) : (∑ j ∈ range (n+2),u a j) ≤ P := by
    have h := hp a r
    rw [jumps_sum] at h
    simp_rw [jump_pair] at h
    exact h
  apply le_trans (sum_le_sum fun a (_ : a ∈ F) => aux a)
  simp [hc]
end
end Budget
