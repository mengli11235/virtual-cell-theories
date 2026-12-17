import Joint
namespace Budget
noncomputable section
open Finset

def step (a i : ℕ) : ℝ := if a ≤ i then 1 else 0
def unitAt (a j : ℕ) : ℝ := if j = a then 1 else 0

theorem step_jump {a n : ℕ} (ha : a ≤ n+1) (j : ℕ) (hj : j ≤ n+1) :
    jump (step a) n j = unitAt a j - unitAt (n+1) j := by
  simp only [jump,step,unitAt]
  split_ifs <;> first | omega | norm_num

theorem steps_pair {G : Type*} {n : ℕ} (k : G → ℕ) (hk : ∀ g, k g ≤ n+1) (a b : G) :
    cost (paired (fun g => step (k g)) a b) n ≤ 1 := by
  rw [jumps_sum]
  apply le_trans (b := ∑ j ∈ range (n+2), unitAt (k a) j)
  · apply sum_le_sum
    intro j hj
    have hi : j ≤ n+1 := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [jump_pair]
    rw [step_jump (hk a) j hi, step_jump (hk b) j hi]
    simp only [unitAt]
    split_ifs <;> norm_num
  · simp [unitAt,show k a < n+2 by have := hk a; omega]

def start (m n : ℕ) (g : Fin (m+1)) :=
  if g.val < min m (n+1) then g.val else n+1

theorem starts (m n : ℕ) (g : Fin (m+1)) : start m n g ≤ n+1 := by
  unfold start
  split <;> omega

theorem steps_joint (m n : ℕ) :
    cost (fun g => step (start m n g)) n = ((min m (n+1) : ℕ) : ℝ) := by
  rw [jumps_sum]
  let r := min m (n+1)
  have bound : r ≤ n+1 := min_le_right _ _
  have e (j : ℕ) (hj : j ∈ range (n+2)) :
      univ.sup' univ_nonempty (fun g => jump (step (start m n g)) n j) =
      if j < r then (1 : ℝ) else 0 := by
    have hi := Nat.le_of_lt_succ (mem_range.mp hj)
    apply le_antisymm
    · apply sup'_le
      intro g _
      rw [step_jump (starts m n g) j hi]
      change unitAt (if g.val < r then g.val else n+1) j - unitAt (n+1) j ≤ _
      simp only [unitAt]
      split_ifs <;> first | omega | norm_num
    · by_cases h : j < r
      · have a : j < m+1 := by have : r ≤ m := min_le_left _ _; omega
        let g : Fin (m+1) := ⟨j,a⟩
        apply le_trans _ (le_sup' (fun g => jump (step (start m n g)) n j) (mem_univ g))
        rw [step_jump (starts m n g) j hi]
        have ht : start m n g = j := if_pos h
        simp [ht,unitAt,h,show j ≠ n+1 by omega]
      · let g : Fin (m+1) := ⟨m,Nat.lt_succ_self _⟩
        apply le_trans _ (le_sup' (fun g => jump (step (start m n g)) n j) (mem_univ g))
        rw [step_jump (starts m n g) j hi]
        have ht : start m n g = n+1 := if_neg (not_lt.mpr (min_le_left m (n+1)))
        simp [ht,h]
  rw [sum_congr rfl e, ← sum_filter]
  have he : (range (n+2)).filter (fun j => j < r) = range r := by
    ext j
    simp only [mem_filter,mem_range]
    omega
  rw [he]
  simp [r]

theorem sharp_joint (m n : ℕ) :
    ∃ s : Fin (m+1) → ℕ → ℝ, cost s n = ((min m (n+1) : ℕ) : ℝ) ∧
      ∀ a b, cost (paired s a b) n ≤ 1 :=
  ⟨_,steps_joint m n, steps_pair (start m n) (starts m n)⟩
end
end Budget
