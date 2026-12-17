import Synthesis
namespace Budget
noncomputable section
open Finset
def two (v : ℕ → ℝ) (g : Fin 2) (i : ℕ) := if g.val = 0 then v i else 0

theorem two_sup (v : ℕ → ℝ) (i : ℕ) :
    univ.sup' univ_nonempty (fun g => two v g i) = max (v i) 0 := by
  apply le_antisymm
  · apply sup'_le
    intro g _
    fin_cases g <;> simp [two]
  · apply max_le
    · exact le_sup' (fun g => two v g i) (mem_univ 0)
    · exact le_sup' (fun g => two v g i) (mem_univ 1)

theorem two_inf (v : ℕ → ℝ) (i : ℕ) :
    univ.inf' univ_nonempty (fun g => two v g i) = min (v i) 0 := by
  apply le_antisymm
  · apply le_min
    · exact inf'_le (fun g => two v g i) (mem_univ 0)
    · exact inf'_le (fun g => two v g i) (mem_univ 1)
  · apply le_inf'
    intro g _
    fin_cases g <;> simp [two]

theorem two_jump (v : ℕ → ℝ) (i : ℕ) :
    univ.sup' univ_nonempty (fun g => two v g (i+1) - two v g i) = max (v (i+1) - v i) 0 := by
  convert two_sup (fun j => v (j+1) - v j) i using 2
  unfold two
  split <;> simp

theorem two_variation (v : ℕ → ℝ) (n : ℕ) :
    2 * cost (two v) n =
      |v 0| + (∑ i ∈ range n, |v (i+1) - v i|) + |v n| := by
  unfold cost shift
  rw [two_inf, two_sup]
  simp_rw [two_jump]
  have hx (x : ℝ) : 2 * max x 0 = |x| + x := by
    rcases le_total 0 x with h|h
    · rw [max_eq_left h,abs_of_nonneg h]
      ring
    · rw [max_eq_right h,abs_of_nonpos h]
      ring
  have hy (x : ℝ) : 2 * min x 0 = x - |x| := by
    rcases le_total 0 x with h|h
    · rw [min_eq_right h,abs_of_nonneg h]
      ring
    · rw [min_eq_left h,abs_of_nonpos h]
      ring
  rw [mul_sub,mul_add,hx,hy,Finset.mul_sum]
  simp_rw [hx]
  rw [sum_add_distrib,sum_range_sub v n]
  ring

theorem two_alternating (v : ℕ → ℝ) (n : ℕ)
    (h : ∀ i < n, (v i ≤ 0 ∧ 0 ≤ v (i+1)) ∨ (0 ≤ v i ∧ v (i+1) ≤ 0)) :
    cost (two v) n = ∑ i ∈ range (n+1), |v i| := by
  have he : ∑ i ∈ range n, |v (i+1) - v i| =
      ∑ i ∈ range n, (|v (i+1)| + |v i|) := by
    apply sum_congr rfl
    intro i hi
    rcases h i (mem_range.mp hi) with ⟨a,b⟩|⟨a,b⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr (a.trans b)),abs_of_nonneg b,abs_of_nonpos a]
      ring
    · rw [abs_of_nonpos (sub_nonpos.mpr (b.trans a)),abs_of_nonpos b,abs_of_nonneg a]
      ring
  rw [sum_add_distrib] at he
  have ht := sum_range_sub (fun i => |v i|) n
  rw [sum_sub_distrib] at ht
  rw [sum_range_succ]
  linarith only [two_variation v n, he, ht]

def changes (d : ℕ → ℝ) (n : ℕ) : Prop :=
  ∀ i ≤ n, (d i < 0 ∧ 0 < d (i+1)) ∨ (0 < d i ∧ d (i+1) < 0)

def raw (t d : ℕ → ℝ) (i : ℕ) := t i * d i

theorem sec_sign {t d : ℕ → ℝ} {n : ℕ} (ht : ∀ i ≤ n, t i < t (i+1))
    (hp : ∀ i ≤ n+1, 0 < t i) (hd : changes d n) (i : ℕ) (hi : i ≤ n) :
    let v := slope t (raw t d) i
    ((d i < 0 ∧ 0 < d (i+1) ∧ 0 ≤ v) ∨ (0 < d i ∧ d (i+1) < 0 ∧ v ≤ 0)) ∧
      |v| = (t i * |d i| + t (i+1) * |d (i+1)|) / (t (i+1) - t i) := by
  have h₀ := (hp i (by omega)).le
  have h₁ := (hp (i+1) (by omega)).le
  have h₂ := (sub_pos.mpr (ht i hi)).le
  dsimp only [slope,raw]
  rcases hd i hi with ⟨a,b⟩|⟨a,b⟩
  · have e := div_nonneg (sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos h₀ a.le).trans
        (mul_nonneg h₁ b.le))) h₂
    refine ⟨Or.inl ⟨a,b,e⟩,?_⟩
    rw [abs_of_nonneg e,abs_of_neg a,abs_of_pos b]
    ring
  · have e := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
        ((mul_nonpos_of_nonneg_of_nonpos h₁ b.le).trans (mul_nonneg h₀ a.le))) h₂
    refine ⟨Or.inr ⟨a,b,e⟩,?_⟩
    rw [abs_of_nonpos e,abs_of_pos a,abs_of_neg b]
    ring

theorem exact_alternation {t d : ℕ → ℝ} {n : ℕ} (ht : ∀ i ≤ n, t i < t (i+1))
    (hp : ∀ i ≤ n+1, 0 < t i) (hd : changes d n) :
    cost (slopes t (two (raw t d))) n =
    ∑ i ∈ range (n+1), (t i * |d i| + t (i+1) * |d (i+1)|) / (t (i+1) - t i) := by
  have hh : slopes t (two (raw t d)) = two (slope t (raw t d)) := by
    funext g i
    unfold slopes slope two
    split <;> simp
  rw [hh,two_alternating]
  · exact sum_congr rfl fun i hi => (sec_sign ht hp hd i (Nat.le_of_lt_succ (mem_range.mp hi))).2
  · intro i hi
    rcases (sec_sign ht hp hd i hi.le).1 with ⟨_,a,b⟩|⟨_,a,b⟩ <;>
      rcases (sec_sign ht hp hd (i+1) hi).1 with ⟨c,_,e⟩|⟨c,_,e⟩
    · exact False.elim (not_lt.mpr a.le c)
    · exact Or.inr ⟨b,e⟩
    · exact Or.inl ⟨b,e⟩
    · exact False.elim (not_lt.mpr a.le c)
end
end Budget
