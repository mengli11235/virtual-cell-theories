import Joint
import Synthesis

/-! Representations in zero-sum coordinates, with the number of knots prescribed.
The scalar statistic is the negative type diversity of Wu, Bryant and Tupper.
Rows in a subproblem may be selected with repetition. -/
namespace Representation
noncomputable section
open Finset Budget VCC.Realization
variable {G U : Type*}

def total (A : G → ℕ → ℝ) (n : ℕ) (g : G) := ∑ j ∈ range (n+2), A g j

def negative [Fintype G] [Nonempty G] (A : G → ℕ → ℝ) (n : ℕ) :=
  (∑ j ∈ range (n+2), univ.sup' univ_nonempty (fun g => A g j)) -
    univ.inf' univ_nonempty (total A n)

theorem zero_form [Fintype G] [Nonempty G] (s : G → ℕ → ℝ) (n : ℕ) :
    negative (fun g => jump (s g) n) n = cost s n := by
  have h : total (fun g => jump (s g) n) n = fun _ => 0 :=
    funext fun g => jump_zero (s g) n
  rw [negative,h,jumps_sum]
  simp

def cumulative (u : ℕ → ℝ) (i : ℕ) := ∑ j ∈ range (i+1), u j

def table (t : ℕ → ℝ) (A : G → ℕ → ℝ) (g : G) := integral t (cumulative (A g))

theorem recover {n : ℕ} (t : ℕ → ℝ) (ht : ∀ i ≤ n, t i < t (i+1))
    (A : G → ℕ → ℝ) (ha : ∀ g, total A n g = 0) (g : G) (j : ℕ) (hj : j < n+2) :
    jump (slopes t (table t A) g) n j = A g j := by
  have hs (i : ℕ) (hi : i ≤ n) : slopes t (table t A) g i = cumulative (A g) i := by
    unfold slopes slope table integral
    rw [sum_range_succ,add_sub_cancel_left,mul_div_cancel_right₀ _ (sub_pos.mpr (ht i hi)).ne']
  unfold jump
  split_ifs with h h'
  · rw [hs 0 (by omega)]
    simp [cumulative,h]
  · rw [hs n le_rfl,h']
    have e := ha g
    unfold total at e
    rw [sum_range_succ] at e
    unfold cumulative
    linarith only [e]
  · rw [hs j (by omega),hs (j-1) (by omega)]
    unfold cumulative
    rw [sum_range_succ, Nat.sub_add_cancel (by omega : 1 ≤ j), add_sub_cancel_left]

theorem all_subtables [Fintype U] [Nonempty U] {n : ℕ} (t : ℕ → ℝ)
    (ht : ∀ i ≤ n, t i < t (i+1)) (A : G → ℕ → ℝ)
    (ha : ∀ g, total A n g = 0) (f : U → G) :
    cost (slopes t (table t A ∘ f)) n = negative (A ∘ f) n := by
  have h : total (A ∘ f) n = fun _ => 0 := funext (fun i => ha (f i))
  rw [jumps_sum, negative,h]
  have he : univ.inf' univ_nonempty (fun _ : U => (0:ℝ)) = 0 := by simp
  rw [he,sub_zero]
  apply sum_congr rfl
  intro j hj
  have hv : (fun i => jump (slopes t (table t A ∘ f) i) n j) =
      fun i => (A ∘ f) i j := funext fun i => recover t ht A ha (f i) j (mem_range.mp hj)
  rw [hv]

theorem realization {m n : ℕ} (t : ℕ → ℝ)
    (ht : ∀ i ≤ n, t i < t (i+1)) (hp : ∀ i ≤ n+1, 0 < t i ∧ t i ≤ 1)
    (A : G → ℕ → ℝ) (ha : ∀ g, total A n g = 0) (f : Fin (m+1) → G) (H : ℝ) :
    negative (A ∘ f) n ≤ H ↔
      ∃ (x : Budget.Index m n → Plane) (q : Fin (m+1) → Plane),
        (∀ i, |x i 0| ≤ H) ∧ (∀ g, q g 0 = 0) ∧
        (∀ i ≤ n+1, (exactData x (fun a => x a 0) (t i)).Fits (fun z => z 0)) ∧
        Matches x (fun i => x i 0) q t (table t A ∘ f) n := by
  rw [← all_subtables t ht A ha f]
  exact plane_iff ht hp
end
end Representation
