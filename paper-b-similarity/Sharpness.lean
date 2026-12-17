import Variation
import Realization

/-!
# Matching order in a bounded Euclidean family
For n interior samples and two endpoints in [1,2], define one fixed training
panel with distances at most 32 and n+1 alternating gaps of size (n+1)⁻².
-/
namespace VCC
namespace Sharpness
noncomputable section
open Realization Ranking
variable (n : ℕ)
def step := 1 / ((n : ℝ) + 1)
def offset (i : ℕ) := (i : ℝ) * step n
def sc (i : Fin (n+2)) := 1 + offset n i.val

theorem step_pos : 0 < step n := by unfold step; positivity

theorem step_mul : ((n:ℝ) + 1) * step n = 1 :=
  mul_div_cancel₀ _ (by positivity)

theorem offset_end : offset n (n+1) = 1 := by
  simpa [offset] using step_mul n

theorem offset_inc (i : ℕ) : inc (offset n) i = step n := by
  simp only [inc, offset, Nat.cast_add, Nat.cast_one]
  ring

theorem step_le : step n ≤ 1 := by
  have h : 1 ≤ (n:ℝ)+1 := by simp
  exact (le_mul_of_one_le_left (step_pos n).le h).trans (step_mul n).le

theorem sc_mono {i j : Fin (n+2)} (h : i < j) :
    step n ≤ sc n j - sc n i := by
  have ht : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from h)
  unfold sc offset
  linarith only [mul_le_mul_of_nonneg_right ht (step_pos n).le]

def zig (g : Fin 2) (i : ℕ) := if i % 2 = g.val then (step n)^2 else 0

def design : Design 1 (Fin (n+2)) where
  s := sc n
  cap := 2
  gap := (step n)^2
  a g j := zig n g j.val
  pos := pow_pos (step_pos n) _
  one j := by unfold sc offset; exact le_add_of_nonneg_right (by have := step_pos n; positivity)
  bound j := by
    have h : (j.val : ℝ) ≤ (n : ℝ)+1 := by exact_mod_cast (show j.val ≤ n+1 by omega)
    unfold sc offset
    linarith only [mul_le_mul_of_nonneg_right h (step_pos n).le, step_mul n]
  sep j k h := by
    rcases lt_or_gt_of_ne h with h' | h'
    · rw [sub_sq_comm]
      exact pow_le_pow_left₀ (step_pos n).le (sc_mono n h') _
    · exact pow_le_pow_left₀ (step_pos n).le (sc_mono n h') _
  scores g j := by
    unfold zig
    split <;> simp [sq_nonneg]

def data := (design n).panel 1 zero_le_one
def query (g : Fin 2) := (design n).target g

theorem design_bound : (design n).R ≤ 8 := by
  have he := pow_le_pow_left₀ (step_pos n).le (step_le n) 2
  change (2:ℝ)^2 + step n ^ 2 + 1 + 2 ≤ 8
  linarith only [he]

theorem near (g k : Fin 2) :
    dist (query n k) (query n g) ≤ 3 * (design n).R := by
  have h := (design n).R_pos
  fin_cases g <;> fin_cases k <;>
    simp [query, Design.target, Design.posY, plane_dist, Real.sqrt_sq_eq_abs,
          abs_of_pos h, abs_mul] <;> linarith

theorem bounded (g : Fin 2) (i : Design.Anchor 1 (Fin (n+2))) :
    dist ((data n).x i) (query n g) ≤ 32 := by
  obtain ⟨k,j,b⟩ := i
  refine (dist_triangle _ (query n k) _).trans ?_
  have hu : dist ((data n).x (k,j,b)) (query n k) ≤ (design n).R :=
    ((design n).local_dist k j b).le.trans ((design n).r_le j)
  linarith only [near n g k, design_bound n, hu]

theorem grid_radius (g : Fin 2) (i : ℕ) (hi : i < n+2) :
    curve (data n) (query n g) (offset n i) =
      (design n).base (1 + offset n i) + zig n g i := by
  have hn : 0 ≤ offset n i := mul_nonneg (Nat.cast_nonneg i) (step_pos n).le
  rw [curve_eq _ _ _ hn]
  exact (design n).radius_formula g ⟨i,hi⟩

theorem alternating (i : ℕ) (hi : i ≤ n) :
    Flip (curve (data n) (query n 0)) (curve (data n) (query n 1))
      (offset n) ((step n)^2) i := by
  unfold Flip
  have ha : i < n+2 := by omega
  have hb : i+1 < n+2 := by omega
  rw [grid_radius n 0 i ha, grid_radius n 1 i ha, grid_radius n 0 _ hb, grid_radius n 1 _ hb]
  rcases (show i % 2 = 0 ∨ i % 2 = 1 by omega) with h | h
  · have ht : (i+1) % 2 = 1 := by omega
    right
    simp [zig, h, ht]
  · have ht : (i+1) % 2 = 0 := by omega
    left
    simp [zig, h, ht]

theorem lower_construction :
    (data n).Compatible ∧
    (∀ g i, dist ((data n).x i) (query n g) ≤ 32) ∧
    offset n 0 = 0 ∧ offset n (n+1) = 1 ∧
    (∀ i ≤ n, 0 < inc (offset n) i) ∧
    ∀ i ≤ n, Flip (curve (data n) (query n 0)) (curve (data n) (query n 1))
      (offset n) ((1 / ((n : ℝ) + 1))^2) i := by
  exact ⟨((design n).compatible_iff _ _).mpr le_rfl, bounded n, by simp [offset],
    offset_end n, fun i _ => by rw [offset_inc]; exact step_pos n, alternating n⟩

/-- The corresponding upper bound for *any* grid with the same span and distance cap. -/
theorem upper_all {A X : Type*} [PseudoMetricSpace X] [Fintype A] [Nonempty A]
    (D : Panel A X) (x y : X)
    (hx : ∀ i, dist (D.x i) x ≤ 32) (hy : ∀ i, dist (D.x i) y ≤ 32)
    {s : ℕ → ℝ} {e : ℝ} (he : 0 < e) (width : s (n+1) - s 0 ≤ 1)
    (hgrid : ∀ i ≤ n, 0 < inc s i)
    (halt : ∀ i ≤ n, Flip (curve D x) (curve D y) s e i) :
    e * (n : ℝ)^2 ≤ 16 := by
  linarith only [width, panel_reversal_bound D x y hx hy he hgrid halt]

end
end Sharpness
end VCC
