import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# A floor for every predictor

A cell context has a latent state `z`. Its control profile is `A z`; its response to
one fixed perturbation, measured relative to the perturbation's shared effect, is `B z`.
A predictor sees only the control of the new context.

Two contexts `z + u` and `z - u` with `A u = 0` have the same control. Whatever a
predictor `F : X → Y` does (linear or not, trained on any amount of data), its squared
errors on the two contexts add up to `2‖B z - F (A z)‖² + 2‖B u‖²`. The hidden part
`2‖B u‖²` cannot be removed. Summing over a population of such pairs gives the
in-principle floor, the oracle that attains it, and the largest possible improvement
over the shared-effect (mean) baseline, which predicts `0`.
-/

namespace Ceiling.Any
open Finset

section Pair
variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Parallelogram identity with a shared prediction `p`. -/
theorem pair_identity (y v p : Y) :
    ‖y + v - p‖ ^ 2 + ‖y - v - p‖ ^ 2 = 2 * ‖y - p‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
  have h1 : y + v - p = (y - p) + v := by abel
  have h2 : y - v - p = (y - p) - v := by abel
  rw [h1, h2, norm_add_sq_real (y - p) v, norm_sub_sq_real (y - p) v]
  ring

end Pair

section Contexts
variable {Z X Y : Type*} [AddCommGroup Z] [Module ℝ Z] [AddCommGroup X] [Module ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  (A : Z →ₗ[ℝ] X) (B : Z →ₗ[ℝ] Y)

/-- Squared error of the predictor `F` on the context with state `w`. -/
def err (F : X → Y) (w : Z) : ℝ := ‖B w - F (A w)‖ ^ 2

/-- Exact split of the error on a pair of contexts that differ by a hidden direction. -/
theorem pair_error (F : X → Y) (z u : Z) (hu : A u = 0) :
    err A B F (z + u) + err A B F (z - u) = 2 * ‖B z - F (A z)‖ ^ 2 + 2 * ‖B u‖ ^ 2 := by
  unfold err
  rw [map_add, map_sub, map_add A, map_sub A, hu, add_zero, sub_zero]
  exact pair_identity _ _ _

/-- No predictor beats the hidden variance on the pair. -/
theorem pair_floor (F : X → Y) (z u : Z) (hu : A u = 0) :
    2 * ‖B u‖ ^ 2 ≤ err A B F (z + u) + err A B F (z - u) := by
  rw [pair_error A B F z u hu]
  nlinarith [sq_nonneg ‖B z - F (A z)‖]

/-- The floor is attained exactly when the prediction equals the visible response. -/
theorem pair_floor_eq_iff (F : X → Y) (z u : Z) (hu : A u = 0) :
    err A B F (z + u) + err A B F (z - u) = 2 * ‖B u‖ ^ 2 ↔ F (A z) = B z := by
  rw [pair_error A B F z u hu]
  constructor
  · intro h
    have h0 : ‖B z - F (A z)‖ ^ 2 = 0 := by linarith
    have h1 : B z - F (A z) = 0 := by
      have := pow_eq_zero_iff (n := 2) (two_ne_zero) |>.mp h0
      exact norm_eq_zero.mp this
    exact (sub_eq_zero.mp h1).symm
  · intro h
    rw [h, sub_self, norm_zero]
    ring

variable {ι : Type*} (s : Finset ι) (z u : ι → Z)

/-- Total error over a population of context pairs `z j ± u j`. -/
def pairLoss (F : X → Y) : ℝ := ∑ j ∈ s, (err A B F (z j + u j) + err A B F (z j - u j))

/-- Response variance along hidden directions. -/
def hiddenVar : ℝ := ∑ j ∈ s, 2 * ‖B (u j)‖ ^ 2

/-- Response variance along visible directions, relative to the shared effect. -/
def visibleVar : ℝ := ∑ j ∈ s, 2 * ‖B (z j)‖ ^ 2

theorem pairLoss_eq (hu : ∀ j ∈ s, A (u j) = 0) (F : X → Y) :
    pairLoss A B s z u F = ∑ j ∈ s, 2 * ‖B (z j) - F (A (z j))‖ ^ 2 + hiddenVar B s u := by
  unfold pairLoss hiddenVar
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j hj => pair_error A B F (z j) (u j) (hu j hj)

/-- In-principle floor: every predictor of the control, however trained, pays the hidden variance. -/
theorem population_floor (hu : ∀ j ∈ s, A (u j) = 0) (F : X → Y) :
    hiddenVar B s u ≤ pairLoss A B s z u F := by
  rw [pairLoss_eq A B s z u hu F]
  have : 0 ≤ ∑ j ∈ s, 2 * ‖B (z j) - F (A (z j))‖ ^ 2 :=
    sum_nonneg fun j _ => by positivity
  linarith

/-- The floor is attained exactly by predictors that return the visible response. -/
theorem population_floor_eq_iff (hu : ∀ j ∈ s, A (u j) = 0) (F : X → Y) :
    pairLoss A B s z u F = hiddenVar B s u ↔ ∀ j ∈ s, F (A (z j)) = B (z j) := by
  rw [pairLoss_eq A B s z u hu F]
  constructor
  · intro h j hj
    have h0 : ∑ j ∈ s, 2 * ‖B (z j) - F (A (z j))‖ ^ 2 = 0 := by linarith
    have hj0 := (sum_eq_zero_iff_of_nonneg (fun k _ => by positivity)).mp h0 j hj
    have h1 : ‖B (z j) - F (A (z j))‖ = 0 := by
      have : ‖B (z j) - F (A (z j))‖ ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff (n := 2) two_ne_zero |>.mp this
    exact (sub_eq_zero.mp (norm_eq_zero.mp h1)).symm
  · intro h
    have : ∑ j ∈ s, 2 * ‖B (z j) - F (A (z j))‖ ^ 2 = 0 :=
      sum_eq_zero fun j hj => by rw [h j hj, sub_self, norm_zero]; ring
    rw [this, zero_add]

/-- If contexts with equal visible control have equal visible response, an oracle attains the floor. -/
theorem oracle_exists (hu : ∀ j ∈ s, A (u j) = 0)
    (hc : ∀ j ∈ s, ∀ k ∈ s, A (z j) = A (z k) → B (z j) = B (z k)) :
    ∃ F : X → Y, pairLoss A B s z u F = hiddenVar B s u := by
  classical
  let F : X → Y := fun x => if h : ∃ j ∈ s, A (z j) = x then B (z h.choose) else 0
  refine ⟨F, (population_floor_eq_iff A B s z u hu F).mpr fun j hj => ?_⟩
  have h : ∃ k ∈ s, A (z k) = A (z j) := ⟨j, hj, rfl⟩
  simp only [F, dif_pos h]
  exact hc _ h.choose_spec.1 j hj h.choose_spec.2

/-- The shared-effect baseline predicts `0` and pays visible plus hidden variance. -/
theorem baseline_eq (hu : ∀ j ∈ s, A (u j) = 0) :
    pairLoss A B s z u (fun _ => 0) = visibleVar B s z + hiddenVar B s u := by
  rw [pairLoss_eq A B s z u hu]
  simp only [sub_zero, visibleVar]

/-- No predictor improves on the baseline by more than the visible variance. -/
theorem gain_le (hu : ∀ j ∈ s, A (u j) = 0) (F : X → Y) :
    pairLoss A B s z u (fun _ => 0) - pairLoss A B s z u F ≤ visibleVar B s z := by
  rw [baseline_eq A B s z u hu]
  linarith [population_floor A B s z u hu F]

/-- Relative gain over the baseline, with an evaluation-noise term `v` (a variance, so
normally `v ≥ 0`) added to both errors, is at most the visible share of the total. -/
theorem relative_gain_le (hu : ∀ j ∈ s, A (u j) = 0) (F : X → Y) {v : ℝ}
    (hpos : 0 < visibleVar B s z + hiddenVar B s u + v) :
    ((pairLoss A B s z u (fun _ => 0) + v) - (pairLoss A B s z u F + v)) /
        (pairLoss A B s z u (fun _ => 0) + v) ≤
      visibleVar B s z / (visibleVar B s z + hiddenVar B s u + v) := by
  rw [baseline_eq A B s z u hu]
  apply div_le_div_of_nonneg_right _ hpos.le
  linarith [population_floor A B s z u hu F]

end Contexts
end Ceiling.Any
