import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-!
# How many training contexts least squares needs

The expected error of ordinary least squares fitted on `m` independent Gaussian contexts with
`p` regressors is the residual variance times `(m - 1) / (m - p - 1)` (Breiman and Freedman,
Theorem 1.1, taken from the literature). Given that formula, this module proves the
consequences used in the paper.

* `beats_iff`: a residual `E` inflated by `(m - 1) / (m - p - 1)` is below a baseline error
  `T > E` exactly when `m > 1 + p T / (T - E)`;
* `beats_iff_hidden`: with residual `H` and baseline `H + V`, the threshold is
  `m > 1 + p (1 + H / V)`;
* `beats_iff_noise`: with response noise of variance `ν`, it is `m > 1 + p (1 + (H + ν) / V)`;
* `never_beats`: with `V = 0` least squares never beats the baseline;
* `dup_loss`, `dup_minimizers`: duplicating every training record `k ≥ 1` times multiplies the
  empirical loss by `k` and leaves the set of minimizers over any class of predictors unchanged.
-/

namespace Ceiling.Contexts

/-- The general threshold. -/
theorem beats_iff {E T p m : ℝ} (hd : 0 < m - p - 1) (hET : E < T) :
    E * (m - 1) / (m - p - 1) < T ↔ 1 + p * T / (T - E) < m := by
  have hTE : 0 < T - E := sub_pos.2 hET
  rw [div_lt_iff₀ hd]
  constructor
  · intro h
    have : p * T / (T - E) < m - 1 := by
      rw [div_lt_iff₀ hTE]; linarith
    linarith
  · intro h
    have h' : p * T / (T - E) < m - 1 := by linarith
    rw [div_lt_iff₀ hTE] at h'
    linarith

/-- Residual `H`, baseline `H + V`. -/
theorem beats_iff_hidden {H V p m : ℝ} (hd : 0 < m - p - 1) (hV : 0 < V) :
    H * (m - 1) / (m - p - 1) < H + V ↔ 1 + p * (1 + H / V) < m := by
  rw [beats_iff hd (by linarith)]
  have : p * (H + V) / (H + V - H) = p * (1 + H / V) := by
    rw [add_sub_cancel_left]; field_simp; left; ring
  rw [this]

/-- Training responses with noise of variance `ν`: residual `H + ν`, baseline `H + ν + V`. -/
theorem beats_iff_noise {H V ν p m : ℝ} (hd : 0 < m - p - 1) (hV : 0 < V) :
    (H + ν) * (m - 1) / (m - p - 1) < H + ν + V ↔ 1 + p * (1 + (H + ν) / V) < m :=
  beats_iff_hidden hd hV

/-- The inflated residual never falls below the residual. -/
theorem residual_le {E p m : ℝ} (hd : 0 < m - p - 1) (hp : 0 ≤ p) (hE : 0 ≤ E) :
    E ≤ E * (m - 1) / (m - p - 1) := by
  rw [le_div_iff₀ hd]; nlinarith

/-- Without visible variance least squares never beats the baseline. -/
theorem never_beats {H p m : ℝ} (hd : 0 < m - p - 1) (hp : 0 ≤ p) (hH : 0 ≤ H) :
    ¬ H * (m - 1) / (m - p - 1) < H + 0 := by
  rw [add_zero, not_lt]; exact residual_le hd hp hH

section Duplicates
variable {X Y J : Type*} [NormedAddCommGroup Y] [Fintype J] (x : J → X) (y : J → Y)

/-- Empirical squared loss of a predictor on a finite set of training records. -/
noncomputable def loss (F : X → Y) : ℝ := ∑ j, ‖y j - F (x j)‖ ^ 2

/-- Every record repeated `k` times. -/
theorem dup_loss (k : ℕ) (F : X → Y) :
    loss (fun q : Fin k × J => x q.2) (fun q => y q.2) F = k * loss x y F := by
  unfold loss
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Duplicating records leaves the minimizers over any class `S` unchanged. -/
theorem dup_minimizers {k : ℕ} (hk : 0 < k) (S : Set (X → Y)) (F : X → Y) :
    (∀ G ∈ S, loss (fun q : Fin k × J => x q.2) (fun q => y q.2) F ≤
        loss (fun q : Fin k × J => x q.2) (fun q => y q.2) G) ↔
      ∀ G ∈ S, loss x y F ≤ loss x y G := by
  have hk' : (0 : ℝ) < k := Nat.cast_pos.2 hk
  simp only [dup_loss]
  exact forall₂_congr fun G _ => mul_le_mul_left hk'

end Duplicates
end Ceiling.Contexts
