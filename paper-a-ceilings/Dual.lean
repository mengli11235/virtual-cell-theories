import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# The dual certificate for a small panel

At a violating level, `A` holds the image of a proposal modulo the unobserved coordinates,
`M` holds historical columns independent modulo `A`, and `Λ` satisfies `Λ M = I` and
`Λ A = 0`. If every observed entry moves by at most `ε` and `ε ‖Λ‖_{∞→1} < 1`, then the
perturbed columns `M + D` stay independent modulo `A`, so a model containing both has
dimension at least `#columns(A) + #columns(M)`, and the proposal is excluded.

* `CubeBound Λ κ`: `Λ` maps the cube `[-1, 1]ⁿ` into the `ℓ¹` ball of radius `κ`, that is,
  `‖Λ‖_{∞→1} ≤ κ`;
* `cube_scale`: the bound scales with the sup norm;
* `sum_abs_bound`: the sum of the absolute entries of `Λ` is such a `κ`;
* `dual_certificate`: `(M + D) x + A y = 0` forces `x = 0`;
* `finrank_ge`: a subspace containing the columns of `A` (independent) and of `M + D` has
  dimension at least the total number of columns.
-/

namespace Ceiling.Dual
open Matrix Finset

variable {n a c : Type*} [Fintype n] [Fintype a] [Fintype c] [DecidableEq c]

/-- `‖Λ‖_{∞→1} ≤ κ`. -/
def CubeBound (Λ : Matrix c n ℝ) (κ : ℝ) : Prop :=
  ∀ v : n → ℝ, (∀ r, |v r| ≤ 1) → ∑ k, |(Λ *ᵥ v) k| ≤ κ

omit [DecidableEq c] in
theorem cube_scale {Λ : Matrix c n ℝ} {κ : ℝ} (h : CubeBound Λ κ) (w : n → ℝ) {t : ℝ}
    (ht0 : 0 ≤ t) (ht : ∀ r, |w r| ≤ t) : ∑ k, |(Λ *ᵥ w) k| ≤ κ * t := by
  rcases ht0.eq_or_lt with h0 | hpos
  · subst h0
    have hw : w = 0 := funext fun r => abs_nonpos_iff.1 (ht r)
    simp [hw]
  · have hv : ∀ r, |(t⁻¹ • w) r| ≤ 1 := by
      intro r
      rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hpos]
      exact (inv_mul_le_one₀ hpos).2 (ht r)
    have hb := h _ hv
    rw [mulVec_smul] at hb
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hpos] at hb
    rw [← mul_sum] at hb
    rwa [inv_mul_le_iff₀ hpos, mul_comm] at hb

omit [DecidableEq c] in
/-- The sum of the absolute entries of `Λ` bounds `‖Λ‖_{∞→1}`. -/
theorem sum_abs_bound (Λ : Matrix c n ℝ) : CubeBound Λ (∑ k, ∑ r, |Λ k r|) := by
  intro v hv
  refine sum_le_sum fun k _ => ?_
  calc |(Λ *ᵥ v) k| = |∑ r, Λ k r * v r| := rfl
    _ ≤ ∑ r, |Λ k r * v r| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ r, |Λ k r| := sum_le_sum fun r _ => by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hv r)

/-- Perturbed historical columns stay independent modulo the proposal. -/
theorem dual_certificate {Λ : Matrix c n ℝ} {M D : Matrix n c ℝ} {A : Matrix n a ℝ}
    {κ ε : ℝ} (hΛM : Λ * M = 1) (hΛA : Λ * A = 0) (hD : ∀ r j, |D r j| ≤ ε)
    (hκ : CubeBound Λ κ) (hε : 0 ≤ ε) (hsmall : ε * κ < 1)
    {x : c → ℝ} {y : a → ℝ} (hdep : (M + D) *ᵥ x + A *ᵥ y = 0) : x = 0 := by
  -- apply `Λ`
  have hx : x = -(Λ *ᵥ (D *ᵥ x)) := by
    have h := congrArg (Λ *ᵥ ·) hdep
    simp only [mulVec_add, mulVec_mulVec, Matrix.mul_add, hΛM, hΛA, Matrix.add_mulVec,
      one_mulVec, zero_mulVec, add_zero, mulVec_zero] at h
    rw [← mulVec_mulVec] at h
    linear_combination h
  set s := ∑ j, |x j|
  have hs0 : 0 ≤ s := sum_nonneg fun j _ => abs_nonneg _
  -- each entry of `D x` is at most `ε s`
  have hDx : ∀ r, |(D *ᵥ x) r| ≤ ε * s := by
    intro r
    calc |(D *ᵥ x) r| = |∑ j, D r j * x j| := rfl
      _ ≤ ∑ j, |D r j * x j| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, ε * |x j| := sum_le_sum fun j _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hD r j) (abs_nonneg _)
      _ = ε * s := by rw [mul_sum]
  have hle : s ≤ κ * (ε * s) := by
    have := cube_scale hκ (D *ᵥ x) (mul_nonneg hε hs0) hDx
    calc s = ∑ k, |(Λ *ᵥ (D *ᵥ x)) k| := by
          refine sum_congr rfl fun k _ => ?_
          conv_lhs => rw [hx]
          simp
      _ ≤ κ * (ε * s) := this
  have hs : s = 0 := by nlinarith
  funext j
  exact abs_nonpos_iff.1 ((single_le_sum (fun i _ => abs_nonneg (x i)) (mem_univ j)).trans
    hs.le)

/-- A subspace containing independent columns of `A` and the perturbed columns `M + D` has
dimension at least the number of all these columns. -/
theorem finrank_ge {Λ : Matrix c n ℝ} {M D : Matrix n c ℝ} {A : Matrix n a ℝ}
    {κ ε : ℝ} (hΛM : Λ * M = 1) (hΛA : Λ * A = 0) (hD : ∀ r j, |D r j| ≤ ε)
    (hκ : CubeBound Λ κ) (hε : 0 ≤ ε) (hsmall : ε * κ < 1)
    (hA : ∀ y, A *ᵥ y = 0 → y = 0)
    (W : Submodule ℝ (n → ℝ)) (hWA : ∀ j, Aᵀ j ∈ W) (hWM : ∀ k, (M + D)ᵀ k ∈ W) :
    Fintype.card a + Fintype.card c ≤ Module.finrank ℝ W := by
  classical
  let f : a ⊕ c → (n → ℝ) := Sum.elim (fun j => Aᵀ j) (fun k => (M + D)ᵀ k)
  have hli : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hsum : (M + D) *ᵥ (g ∘ Sum.inr) + A *ᵥ (g ∘ Sum.inl) = 0 := by
      rw [Fintype.sum_sum_type] at hg
      funext r
      have := congrFun hg r
      simp only [f, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, transpose_apply, Pi.zero_apply] at this
      simp only [Pi.add_apply, mulVec, dotProduct, Function.comp_apply, Pi.zero_apply]
      rw [add_comm]
      simpa only [mul_comm] using this
    have hx := dual_certificate hΛM hΛA hD hκ hε hsmall hsum
    have hy : g ∘ Sum.inl = 0 := by
      apply hA
      simpa [hx] using hsum
    intro i
    cases i with
    | inl j => exact congrFun hy j
    | inr k => exact congrFun hx k
  have hmem : ∀ i, f i ∈ W := fun i => by
    cases i with
    | inl j => exact hWA j
    | inr k => exact hWM k
  let fW : a ⊕ c → W := fun i => ⟨f i, hmem i⟩
  have hliW : LinearIndependent ℝ fW := LinearIndependent.of_comp W.subtype hli
  have := hliW.fintype_card_le_finrank
  simpa [Fintype.card_sum] using this

end Ceiling.Dual
