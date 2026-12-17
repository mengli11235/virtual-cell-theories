import Linear
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Matrix.Rank
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Ordinary least squares: deterministic part

A design `X : Matrix (Fin m) (Fin p) ℝ` has one row per training context and one column per
regressor. With `G = Xᵀ X` (`gram X`) and `K = G⁻¹ Xᵀ` (`hatK X`), the OLS coefficients are
`coef X y = G⁻¹ Xᵀ y = K y`.

* `sqLoss_eq`, `coef_le`, `coef_unique`: for invertible `G` the OLS coefficients are the unique
  minimizer of the empirical squared loss (Pythagoras for least squares);
* `coef_model`: with `y = X β + e`, `β̂ - β = G⁻¹ Xᵀ e`;
* `coef_mul`, `predict_mul`: replacing `X` by `X M` for invertible `M` (a change of the
  coordinates of the readout, e.g. whitening) gives the same fitted predictor;
* `not_isUnit_of_lt`: for `m < p` the Gram matrix is never invertible;
* `isUnit_gram_iff`: `G` is invertible iff the columns are linearly independent;
* `inv_gram_diag`: `(G⁻¹)_{jj} = 1 / ‖(I - P_{-j}) x_j‖²`, with `P_{-j}` the orthogonal
  projection onto the span of the other columns;
* `inv_gram_flip`, `inv_gram_flip_off`, `inv_gram_flip_diag`: negating column `j` multiplies
  `(G⁻¹)_{jk}` by `-1` for `k ≠ j` and leaves the diagonal unchanged;
* `hatK_mul_transpose`, `inv_gram_diag_nonneg`, `abs_inv_gram_le`: `K Kᵀ = G⁻¹` (for every `X`,
  with the convention `G⁻¹ = 0` for singular `G`), so `(G⁻¹)_{jj} ≥ 0` and
  `|(G⁻¹)_{jk}| ≤ ((G⁻¹)_{jj} + (G⁻¹)_{kk}) / 2`.
-/

namespace Ceiling.OLS
open Matrix

variable {m p : ℕ}

section Basic
variable (X : Matrix (Fin m) (Fin p) ℝ)

/-- The Gram matrix `Xᵀ X`. -/
def gram : Matrix (Fin p) (Fin p) ℝ := Xᵀ * X

/-- The coefficient map `K = (Xᵀ X)⁻¹ Xᵀ`, so that `β̂ = K y`. -/
noncomputable def hatK : Matrix (Fin p) (Fin m) ℝ := (gram X)⁻¹ * Xᵀ

/-- Ordinary least squares coefficients `(Xᵀ X)⁻¹ Xᵀ y`. -/
noncomputable def coef (y : Fin m → ℝ) : Fin p → ℝ := (gram X)⁻¹ *ᵥ (Xᵀ *ᵥ y)

/-- Empirical squared loss `‖y - X b‖²`. -/
def sqLoss (y : Fin m → ℝ) (b : Fin p → ℝ) : ℝ := (y - X *ᵥ b) ⬝ᵥ (y - X *ᵥ b)

theorem gram_transpose : (gram X)ᵀ = gram X := by
  rw [gram, transpose_mul, transpose_transpose]

theorem inv_gram_transpose : ((gram X)⁻¹)ᵀ = (gram X)⁻¹ := by
  rw [transpose_nonsing_inv, gram_transpose]

theorem inv_gram_symm (j k : Fin p) : (gram X)⁻¹ j k = (gram X)⁻¹ k j := by
  conv_rhs => rw [← inv_gram_transpose X]
  rfl

theorem gram_mulVec (b : Fin p → ℝ) : gram X *ᵥ b = Xᵀ *ᵥ (X *ᵥ b) := by
  rw [gram, mulVec_mulVec]

theorem dotProduct_gram (b : Fin p → ℝ) : b ⬝ᵥ (gram X *ᵥ b) = (X *ᵥ b) ⬝ᵥ (X *ᵥ b) := by
  rw [gram_mulVec, dotProduct_mulVec, vecMul_transpose]

theorem dotProduct_self_nonneg' {n : ℕ} (w : Fin n → ℝ) : 0 ≤ w ⬝ᵥ w :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (w i)

theorem coef_eq_hatK (y : Fin m → ℝ) : coef X y = hatK X *ᵥ y := by
  rw [coef, hatK, mulVec_mulVec]

/-- `G⁻¹ G G⁻¹ = G⁻¹`, also when `G` is singular (then `G⁻¹ = 0`). -/
theorem inv_mul_mul_inv : (gram X)⁻¹ * gram X * (gram X)⁻¹ = (gram X)⁻¹ := by
  by_cases h : IsUnit (gram X).det
  · rw [nonsing_inv_mul _ h, one_mul]
  · rw [nonsing_inv_apply_not_isUnit _ h, zero_mul, zero_mul]

/-- `K Kᵀ = (Xᵀ X)⁻¹` for every design. -/
theorem hatK_mul_transpose : hatK X * (hatK X)ᵀ = (gram X)⁻¹ := by
  rw [hatK, transpose_mul, transpose_transpose, inv_gram_transpose, Matrix.mul_assoc,
    ← Matrix.mul_assoc Xᵀ X, ← gram, ← Matrix.mul_assoc, inv_mul_mul_inv]

theorem inv_gram_eq_sum (j k : Fin p) :
    (gram X)⁻¹ j k = ∑ i, hatK X j i * hatK X k i := by
  rw [← hatK_mul_transpose, mul_apply]
  rfl

theorem inv_gram_diag_eq_sum (j : Fin p) : (gram X)⁻¹ j j = ∑ i, hatK X j i ^ 2 := by
  rw [inv_gram_eq_sum]
  exact Finset.sum_congr rfl fun i _ => (sq _).symm

theorem inv_gram_diag_nonneg (j : Fin p) : 0 ≤ (gram X)⁻¹ j j := by
  rw [inv_gram_diag_eq_sum]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

theorem sq_hatK_le (j : Fin p) (i : Fin m) : hatK X j i ^ 2 ≤ (gram X)⁻¹ j j := by
  rw [inv_gram_diag_eq_sum]
  exact Finset.single_le_sum (f := fun i => hatK X j i ^ 2) (fun i _ => sq_nonneg _)
    (Finset.mem_univ i)

/-- Off-diagonal entries of a Gram inverse are bounded by the mean of the diagonal ones. -/
theorem abs_inv_gram_le (j k : Fin p) :
    |(gram X)⁻¹ j k| ≤ ((gram X)⁻¹ j j + (gram X)⁻¹ k k) / 2 := by
  rw [inv_gram_eq_sum, inv_gram_diag_eq_sum, inv_gram_diag_eq_sum, ← Finset.sum_add_distrib,
    Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  nlinarith [sq_abs (hatK X j i), sq_abs (hatK X k i), sq_nonneg (|hatK X j i| - |hatK X k i|)]

theorem abs_hatK_mul_le (j : Fin p) (i k : Fin m) :
    |hatK X j i * hatK X j k| ≤ (gram X)⁻¹ j j := by
  have h1 := sq_hatK_le X j i
  have h2 := sq_hatK_le X j k
  rw [abs_mul]
  nlinarith [sq_abs (hatK X j i), sq_abs (hatK X j k), sq_nonneg (|hatK X j i| - |hatK X j k|)]

/-- The normal equation `Xᵀ X β̂ = Xᵀ y`. -/
theorem normal_eq (h : IsUnit (gram X).det) (y : Fin m → ℝ) :
    gram X *ᵥ coef X y = Xᵀ *ᵥ y := by
  rw [coef, mulVec_mulVec, mul_nonsing_inv _ h, one_mulVec]

theorem dotProduct_sub_self {n : ℕ} (r d : Fin n → ℝ) (h : r ⬝ᵥ d = 0) :
    (r - d) ⬝ᵥ (r - d) = r ⬝ᵥ r + d ⬝ᵥ d := by
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm d r, h]
  ring

/-- Pythagoras for least squares: the loss of `b` is the OLS loss plus `‖X (b - β̂)‖²`. -/
theorem sqLoss_eq (h : IsUnit (gram X).det) (y : Fin m → ℝ) (b : Fin p → ℝ) :
    sqLoss X y b = sqLoss X y (coef X y) +
      (X *ᵥ (b - coef X y)) ⬝ᵥ (X *ᵥ (b - coef X y)) := by
  set β := coef X y
  set r := y - X *ᵥ β
  set d := X *ᵥ (b - β)
  have hy : y - X *ᵥ b = r - d := by
    simp only [r, d, mulVec_sub]
    abel
  have hrd : r ⬝ᵥ d = 0 := by
    have hr : Xᵀ *ᵥ r = 0 := by
      rw [mulVec_sub, mulVec_mulVec, ← gram, normal_eq X h y, sub_self]
    rw [show d = X *ᵥ (b - β) from rfl, dotProduct_mulVec, ← mulVec_transpose, hr,
      zero_dotProduct]
  unfold sqLoss
  rw [hy]
  exact dotProduct_sub_self r d hrd

/-- OLS minimizes the empirical squared loss. -/
theorem coef_le (h : IsUnit (gram X).det) (y : Fin m → ℝ) (b : Fin p → ℝ) :
    sqLoss X y (coef X y) ≤ sqLoss X y b := by
  rw [sqLoss_eq X h y b]
  linarith [dotProduct_self_nonneg' (X *ᵥ (b - coef X y))]

theorem mulVec_injective_gram (h : IsUnit (gram X).det) : Function.Injective (gram X).mulVec :=
  mulVec_injective_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 h)

/-- For invertible `Xᵀ X` the minimizer is unique. -/
theorem coef_unique (h : IsUnit (gram X).det) (y : Fin m → ℝ) (b : Fin p → ℝ)
    (hb : sqLoss X y b ≤ sqLoss X y (coef X y)) : b = coef X y := by
  rw [sqLoss_eq X h y b] at hb
  have h0 : (X *ᵥ (b - coef X y)) ⬝ᵥ (X *ᵥ (b - coef X y)) = 0 :=
    le_antisymm (by linarith) (dotProduct_self_nonneg' _)
  have hX : X *ᵥ (b - coef X y) = 0 := dotProduct_self_eq_zero.1 h0
  have hG : gram X *ᵥ (b - coef X y) = gram X *ᵥ 0 := by
    simp [gram_mulVec, hX]
  exact sub_eq_zero.1 (mulVec_injective_gram X h hG)

/-- In the model `y = X β + e`, the estimation error is `β̂ - β = (Xᵀ X)⁻¹ Xᵀ e`. -/
theorem coef_model (h : IsUnit (gram X).det) (β : Fin p → ℝ) (e : Fin m → ℝ) :
    coef X (X *ᵥ β + e) = β + (gram X)⁻¹ *ᵥ (Xᵀ *ᵥ e) := by
  rw [coef, mulVec_add, mulVec_add, ← gram_mulVec, mulVec_mulVec, nonsing_inv_mul _ h,
    one_mulVec]

theorem coef_sub (h : IsUnit (gram X).det) (β : Fin p → ℝ) (e : Fin m → ℝ) :
    coef X (X *ᵥ β + e) - β = hatK X *ᵥ e := by
  rw [coef_model X h, add_sub_cancel_left, hatK, mulVec_mulVec]

/-- The OLS prediction at `x₀` as a weighted sum of the training responses. -/
theorem predict_eq_hat (x₀ : Fin p → ℝ) (y : Fin m → ℝ) :
    x₀ ⬝ᵥ coef X y = (hatK X)ᵀ *ᵥ x₀ ⬝ᵥ y := by
  rw [coef_eq_hatK, dotProduct_mulVec, mulVec_transpose]

end Basic

section Equivariance
variable (X : Matrix (Fin m) (Fin p) ℝ) (M : Matrix (Fin p) (Fin p) ℝ)

theorem gram_mul : gram (X * M) = Mᵀ * gram X * M := by
  rw [gram, gram, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

theorem isUnit_gram_mul (h : IsUnit (gram X).det) (hM : IsUnit M.det) :
    IsUnit (gram (X * M)).det := by
  rw [gram_mul, det_mul, det_mul, det_transpose]
  exact (hM.mul h).mul hM

/-- Changing the coordinates of the regressors by an invertible `M` transforms the OLS
coefficients contravariantly. -/
theorem coef_mul (hM : IsUnit M.det) (y : Fin m → ℝ) :
    coef (X * M) y = M⁻¹ *ᵥ coef X y := by
  have hMt : IsUnit Mᵀ.det := by rwa [det_transpose]
  have e1 : (M⁻¹ * ((gram X)⁻¹ * Mᵀ⁻¹)) * Mᵀ = M⁻¹ * (gram X)⁻¹ := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ hMt, Matrix.mul_one]
  rw [coef, coef, gram_mul, Matrix.mul_inv_rev, Matrix.mul_inv_rev, transpose_mul,
    ← mulVec_mulVec y Mᵀ Xᵀ, mulVec_mulVec, e1, ← mulVec_mulVec]

/-- Equivariance: the fitted predictor does not depend on the coordinates of the readout.
A new regressor `x₀` has coordinates `x₀ ᵥ* M` in the new system. -/
theorem predict_mul (hM : IsUnit M.det) (x₀ : Fin p → ℝ)
    (y : Fin m → ℝ) : (x₀ ᵥ* M) ⬝ᵥ coef (X * M) y = x₀ ⬝ᵥ coef X y := by
  rw [coef_mul X M hM, dotProduct_mulVec, vecMul_vecMul, mul_nonsing_inv _ hM, vecMul_one]

end Equivariance

section Rank

/-- With fewer contexts than regressors least squares is not determined. -/
theorem not_isUnit_of_lt (hmp : m < p) (X : Matrix (Fin m) (Fin p) ℝ) :
    ¬ IsUnit (gram X).det := by
  intro h
  have h1 := rank_of_isUnit (gram X) ((isUnit_iff_isUnit_det _).2 h)
  rw [gram, rank_transpose_mul_self, Fintype.card_fin] at h1
  have h2 := rank_le_height X
  omega

end Rank

section Columns
variable (X : Matrix (Fin m) (Fin p) ℝ)

/-- Column `j` of the design as a vector of the Euclidean space `ℝ^m`. -/
noncomputable def col (j : Fin p) : EuclideanSpace ℝ (Fin m) :=
  (WithLp.equiv 2 (Fin m → ℝ)).symm fun i => X i j

/-- The span of the columns other than `j`. -/
noncomputable def others (j : Fin p) : Submodule ℝ (EuclideanSpace ℝ (Fin m)) :=
  Submodule.span ℝ (Set.range fun k : {k : Fin p // k ≠ j} => col X k)

/-- The residual `(I - P_{-j}) x_j` of column `j` after projection on the other columns. -/
noncomputable def resid (j : Fin p) : EuclideanSpace ℝ (Fin m) :=
  col X j - Ceiling.Linear.proj (others X j) (col X j)

theorem col_apply (j : Fin p) (i : Fin m) : col X j i = X i j := rfl

theorem sum_smul_col (a : Fin p → ℝ) :
    ∑ k, a k • col X k = (WithLp.equiv 2 (Fin m → ℝ)).symm (X *ᵥ a) := by
  ext i
  simp only [col, WithLp.equiv_symm_pi_apply, mulVec, dotProduct]
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [PiLp.smul_apply, WithLp.equiv_symm_pi_apply, smul_eq_mul]
  ring

theorem transpose_mulVec_apply (w : Fin m → ℝ) (k : Fin p) :
    (Xᵀ *ᵥ w) k = inner (col X k) ((WithLp.equiv 2 (Fin m → ℝ)).symm w) := by
  rw [PiLp.inner_apply]
  simp only [mulVec, dotProduct, transpose_apply, col, WithLp.equiv_symm_pi_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem inner_col (j k : Fin p) : (inner (col X j) (col X k) : ℝ) = gram X j k := by
  rw [PiLp.inner_apply, gram, mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [col, WithLp.equiv_symm_pi_apply, RCLike.inner_apply, conj_trivial, transpose_apply]
  ring

theorem mulVec_eq_zero_of_sum (a : Fin p → ℝ) (h : ∑ k, a k • col X k = 0) : X *ᵥ a = 0 := by
  rw [sum_smul_col] at h
  have := congrArg (WithLp.equiv 2 (Fin m → ℝ)) h
  simpa using this

/-- The Gram matrix is invertible exactly when the columns are linearly independent. -/
theorem isUnit_gram_iff : IsUnit (gram X).det ↔ LinearIndependent ℝ (col X) := by
  constructor
  · intro h
    rw [Fintype.linearIndependent_iff]
    intro a ha
    have hXa := mulVec_eq_zero_of_sum X a ha
    have hG : gram X *ᵥ a = gram X *ᵥ 0 := by
      rw [gram_mulVec, hXa, mulVec_zero, mulVec_zero]
    have := mulVec_injective_gram X h hG
    intro k
    rw [this]
    rfl
  · intro h
    rw [← isUnit_iff_isUnit_det, ← mulVec_injective_iff_isUnit]
    intro a b hab
    have hd : gram X *ᵥ (a - b) = 0 := by rw [mulVec_sub, hab, sub_self]
    have h0 : (X *ᵥ (a - b)) ⬝ᵥ (X *ᵥ (a - b)) = 0 := by
      rw [← dotProduct_gram, hd, dotProduct_zero]
    have hX : X *ᵥ (a - b) = 0 := dotProduct_self_eq_zero.1 h0
    have hs : ∑ k, (a - b) k • col X k = 0 := by
      rw [sum_smul_col, hX]
      rfl
    have := Fintype.linearIndependent_iff.1 h (a - b) hs
    funext k
    exact sub_eq_zero.1 (this k)

theorem col_mem_others {j k : Fin p} (hk : k ≠ j) : col X k ∈ others X j :=
  Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩

theorem resid_mem_orthogonal (j : Fin p) : resid X j ∈ (others X j)ᗮ :=
  Submodule.sub_orthogonalProjection_mem_orthogonal (col X j)

/-- The defining property of the residual: `Xᵀ r_j = ‖r_j‖² e_j`, and `r_j = X a` for a
coefficient vector `a` with `a_j = 1`. -/
theorem exists_resid_coeffs (j : Fin p) :
    ∃ a : Fin p → ℝ, a j = 1 ∧ gram X *ᵥ a = Pi.single j (‖resid X j‖ ^ 2) := by
  classical
  have hP : Ceiling.Linear.proj (others X j) (col X j) ∈ others X j :=
    Ceiling.Linear.proj_mem _ _
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hP
  let a : Fin p → ℝ := fun k => if h : k = j then 1 else -c ⟨k, h⟩
  have ha : ∑ k, a k • col X k = resid X j := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ j, resid, ← hc]
    simp only [a, dif_pos, one_smul]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dif_neg k.2, neg_smul]
  refine ⟨a, by simp [a], ?_⟩
  have hXa : X *ᵥ a = WithLp.equiv 2 (Fin m → ℝ) (resid X j) := by
    rw [← ha, sum_smul_col]
    rfl
  rw [gram_mulVec, hXa]
  funext k
  rw [transpose_mulVec_apply]
  simp only [Equiv.symm_apply_apply]
  by_cases hk : k = j
  · subst hk
    rw [Pi.single_eq_same]
    have hr := resid_mem_orthogonal X k
    have hPr : (inner (Ceiling.Linear.proj (others X k) (col X k)) (resid X k) : ℝ) = 0 :=
      Submodule.inner_right_of_mem_orthogonal (Ceiling.Linear.proj_mem _ _) hr
    have hx : col X k = resid X k + Ceiling.Linear.proj (others X k) (col X k) := by
      rw [resid, sub_add_cancel]
    rw [hx, inner_add_left, hPr, add_zero, real_inner_self_eq_norm_sq]
  · rw [Pi.single_eq_of_ne hk]
    exact Submodule.inner_right_of_mem_orthogonal (col_mem_others X hk)
      (resid_mem_orthogonal X j)

/-- The residual of a column is nonzero when the Gram matrix is invertible. -/
theorem resid_ne_zero (h : LinearIndependent ℝ (col X)) (j : Fin p) : resid X j ≠ 0 := by
  intro hr
  obtain ⟨a, ha1, ha⟩ := exists_resid_coeffs X j
  rw [hr, norm_zero, zero_pow two_ne_zero, Pi.single_zero, ← mulVec_zero (gram X)] at ha
  have := mulVec_injective_gram X ((isUnit_gram_iff X).2 h) ha
  rw [this] at ha1
  exact zero_ne_one ha1

/-- The diagonal of the inverse Gram matrix:
`((Xᵀ X)⁻¹)_{jj} = 1 / ‖(I - P_{-j}) x_j‖²`. -/
theorem inv_gram_diag (h : LinearIndependent ℝ (col X)) (j : Fin p) :
    (gram X)⁻¹ j j = 1 / ‖resid X j‖ ^ 2 := by
  have hu := (isUnit_gram_iff X).2 h
  obtain ⟨a, ha1, ha⟩ := exists_resid_coeffs X j
  have hinv : a = (gram X)⁻¹ *ᵥ Pi.single j (‖resid X j‖ ^ 2) := by
    rw [← ha, mulVec_mulVec, nonsing_inv_mul _ hu, one_mulVec]
  have hj : a j = (gram X)⁻¹ j j * ‖resid X j‖ ^ 2 := by
    rw [hinv, mulVec, dotProduct, Finset.sum_eq_single j]
    · rw [Pi.single_eq_same]
    · intro k _ hk
      rw [Pi.single_eq_of_ne hk, mul_zero]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [ha1] at hj
  have hr : ‖resid X j‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (resid_ne_zero X h j))
  field_simp
  linarith

end Columns

section Flip
variable (X : Matrix (Fin m) (Fin p) ℝ)

/-- The signs that negate coordinate `j`. -/
def sgn (j : Fin p) : Fin p → ℝ := fun k => if k = j then -1 else 1

/-- Negate column `j` of the design. -/
noncomputable def flipCol (j : Fin p) : Matrix (Fin m) (Fin p) ℝ := X * diagonal (sgn j)

theorem flipCol_apply (j : Fin p) (i : Fin m) (k : Fin p) :
    flipCol X j i k = if k = j then -X i k else X i k := by
  rw [flipCol, mul_diagonal, sgn]
  split_ifs <;> ring

theorem sgn_mul_self (j k : Fin p) : sgn j k * sgn j k = 1 := by
  unfold sgn
  split_ifs <;> norm_num

theorem diagonal_sgn_mul_self (j : Fin p) : diagonal (sgn j) * diagonal (sgn j) = 1 := by
  rw [diagonal_mul_diagonal]
  have : (fun k => sgn j k * sgn j k) = fun _ => (1 : ℝ) := funext (sgn_mul_self j)
  rw [this]
  rfl

theorem inv_diagonal_sgn (j : Fin p) : (diagonal (sgn j))⁻¹ = diagonal (sgn j) :=
  inv_eq_left_inv (diagonal_sgn_mul_self j)

/-- Negating column `j` conjugates `(Xᵀ X)⁻¹` by the sign matrix. -/
theorem inv_gram_flip (j a b : Fin p) :
    (gram (flipCol X j))⁻¹ a b = sgn j a * sgn j b * (gram X)⁻¹ a b := by
  rw [flipCol, gram_mul, diagonal_transpose, Matrix.mul_inv_rev, Matrix.mul_inv_rev,
    inv_diagonal_sgn, ← Matrix.mul_assoc, mul_diagonal, diagonal_mul]
  ring

theorem inv_gram_flip_diag (j a : Fin p) :
    (gram (flipCol X j))⁻¹ a a = (gram X)⁻¹ a a := by
  rw [inv_gram_flip, sgn_mul_self, one_mul]

theorem inv_gram_flip_off {j k : Fin p} (hk : k ≠ j) :
    (gram (flipCol X j))⁻¹ j k = -(gram X)⁻¹ j k := by
  rw [inv_gram_flip]
  simp [sgn, hk]

end Flip

end Ceiling.OLS
