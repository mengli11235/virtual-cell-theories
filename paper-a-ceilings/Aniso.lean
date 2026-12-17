import Cells

/-!
# Control noise with an arbitrary covariance

Real count noise is not isotropic: its variance changes from gene to gene. Let the noise of
one cell's control profile have covariance `N₁ = R Rᵀ`. With `n` cells per context the noise
of the averaged control has covariance `τ N₁` with `τ = 1 / n`, so that `E ‖F ξ‖² = τ hs (F R)`
and the expected squared error of a linear predictor is

  `grisk τ R F = hs (B - F ∘ A) + τ * hs (F ∘ R)`.

* `grisk_eq`, `grisk_le`: for any `R`, including a singular one (noise confined to a
  subspace), a solution of `F₀ (A Aᵀ + τ R Rᵀ) = B Aᵀ` is optimal;
* `grisk_whiten`, `floor_whiten`: for invertible `R`, whitening the control by `R⁻¹` turns
  the problem into the isotropic one of `Ceiling.Cells` with control `R⁻¹ A`, and does not
  change the noiseless floor;
* `aniso_ceiling`: the optimum is `Σ_k τ / (μ_k + τ) ‖B w_k‖²`, where `μ_k, w_k` are the
  eigenvalues and eigenvectors of `(R⁻¹ A)ᵀ (R⁻¹ A) = Aᵀ N₁⁻¹ A`, the signal-to-noise
  operator of the control. It lies between the floor and
  `floor + τ Σ_{μ_k > 0} ‖B w_k‖² / μ_k`. The `μ_k` do not depend on the number of cells,
  so with `τ = 1 / n` the excess over the noiseless ceiling is again `O(1 / n)`.
-/

namespace Ceiling.Aniso
open LinearMap Module Ceiling.Linear Ceiling.Cells

variable {Z X Y : Type*}
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  (A : Z →ₗ[ℝ] X) (B : Z →ₗ[ℝ] Y) (τ : ℝ)

/-- Expected squared error of `F` when the control noise has covariance `τ R Rᵀ`. -/
noncomputable def grisk (R : X →ₗ[ℝ] X) (F : X →ₗ[ℝ] Y) : ℝ :=
  hs (B - F ∘ₗ A) + τ * hs (F ∘ₗ R)

/-- Normal equation for control noise of covariance `τ R Rᵀ`. -/
def GNormal (R : X →ₗ[ℝ] X) (F₀ : X →ₗ[ℝ] Y) : Prop :=
  F₀ ∘ₗ (A ∘ₗ adjoint A) + τ • (F₀ ∘ₗ (R ∘ₗ adjoint R)) = B ∘ₗ adjoint A

/-- Exact excess risk over a solution of the normal equation, for any `R`. -/
theorem grisk_eq (R : X →ₗ[ℝ] X) {F₀ : X →ₗ[ℝ] Y} (h : GNormal A B τ R F₀)
    (D : X →ₗ[ℝ] Y) :
    grisk A B τ R (F₀ + D) = grisk A B τ R F₀ + (hs (D ∘ₗ A) + τ * hs (D ∘ₗ R)) := by
  unfold grisk
  unfold GNormal at h
  have e1 : B - (F₀ + D) ∘ₗ A = (B - F₀ ∘ₗ A) + -(D ∘ₗ A) := by
    rw [add_comp]; abel
  have e3 : (F₀ + D) ∘ₗ R = F₀ ∘ₗ R + D ∘ₗ R := add_comp _ _ _
  have e2 : (B - F₀ ∘ₗ A) ∘ₗ adjoint A = τ • ((F₀ ∘ₗ R) ∘ₗ adjoint R) := by
    rw [sub_comp, comp_assoc, ← h, comp_assoc]; abel
  rw [e1, e3, hs_add (B - F₀ ∘ₗ A) (-(D ∘ₗ A)), hs_add (F₀ ∘ₗ R) (D ∘ₗ R), hs_neg,
    hsi_neg_right, hsi_comp_right (B - F₀ ∘ₗ A) D A, e2, hsi_smul_left,
    hsi_comp_right (F₀ ∘ₗ R) D R]
  ring

/-- A solution of the normal equation is optimal, for any noise shape `R`. -/
theorem grisk_le (R : X →ₗ[ℝ] X) {F₀ : X →ₗ[ℝ] Y} (h : GNormal A B τ R F₀) (hτ : 0 ≤ τ)
    (F : X →ₗ[ℝ] Y) : grisk A B τ R F₀ ≤ grisk A B τ R F := by
  have e := grisk_eq A B τ R h (F - F₀)
  rw [show F₀ + (F - F₀) = F by abel] at e
  rw [e]
  have h1 := hs_nonneg ((F - F₀) ∘ₗ A)
  have h2 : 0 ≤ τ * hs ((F - F₀) ∘ₗ R) := mul_nonneg hτ (hs_nonneg _)
  linarith

/-- Whitening: the anisotropic problem is the isotropic one for the control `R⁻¹ A`. -/
theorem grisk_whiten (R : X ≃ₗ[ℝ] X) (F : X →ₗ[ℝ] Y) :
    grisk A B τ R.toLinearMap F =
      nrisk (R.symm.toLinearMap ∘ₗ A) B τ (F ∘ₗ R.toLinearMap) := by
  have e : (F ∘ₗ R.toLinearMap) ∘ₗ (R.symm.toLinearMap ∘ₗ A) = F ∘ₗ A := by
    ext z
    simp
  unfold grisk nrisk
  rw [e]

omit [FiniteDimensional ℝ X] in
/-- Whitening does not change which directions are hidden. -/
theorem floor_whiten (R : X ≃ₗ[ℝ] X) : floor (R.symm.toLinearMap ∘ₗ A) B = floor A B := by
  unfold floor
  rw [LinearEquiv.ker_comp]

/-- Headline: with per-cell noise covariance `R Rᵀ` and `τ = 1 / n`, the ceiling is
`Σ_k τ / (μ_k + τ) ‖B w_k‖²` for the eigenpairs of `(R⁻¹ A)ᵀ (R⁻¹ A)`. -/
theorem aniso_ceiling (R : X ≃ₗ[ℝ] X) (hτ : 0 < τ) :
    ∃ (w : OrthonormalBasis (Fin (finrank ℝ Z)) ℝ Z) (μ : Fin (finrank ℝ Z) → ℝ),
      (∀ k, adjoint (R.symm.toLinearMap ∘ₗ A) ((R.symm.toLinearMap ∘ₗ A) (w k)) = μ k • w k) ∧
      (∀ k, 0 ≤ μ k) ∧
      (∀ F : X →ₗ[ℝ] Y, ∑ k, τ / (μ k + τ) * ‖B (w k)‖ ^ 2 ≤ grisk A B τ R.toLinearMap F) ∧
      (∃ F₀ : X →ₗ[ℝ] Y, grisk A B τ R.toLinearMap F₀ = ∑ k, τ / (μ k + τ) * ‖B (w k)‖ ^ 2) ∧
      floor A B ≤ ∑ k, τ / (μ k + τ) * ‖B (w k)‖ ^ 2 ∧
      ∑ k, τ / (μ k + τ) * ‖B (w k)‖ ^ 2 ≤
        floor A B + τ * ∑ k, (if μ k = 0 then 0 else ‖B (w k)‖ ^ 2 / μ k) := by
  set A' := R.symm.toLinearMap ∘ₗ A
  obtain ⟨w, μ, hw⟩ := exists_eigenbasis A'
  obtain ⟨G₀, hN, hval⟩ := exists_optimal A' B τ w μ hw hτ
  have hb := value_bounds A' B τ w μ hw hτ
  rw [floor_whiten A B R] at hb
  refine ⟨w, μ, hw, lam_nonneg A' w μ hw, fun F => ?_, ⟨G₀ ∘ₗ R.symm.toLinearMap, ?_⟩, hb.1, hb.2⟩
  · rw [grisk_whiten, ← hval]
    exact nrisk_le A' B τ hN hτ.le _
  · have e : (G₀ ∘ₗ R.symm.toLinearMap) ∘ₗ R.toLinearMap = G₀ := by
      ext x
      simp
    rw [grisk_whiten, e]
    exact hval

/-- The same formula holds for every orthonormal eigenbasis `w` of `(R⁻¹ A)ᵀ (R⁻¹ A)`,
not only for the one produced by the spectral theorem. -/
theorem aniso_value (R : X ≃ₗ[ℝ] X) (hτ : 0 < τ) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : OrthonormalBasis ι ℝ Z) (μ : ι → ℝ)
    (hw : ∀ k, adjoint (R.symm.toLinearMap ∘ₗ A) ((R.symm.toLinearMap ∘ₗ A) (w k)) = μ k • w k) :
    (∀ F : X →ₗ[ℝ] Y, ∑ k, τ / (μ k + τ) * ‖B (w k)‖ ^ 2 ≤ grisk A B τ R.toLinearMap F) ∧
      ∃ F₀ : X →ₗ[ℝ] Y, grisk A B τ R.toLinearMap F₀ = ∑ k, τ / (μ k + τ) * ‖B (w k)‖ ^ 2 := by
  obtain ⟨G₀, hN, hval⟩ := exists_optimal (R.symm.toLinearMap ∘ₗ A) B τ w μ hw hτ
  refine ⟨fun F => ?_, ⟨G₀ ∘ₗ R.symm.toLinearMap, ?_⟩⟩
  · rw [grisk_whiten, ← hval]
    exact nrisk_le _ B τ hN hτ.le _
  · have e : (G₀ ∘ₗ R.symm.toLinearMap) ∘ₗ R.toLinearMap = G₀ := by
      ext x
      simp
    rw [grisk_whiten, e]
    exact hval

end Ceiling.Aniso
