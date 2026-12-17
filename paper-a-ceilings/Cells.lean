import Linear
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# The ceiling when the control is averaged over finitely many cells

Each context contributes `n` cells, so its control is observed as `A z + ξ`, with `ξ`
independent of `z`, mean zero and covariance `τ • 1`, `τ = σ² / n`. For a linear
predictor `F` the expected squared error is

  `nrisk τ F = hs (B - F ∘ A) + τ * hs F`

(the second term is `E ‖F ξ‖²` for isotropic noise, by `hs_eq_sum`). This is ridge
regression at the population level.

Main results:

* `nrisk_eq`, `nrisk_le`, `nrisk_eq_iff`: a predictor satisfying the normal equation
  `F₀ (A Aᵀ + τ) = B Aᵀ` is optimal, and for `τ > 0` it is the unique optimum;
* `exists_optimal`: with `Aᵀ A v_k = λ_k v_k` for an orthonormal basis `v`, the optimum is
  `Σ_k τ / (λ_k + τ) · ‖B v_k‖²`;
* `floor_eq_sum`: the noiseless floor of `Ceiling.Linear` is `Σ_{λ_k = 0} ‖B v_k‖²`;
* `value_bounds`, `value_mono`: the optimum lies between the floor and
  `floor + τ Σ_{λ_k > 0} ‖B v_k‖² / λ_k`, and grows with `τ`. With `τ = σ² / n` the
  excess over the noiseless ceiling is `O(1 / n)`;
* `noisy_ceiling`: such a basis exists, so the formula holds for every `A, B`.
-/

namespace Ceiling.Cells
open LinearMap Module Ceiling.Linear

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

section HSInner
variable {Z X Y : Type*}
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Hilbert–Schmidt inner product `tr (Mᵀ N)`. -/
noncomputable def hsi (M N : Z →ₗ[ℝ] Y) : ℝ := trace ℝ Z (adjoint M ∘ₗ N)

theorem trace_adjoint (T : Z →ₗ[ℝ] Z) : trace ℝ Z (adjoint T) = trace ℝ Z T := by
  classical
  let b := stdOrthonormalBasis ℝ Z
  rw [trace_eq_sum b, trace_eq_sum b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [adjoint_inner_right]
  exact real_inner_comm _ _

theorem hsi_comm (M N : Z →ₗ[ℝ] Y) : hsi M N = hsi N M := by
  unfold hsi
  rw [← trace_adjoint (adjoint M ∘ₗ N), adjoint_comp, adjoint_adjoint]

theorem hsi_add_left (M M' N : Z →ₗ[ℝ] Y) : hsi (M + M') N = hsi M N + hsi M' N := by
  unfold hsi
  rw [map_add, add_comp, map_add]

theorem hsi_neg_right (M N : Z →ₗ[ℝ] Y) : hsi M (-N) = -hsi M N := by
  unfold hsi
  rw [comp_neg, map_neg]

theorem hsi_smul_left (c : ℝ) (M N : Z →ₗ[ℝ] Y) : hsi (c • M) N = c * hsi M N := by
  unfold hsi
  rw [map_smulₛₗ, starRingEnd_apply, star_trivial, smul_comp, map_smul, smul_eq_mul]

theorem hs_eq_hsi (M : Z →ₗ[ℝ] Y) : hs M = hsi M M := rfl

theorem hs_add (M N : Z →ₗ[ℝ] Y) : hs (M + N) = hs M + 2 * hsi M N + hs N := by
  have h := hsi_comm N M
  unfold hsi at h
  unfold hs hsi
  simp only [map_add, add_comp, comp_add]
  rw [h]
  ring

theorem hs_neg (N : Z →ₗ[ℝ] Y) : hs (-N) = hs N := by
  unfold hs
  rw [map_neg, neg_comp, comp_neg, neg_neg]

/-- Moving `A` across the Hilbert–Schmidt inner product. -/
theorem hsi_comp_right (M : Z →ₗ[ℝ] Y) (D : X →ₗ[ℝ] Y) (A : Z →ₗ[ℝ] X) :
    hsi M (D ∘ₗ A) = hsi (M ∘ₗ adjoint A) D := by
  unfold hsi
  rw [adjoint_comp, adjoint_adjoint]
  calc trace ℝ Z (adjoint M ∘ₗ (D ∘ₗ A)) = trace ℝ Z ((adjoint M ∘ₗ D) ∘ₗ A) := rfl
    _ = trace ℝ X (A ∘ₗ (adjoint M ∘ₗ D)) := trace_comp_comm' _ _
    _ = trace ℝ X ((A ∘ₗ adjoint M) ∘ₗ D) := rfl

end HSInner

section Main
variable {Z X Y : Type*}
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  (A : Z →ₗ[ℝ] X) (B : Z →ₗ[ℝ] Y) (τ : ℝ)

/-- Expected squared error of `F` when the control carries isotropic noise of variance `τ`. -/
noncomputable def nrisk (F : X →ₗ[ℝ] Y) : ℝ := hs (B - F ∘ₗ A) + τ * hs F

/-- Normal equation of the optimal predictor from a noisy control. -/
def Normal (F₀ : X →ₗ[ℝ] Y) : Prop := F₀ ∘ₗ (A ∘ₗ adjoint A) + τ • F₀ = B ∘ₗ adjoint A

/-- Exact excess risk over a solution of the normal equation. -/
theorem nrisk_eq {F₀ : X →ₗ[ℝ] Y} (h : Normal A B τ F₀) (D : X →ₗ[ℝ] Y) :
    nrisk A B τ (F₀ + D) = nrisk A B τ F₀ + (hs (D ∘ₗ A) + τ * hs D) := by
  unfold nrisk
  have e1 : B - (F₀ + D) ∘ₗ A = (B - F₀ ∘ₗ A) + -(D ∘ₗ A) := by
    rw [add_comp]; abel
  have e2 : (B - F₀ ∘ₗ A) ∘ₗ adjoint A = τ • F₀ := by
    unfold Normal at h
    rw [sub_comp, comp_assoc, ← h]; abel
  rw [e1, hs_add (B - F₀ ∘ₗ A) (-(D ∘ₗ A)), hs_add F₀ D, hs_neg, hsi_neg_right,
    hsi_comp_right, e2, hsi_smul_left]
  ring

/-- A solution of the normal equation is optimal. -/
theorem nrisk_le {F₀ : X →ₗ[ℝ] Y} (h : Normal A B τ F₀) (hτ : 0 ≤ τ) (F : X →ₗ[ℝ] Y) :
    nrisk A B τ F₀ ≤ nrisk A B τ F := by
  have e := nrisk_eq A B τ h (F - F₀)
  rw [show F₀ + (F - F₀) = F by abel] at e
  rw [e]
  have h1 := hs_nonneg ((F - F₀) ∘ₗ A)
  have h2 := hs_nonneg (F - F₀)
  have h3 : 0 ≤ τ * hs (F - F₀) := mul_nonneg hτ h2
  linarith

/-- With positive noise the optimal predictor is unique. -/
theorem nrisk_eq_iff {F₀ : X →ₗ[ℝ] Y} (h : Normal A B τ F₀) (hτ : 0 < τ) (F : X →ₗ[ℝ] Y) :
    nrisk A B τ F = nrisk A B τ F₀ ↔ F = F₀ := by
  have e := nrisk_eq A B τ h (F - F₀)
  rw [show F₀ + (F - F₀) = F by abel] at e
  constructor
  · intro hF
    have h1 := hs_nonneg ((F - F₀) ∘ₗ A)
    have h2 := hs_nonneg (F - F₀)
    have h3 : τ * hs (F - F₀) = 0 := by
      have : 0 ≤ τ * hs (F - F₀) := mul_nonneg hτ.le h2
      linarith
    have h4 : hs (F - F₀) = 0 := (mul_eq_zero.mp h3).resolve_left hτ.ne'
    exact sub_eq_zero.mp ((hs_eq_zero_iff _).mp h4)
  · rintro rfl
    rfl

/-- The optimal value through the normal equation: `hs B - ⟨B, F₀ A⟩`. -/
theorem nrisk_normal {F₀ : X →ₗ[ℝ] Y} (h : Normal A B τ F₀) :
    nrisk A B τ F₀ = hs B - hsi B (F₀ ∘ₗ A) := by
  unfold nrisk
  unfold Normal at h
  have e1 : hs (F₀ ∘ₗ A) + τ * hs F₀ = hsi B (F₀ ∘ₗ A) := by
    rw [hs_eq_hsi (F₀ ∘ₗ A), hsi_comp_right, hs_eq_hsi F₀, ← hsi_smul_left, ← hsi_add_left,
      comp_assoc, h, ← hsi_comp_right]
  rw [sub_eq_add_neg B, hs_add, hs_neg, hsi_neg_right]
  linarith

section Spectral
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (v : OrthonormalBasis ι ℝ Z) (lam : ι → ℝ)

/-- The operator `Σ_k c_k ⟨v_k, ·⟩ v_k`. -/
noncomputable def diagOp (c : ι → ℝ) : Z →ₗ[ℝ] Z :=
  ∑ k, c k • (innerₛₗ ℝ (v k)).smulRight (v k)

omit [FiniteDimensional ℝ Z] in
theorem diagOp_basis (c : ι → ℝ) (j : ι) : diagOp v c (v j) = c j • v j := by
  have hv := orthonormal_iff_ite.mp v.orthonormal
  simp only [diagOp, LinearMap.coeFn_sum, Finset.sum_apply, LinearMap.smul_apply,
    smulRight_apply, innerₛₗ_apply, hv, smul_smul, ite_smul, one_smul, zero_smul,
    mul_ite, mul_one, mul_zero]
  simp

omit [DecidableEq ι] in
theorem lam_eq (hv : ∀ k, adjoint A (A (v k)) = lam k • v k) (k : ι) :
    lam k = ‖A (v k)‖ ^ 2 := by
  have h1 : ⟪v k, adjoint A (A (v k))⟫ = ‖A (v k)‖ ^ 2 := by
    rw [adjoint_inner_right, real_inner_self_eq_norm_sq]
  rw [hv k, real_inner_smul_right, real_inner_self_eq_norm_sq, v.orthonormal.1 k] at h1
  simpa using h1

omit [DecidableEq ι] in
theorem lam_nonneg (hv : ∀ k, adjoint A (A (v k)) = lam k • v k) (k : ι) : 0 ≤ lam k := by
  rw [lam_eq A v lam hv k]
  positivity

/-- The optimum from a noisy control: `Σ_k τ / (λ_k + τ) ‖B v_k‖²`. -/
theorem exists_optimal (hv : ∀ k, adjoint A (A (v k)) = lam k • v k) (hτ : 0 < τ) :
    ∃ F₀ : X →ₗ[ℝ] Y, Normal A B τ F₀ ∧
      nrisk A B τ F₀ = ∑ k, τ / (lam k + τ) * ‖B (v k)‖ ^ 2 := by
  have hpos : ∀ k, lam k + τ ≠ 0 := fun k => (add_pos_of_nonneg_of_pos
    (lam_nonneg A v lam hv k) hτ).ne'
  let S := diagOp v (fun k => (lam k + τ)⁻¹)
  have hS : ∀ k, S (v k) = (lam k + τ)⁻¹ • v k := fun k => diagOp_basis v _ k
  have key : S ∘ₗ (adjoint A ∘ₗ A + τ • LinearMap.id) = LinearMap.id := by
    apply v.toBasis.ext
    intro j
    rw [v.coe_toBasis, comp_apply, add_apply, comp_apply, smul_apply, id_apply, hv j,
      ← add_smul, map_smul, hS j, smul_smul, mul_inv_cancel₀ (hpos j), one_smul]
  let F₀ : X →ₗ[ℝ] Y := B ∘ₗ S ∘ₗ adjoint A
  have hF : ∀ k, F₀ (A (v k)) = (lam k / (lam k + τ)) • B (v k) := by
    intro k
    show B (S (adjoint A (A (v k)))) = _
    rw [hv k, map_smul, hS k, smul_smul, map_smul, div_eq_mul_inv]
  have hN : Normal A B τ F₀ := by
    unfold Normal
    ext x
    have hk := LinearMap.congr_fun key (adjoint A x)
    simp only [comp_apply, add_apply, smul_apply, id_apply] at hk
    show B (S (adjoint A (A (adjoint A x)))) + τ • B (S (adjoint A x)) = B (adjoint A x)
    rw [← map_smul, ← map_add, ← map_smul, ← map_add, hk]
  refine ⟨F₀, hN, ?_⟩
  rw [nrisk_normal A B τ hN, hs_eq_sum v, hsi, trace_eq_sum v, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [comp_apply, adjoint_inner_right, comp_apply, hF k, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  field_simp [hpos k]
  ring

/-- The noiseless floor in the same basis: the response variance on `λ_k = 0`. -/
theorem floor_eq_sum (hv : ∀ k, adjoint A (A (v k)) = lam k • v k) :
    floor A B = ∑ k, if lam k = 0 then ‖B (v k)‖ ^ 2 else 0 := by
  rw [floor, hs_eq_sum v]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [comp_apply]
  split_ifs with h0
  · have hA : A (v k) = 0 := by
      have := lam_eq A v lam hv k
      rw [h0] at this
      exact norm_eq_zero.mp (pow_eq_zero_iff (n := 2) two_ne_zero |>.mp this.symm)
    rw [proj_of_mem (mem_ker.mpr hA)]
  · have hperp : v k ∈ (ker A)ᗮ := by
      rw [Submodule.mem_orthogonal]
      intro u hu
      have e : ⟪u, adjoint A (A (v k))⟫ = 0 := by
        rw [adjoint_inner_right, mem_ker.mp hu, inner_zero_left]
      rw [hv k, real_inner_smul_right] at e
      exact (mul_eq_zero.mp e).resolve_left h0
    have hp : proj (ker A) (v k) = 0 := by
      show ((ker A).orthogonalProjection (v k) : Z) = 0
      rw [Submodule.orthogonalProjection_eq_zero_iff.mpr hperp, Submodule.coe_zero]
    rw [hp, map_zero, norm_zero]
    ring

/-- The noisy optimum lies between the floor and `floor + τ Σ_{λ_k > 0} ‖B v_k‖² / λ_k`. -/
theorem value_bounds (hv : ∀ k, adjoint A (A (v k)) = lam k • v k) (hτ : 0 < τ) :
    floor A B ≤ ∑ k, τ / (lam k + τ) * ‖B (v k)‖ ^ 2 ∧
      ∑ k, τ / (lam k + τ) * ‖B (v k)‖ ^ 2 ≤
        floor A B + τ * ∑ k, (if lam k = 0 then 0 else ‖B (v k)‖ ^ 2 / lam k) := by
  rw [floor_eq_sum A B v lam hv, Finset.mul_sum, ← Finset.sum_add_distrib]
  constructor
  · refine Finset.sum_le_sum fun k _ => ?_
    have hl := lam_nonneg A v lam hv k
    split_ifs with h0
    · have h1 : τ / (lam k + τ) = 1 := by rw [h0, zero_add, div_self hτ.ne']
      simp only [h1, one_mul, le_refl]
    · exact mul_nonneg (div_nonneg hτ.le (by linarith)) (sq_nonneg _)
  · refine Finset.sum_le_sum fun k _ => ?_
    have hl := lam_nonneg A v lam hv k
    split_ifs with h0
    · have h1 : τ / (lam k + τ) = 1 := by rw [h0, zero_add, div_self hτ.ne']
      simp only [h1, one_mul, mul_zero, add_zero, le_refl]
    · have hl' : 0 < lam k := lt_of_le_of_ne hl (Ne.symm h0)
      have e1 : τ / (lam k + τ) * ‖B (v k)‖ ^ 2 = (τ * ‖B (v k)‖ ^ 2) / (lam k + τ) := by ring
      have e2 : τ * (‖B (v k)‖ ^ 2 / lam k) = (τ * ‖B (v k)‖ ^ 2) / lam k := by ring
      rw [e1, zero_add, e2]
      exact div_le_div_of_nonneg_left (mul_nonneg hτ.le (sq_nonneg _)) hl' (by linarith)

omit [DecidableEq ι] [FiniteDimensional ℝ Y] in
/-- More cells (smaller noise variance) can only lower the ceiling. -/
theorem value_mono (hv : ∀ k, adjoint A (A (v k)) = lam k • v k) {t t' : ℝ} (ht : 0 < t)
    (hle : t ≤ t') :
    ∑ k, t / (lam k + t) * ‖B (v k)‖ ^ 2 ≤ ∑ k, t' / (lam k + t') * ‖B (v k)‖ ^ 2 := by
  refine Finset.sum_le_sum fun k _ => ?_
  have hl := lam_nonneg A v lam hv k
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hle hl]

end Spectral

/-- `Aᵀ A` has an orthonormal eigenbasis, so the formulas above apply to every `A`. -/
theorem exists_eigenbasis :
    ∃ (v : OrthonormalBasis (Fin (finrank ℝ Z)) ℝ Z) (lam : Fin (finrank ℝ Z) → ℝ),
      ∀ k, adjoint A (A (v k)) = lam k • v k := by
  have hT : (adjoint A ∘ₗ A).IsSymmetric := fun x y => by
    rw [comp_apply, comp_apply, adjoint_inner_left, adjoint_inner_right]
  refine ⟨hT.eigenvectorBasis rfl, hT.eigenvalues rfl, fun k => ?_⟩
  have := hT.apply_eigenvectorBasis rfl k
  rw [comp_apply] at this
  simpa using this

/-- Headline: for every control map, with noise variance `τ > 0`, no linear predictor beats
`Σ_k τ / (λ_k + τ) ‖B v_k‖²`, some predictor attains it, and it is at least the noiseless floor. -/
theorem noisy_ceiling (hτ : 0 < τ) :
    ∃ (v : OrthonormalBasis (Fin (finrank ℝ Z)) ℝ Z) (lam : Fin (finrank ℝ Z) → ℝ),
      (∀ k, 0 ≤ lam k) ∧
      (∀ F : X →ₗ[ℝ] Y, ∑ k, τ / (lam k + τ) * ‖B (v k)‖ ^ 2 ≤ nrisk A B τ F) ∧
      (∃ F₀ : X →ₗ[ℝ] Y, nrisk A B τ F₀ = ∑ k, τ / (lam k + τ) * ‖B (v k)‖ ^ 2) ∧
      floor A B ≤ ∑ k, τ / (lam k + τ) * ‖B (v k)‖ ^ 2 := by
  obtain ⟨v, lam, hv⟩ := exists_eigenbasis A
  obtain ⟨F₀, hN, hval⟩ := exists_optimal A B τ v lam hv hτ
  refine ⟨v, lam, lam_nonneg A v lam hv, fun F => ?_, ⟨F₀, hval⟩,
    (value_bounds A B τ v lam hv hτ).1⟩
  rw [← hval]
  exact nrisk_le A B τ hN hτ.le F

end Main
end Ceiling.Cells
