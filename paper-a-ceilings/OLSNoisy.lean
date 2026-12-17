import OLSLatent
import Aniso
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Finite training contexts with a noisy readout

With a readout averaged over `n` cells and Gaussian noise independent of the state, the readout
of a context is `A z + √τ R g` with `g` a standard Gaussian noise vector in `X`, so that the
noise covariance is `τ N₁`, `N₁ = R Rᵀ`. The pair (state, noise) is an augmented state
`s = (z, g)` in the `L²` product `Aug Z X = WithLp 2 (Z × X)`, read out by
`noisyA A τ R s = A z + √τ R g`, with response `augB B s = B z`. The exact-readout result
`latent_risk` applied to the augmented state gives the noisy-readout statement of paper A:

* `risk_noisyA`: the risk of a linear predictor on the augmented model is `grisk A B τ R F`,
  the expected error of Theorem `aniso`;
* `noisy_floor_isLeast`: the residual variance `R_τ = floor (noisyA A τ R) (augB B)` is the
  optimal linear error `min_F grisk A B τ R F` of Theorem `aniso`;
* `noisyA_comp_adjoint`, `rank_noisyA`: `Ã Ãᵀ = A Aᵀ + τ R Rᵀ`, so the visible dimension of the
  noisy readout is `p_τ = rank (A Aᵀ + τ N₁)`;
* `noisy_contexts`: OLS on the noisy readout has expected error `R_τ (m - 1) / (m - p_τ - 1)`;
* `noisy_contexts_infinite`: the divergence for `R_τ > 0`.
-/

namespace Ceiling.OLS
open MeasureTheory ProbabilityTheory LinearMap Ceiling.Linear Ceiling.Moments Module

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

section Rank
set_option linter.unusedSectionVars false
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem ker_adjoint_comp_self (T : E →ₗ[ℝ] F) : ker (adjoint T ∘ₗ T) = ker T := by
  apply le_antisymm
  · intro x hx
    rw [mem_ker] at hx ⊢
    have h : ⟪(adjoint T ∘ₗ T) x, x⟫ = ‖T x‖ ^ 2 := by
      rw [comp_apply, adjoint_inner_left, real_inner_self_eq_norm_sq]
    rw [hx, inner_zero_left] at h
    exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h.symm)
  · intro x hx
    rw [mem_ker] at hx ⊢
    rw [comp_apply, hx, map_zero]

theorem finrank_range_adjoint_comp_self (T : E →ₗ[ℝ] F) :
    finrank ℝ (range (adjoint T ∘ₗ T)) = finrank ℝ (range T) := by
  have h1 := (adjoint T ∘ₗ T).finrank_range_add_finrank_ker
  have h2 := T.finrank_range_add_finrank_ker
  rw [ker_adjoint_comp_self] at h1
  omega

theorem finrank_range_le_adjoint (T : E →ₗ[ℝ] F) :
    finrank ℝ (range T) ≤ finrank ℝ (range (adjoint T)) := by
  rw [← finrank_range_adjoint_comp_self]
  exact Submodule.finrank_mono (range_comp_le_range _ _)

theorem finrank_range_adjoint (T : E →ₗ[ℝ] F) :
    finrank ℝ (range (adjoint T)) = finrank ℝ (range T) := by
  apply le_antisymm
  · have h := finrank_range_le_adjoint (adjoint T)
    rwa [adjoint_adjoint] at h
  · exact finrank_range_le_adjoint T

/-- `rank (T Tᵀ) = rank T`. -/
theorem finrank_range_comp_adjoint (T : E →ₗ[ℝ] F) :
    finrank ℝ (range (T ∘ₗ adjoint T)) = finrank ℝ (range T) := by
  have h := finrank_range_adjoint_comp_self (adjoint T)
  rw [adjoint_adjoint] at h
  rw [h, finrank_range_adjoint]

end Rank

section Aug
set_option linter.unusedSectionVars false
variable {Z X Y : Type*}
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- The augmented state space `Z × X` with the `L²` inner product. -/
abbrev Aug (Z X : Type*) := WithLp 2 (Z × X)

/-- The augmented state with components `z` and `g`. -/
def augMk (z : Z) (g : X) : Aug Z X := (WithLp.equiv 2 (Z × X)).symm (z, g)

/-- First component. -/
def augFst : Aug Z X →ₗ[ℝ] Z :=
  LinearMap.fst ℝ Z X ∘ₗ (WithLp.linearEquiv 2 ℝ (Z × X)).toLinearMap

/-- Second component. -/
def augSnd : Aug Z X →ₗ[ℝ] X :=
  LinearMap.snd ℝ Z X ∘ₗ (WithLp.linearEquiv 2 ℝ (Z × X)).toLinearMap

/-- Embedding of the first factor. -/
def augInl : Z →ₗ[ℝ] Aug Z X :=
  (WithLp.linearEquiv 2 ℝ (Z × X)).symm.toLinearMap ∘ₗ LinearMap.inl ℝ Z X

/-- Embedding of the second factor. -/
def augInr : X →ₗ[ℝ] Aug Z X :=
  (WithLp.linearEquiv 2 ℝ (Z × X)).symm.toLinearMap ∘ₗ LinearMap.inr ℝ Z X

theorem augFst_mk (z : Z) (g : X) : augFst (augMk z g) = z := rfl
theorem augSnd_mk (z : Z) (g : X) : augSnd (augMk z g) = g := rfl
theorem augFst_inl (z : Z) : augFst (augInl (X := X) z) = z := rfl
theorem augSnd_inl (z : Z) : augSnd (augInl (X := X) z) = 0 := rfl
theorem augFst_inr (x : X) : augFst (augInr (Z := Z) x) = 0 := rfl
theorem augSnd_inr (x : X) : augSnd (augInr (Z := Z) x) = x := rfl

theorem inner_aug (s s' : Aug Z X) :
    ⟪s, s'⟫ = ⟪augFst s, augFst s'⟫ + ⟪augSnd s, augSnd s'⟫ := rfl

/-- The expected squared norm on the augmented space splits over the two factors. -/
theorem hs_aug (N : Aug Z X →ₗ[ℝ] Y) : hs N = hs (N ∘ₗ augInl) + hs (N ∘ₗ augInr) := by
  classical
  let bz := stdOrthonormalBasis ℝ Z
  let bx := stdOrthonormalBasis ℝ X
  rw [hs_eq_sum (bz.prod bx), Fintype.sum_sum_type, hs_eq_sum bz, hs_eq_sum bx]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [OrthonormalBasis.prod_apply]
    rfl
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [OrthonormalBasis.prod_apply]
    rfl

theorem hs_smul (c : ℝ) (N : Z →ₗ[ℝ] Y) : hs (c • N) = c ^ 2 * hs N := by
  classical
  let b := stdOrthonormalBasis ℝ Z
  rw [hs_eq_sum b, hs_eq_sum b, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smul_apply, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

/-- The noisy readout `A z + √τ R g` of the augmented state `(z, g)`. -/
noncomputable def noisyA (A : Z →ₗ[ℝ] X) (τ : ℝ) (R : X →ₗ[ℝ] X) : Aug Z X →ₗ[ℝ] X :=
  A ∘ₗ augFst + Real.sqrt τ • (R ∘ₗ augSnd)

/-- The response `B z` of the augmented state `(z, g)`. -/
def augB (B : Z →ₗ[ℝ] Y) : Aug Z X →ₗ[ℝ] Y := B ∘ₗ augFst

theorem noisyA_mk (A : Z →ₗ[ℝ] X) (τ : ℝ) (R : X →ₗ[ℝ] X) (z : Z) (g : X) :
    noisyA A τ R (augMk z g) = A z + Real.sqrt τ • R g := rfl

theorem augB_mk (B : Z →ₗ[ℝ] Y) (z : Z) (g : X) : augB B (augMk z g) = B z := rfl

/-- The augmented model has the expected error of Theorem `aniso`. -/
theorem risk_noisyA (A : Z →ₗ[ℝ] X) (B : Z →ₗ[ℝ] Y) {τ : ℝ} (hτ : 0 ≤ τ) (R : X →ₗ[ℝ] X)
    (F : X →ₗ[ℝ] Y) : risk (noisyA A τ R) (augB B) F = Aniso.grisk A B τ R F := by
  have e1 : (augB B - F ∘ₗ noisyA A τ R) ∘ₗ augInl = B - F ∘ₗ A := by
    ext z
    simp only [augB, noisyA, comp_apply, sub_apply, add_apply, LinearMap.smul_apply,
      augFst_inl, augSnd_inl, map_zero, smul_zero, add_zero]
  have e2 : (augB B - F ∘ₗ noisyA A τ R) ∘ₗ augInr = -(Real.sqrt τ • (F ∘ₗ R)) := by
    ext x
    simp only [augB, noisyA, comp_apply, sub_apply, add_apply, LinearMap.smul_apply,
      augFst_inr, augSnd_inr, map_zero, zero_add, zero_sub, neg_apply, map_smul]
  rw [risk, hs_aug, e1, e2, Cells.hs_neg, hs_smul, Real.sq_sqrt hτ, Aniso.grisk]

/-- `R_τ = floor (noisyA A τ R) (augB B)` is the optimal linear error of Theorem `aniso`. -/
theorem noisy_floor_isLeast (A : Z →ₗ[ℝ] X) (B : Z →ₗ[ℝ] Y) {τ : ℝ} (hτ : 0 ≤ τ)
    (R : X →ₗ[ℝ] X) :
    IsLeast (Set.range (Aniso.grisk A B τ R)) (floor (noisyA A τ R) (augB B)) := by
  constructor
  · obtain ⟨F, hF⟩ := Ceiling.Linear.exists_optimal (noisyA A τ R) (augB B)
    exact ⟨F, by rw [← risk_noisyA A B hτ R, hF]⟩
  · rintro _ ⟨F, rfl⟩
    rw [← risk_noisyA A B hτ R]
    exact floor_le _ _ F

theorem adjoint_noisyA (A : Z →ₗ[ℝ] X) (τ : ℝ) (R : X →ₗ[ℝ] X) :
    adjoint (noisyA A τ R) = augInl ∘ₗ adjoint A + Real.sqrt τ • (augInr ∘ₗ adjoint R) := by
  symm
  rw [eq_adjoint_iff]
  intro x s
  rw [inner_aug]
  simp only [add_apply, LinearMap.smul_apply, comp_apply, map_add, map_smul, augFst_inl,
    augSnd_inl, augFst_inr, augSnd_inr, smul_zero, add_zero, zero_add, noisyA,
    inner_add_right, real_inner_smul_left, real_inner_smul_right, adjoint_inner_left]

/-- `Ã Ãᵀ = A Aᵀ + τ R Rᵀ`: the covariance of the noisy readout. -/
theorem noisyA_comp_adjoint (A : Z →ₗ[ℝ] X) {τ : ℝ} (hτ : 0 ≤ τ) (R : X →ₗ[ℝ] X) :
    noisyA A τ R ∘ₗ adjoint (noisyA A τ R) = A ∘ₗ adjoint A + τ • (R ∘ₗ adjoint R) := by
  rw [adjoint_noisyA]
  ext x
  simp only [noisyA, comp_apply, add_apply, LinearMap.smul_apply, map_add, map_smul,
    augFst_inl, augSnd_inl, augFst_inr, augSnd_inr, smul_zero, add_zero, zero_add, map_zero,
    smul_smul, Real.mul_self_sqrt hτ]

/-- The visible dimension of the noisy readout is `p_τ = rank (A Aᵀ + τ R Rᵀ)`. -/
theorem rank_noisyA (A : Z →ₗ[ℝ] X) {τ : ℝ} (hτ : 0 ≤ τ) (R : X →ₗ[ℝ] X) :
    finrank ℝ (range (noisyA A τ R)) =
      finrank ℝ (range (A ∘ₗ adjoint A + τ • (R ∘ₗ adjoint R))) := by
  rw [← noisyA_comp_adjoint A hτ R, finrank_range_comp_adjoint]

end Aug

section Noisy
set_option linter.unusedSectionVars false
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z X Y : Type*}
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace (Aug Z X)] [BorelSpace (Aug Z X)]
variable {m p : ℕ}

/-- Least squares on the noisy readout `x_i = A z_i + √τ R g_i` (readout restricted to its
range, in any coordinates `c`) has expected error `R_τ (m - 1) / (m - p_τ - 1)`, where
`R_τ = min_F grisk A B τ R F` is the optimal linear error and `p_τ = rank (A Aᵀ + τ R Rᵀ)`.
The Gaussian inputs concern the augmented states `(z_i, g_i)`. -/
theorem noisy_contexts (A : Z →ₗ[ℝ] X) (B : Z →ₗ[ℝ] Y) {τ : ℝ} (hτ : 0 ≤ τ) (R : X →ₗ[ℝ] X)
    {v : Fin p → Aug Z X} (hv : Orthonormal ℝ v)
    (hspan : Submodule.span ℝ (Set.range v) = (ker (noisyA A τ R))ᗮ)
    (c : X →ₗ[ℝ] (Fin p → ℝ)) (hc : ker (c ∘ₗ noisyA A τ R) = ker (noisyA A τ R))
    {z : Fin m → Ω → Z} {g : Fin m → Ω → X} {z₀ : Ω → Z} {g₀ : Ω → X}
    (hG : LatentInputs μ (noisyA A τ R) v (fun i ω => augMk (z i ω) (g i ω))
      (fun ω => augMk (z₀ ω) (g₀ ω)))
    (hdiag : DiagMean μ fun ω => wdesign v fun i => augMk (z i ω) (g i ω))
    (hmp : p + 2 ≤ m) :
    p = finrank ℝ (range (A ∘ₗ adjoint A + τ • (R ∘ₗ adjoint R))) ∧
    IsLeast (Set.range (Aniso.grisk A B τ R)) (floor (noisyA A τ R) (augB B)) ∧
    Integrable (fun ω => ‖B (z₀ ω) - olsPredict
      (rdesign c fun i => A (z i ω) + Real.sqrt τ • R (g i ω))
      (fun i => B (z i ω)) (c (A (z₀ ω) + Real.sqrt τ • R (g₀ ω)))‖ ^ 2) μ ∧
    ∫ ω, ‖B (z₀ ω) - olsPredict (rdesign c fun i => A (z i ω) + Real.sqrt τ • R (g i ω))
      (fun i => B (z i ω)) (c (A (z₀ ω) + Real.sqrt τ • R (g₀ ω)))‖ ^ 2 ∂μ =
      floor (noisyA A τ R) (augB B) * (((m : ℝ) - 1) / ((m : ℝ) - p - 1)) := by
  have h := latent_risk (noisyA A τ R) (augB B) hv hspan c hc hG hdiag hmp
  refine ⟨?_, noisy_floor_isLeast A B hτ R, h⟩
  rw [p_eq_rank (noisyA A τ R) hv hspan, rank_noisyA A hτ R]

/-- The divergence with a noisy readout: for `R_τ > 0`, if `E[1 / ‖(I - P_{-j}) u_j‖²] = ∞`
for a column of the whitened design, the expected error of OLS is infinite. -/
theorem noisy_contexts_infinite (A : Z →ₗ[ℝ] X) (B : Z →ₗ[ℝ] Y) {τ : ℝ} (R : X →ₗ[ℝ] X)
    {v : Fin p → Aug Z X} (hv : Orthonormal ℝ v)
    (hspan : Submodule.span ℝ (Set.range v) = (ker (noisyA A τ R))ᗮ)
    (c : X →ₗ[ℝ] (Fin p → ℝ)) (hc : ker (c ∘ₗ noisyA A τ R) = ker (noisyA A τ R))
    {z : Fin m → Ω → Z} {g : Fin m → Ω → X} {z₀ : Ω → Z} {g₀ : Ω → X}
    (hG : LatentInputs μ (noisyA A τ R) v (fun i ω => augMk (z i ω) (g i ω))
      (fun ω => augMk (z₀ ω) (g₀ ω)))
    (hR : 0 < floor (noisyA A τ R) (augB B)) {j : Fin p}
    (hn : ¬ Integrable (fun ω => 1 / ‖resid (wdesign v fun i => augMk (z i ω) (g i ω)) j‖ ^ 2) μ) :
    ∫⁻ ω, ENNReal.ofReal (‖B (z₀ ω) - olsPredict
      (rdesign c fun i => A (z i ω) + Real.sqrt τ • R (g i ω))
      (fun i => B (z i ω)) (c (A (z₀ ω) + Real.sqrt τ • R (g₀ ω)))‖ ^ 2) ∂μ = ⊤ :=
  latent_infinite (noisyA A τ R) (augB B) hv hspan c hc hG hR hn

end Noisy

section Resp
set_option linter.unusedSectionVars false
variable {Z X Y W : Type*}
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [AddCommGroup X] [Module ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- Readout `A z` of the augmented state `(z, ζ)` (response noise `ζ` is not read out). -/
def respA (A : Z →ₗ[ℝ] X) : Aug Z W →ₗ[ℝ] X := A ∘ₗ augFst

/-- Measured response `B z + S ζ` of the augmented state `(z, ζ)`. -/
def respB (B : Z →ₗ[ℝ] Y) (S : W →ₗ[ℝ] Y) : Aug Z W →ₗ[ℝ] Y := B ∘ₗ augFst + S ∘ₗ augSnd

theorem respA_mk (A : Z →ₗ[ℝ] X) (z : Z) (ζ : W) : respA A (augMk z ζ) = A z := rfl

theorem respB_mk (B : Z →ₗ[ℝ] Y) (S : W →ₗ[ℝ] Y) (z : Z) (ζ : W) :
    respB B S (augMk z ζ) = B z + S ζ := rfl

/-- The hidden directions of the augmented readout: `P̃ (z, ζ) = (P z, ζ)`. -/
theorem proj_ker_respA (A : Z →ₗ[ℝ] X) (s : Aug Z W) :
    Ceiling.Linear.proj (ker (respA (W := W) A)) s =
      augInl (X := W) (proj (ker A) (augFst s)) + augInr (Z := Z) (augSnd s) := by
  have hmem : augInl (X := W) (proj (ker A) (augFst s)) + augInr (Z := Z) (augSnd s) ∈
      ker (respA (W := W) A) := by
    rw [mem_ker]
    simp only [respA, LinearMap.comp_apply, map_add, augFst_inl, augFst_inr, map_zero,
      add_zero]
    exact mem_ker.1 (proj_mem _ _)
  have horth : ∀ k ∈ ker (respA (W := W) A),
      ⟪s - (augInl (X := W) (proj (ker A) (augFst s)) + augInr (Z := Z) (augSnd s)), k⟫ = 0 := by
    intro k hk
    have hk1 : augFst k ∈ ker A := mem_ker.2 (mem_ker.1 hk)
    rw [inner_aug]
    simp only [map_sub, map_add, augFst_inl, augFst_inr, augSnd_inl, augSnd_inr, add_zero,
      zero_add, sub_self, inner_zero_left]
    exact Submodule.inner_left_of_mem_orthogonal hk1
      (Submodule.sub_orthogonalProjection_mem_orthogonal _)
  exact Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero hmem horth

/-- With response noise `S ζ`, the residual variance is `H + hs S`. -/
theorem floor_resp (A : Z →ₗ[ℝ] X) (B : Z →ₗ[ℝ] Y) (S : W →ₗ[ℝ] Y) :
    floor (respA A) (respB B S) = floor A B + hs S := by
  have e1 : (respB B S ∘ₗ proj (ker (respA (W := W) A))) ∘ₗ augInl = B ∘ₗ proj (ker A) := by
    ext z
    simp only [LinearMap.comp_apply, proj_ker_respA, respB, LinearMap.add_apply, map_add,
      augFst_inl, augSnd_inl, augFst_inr, augSnd_inr, map_zero, add_zero]
  have e2 : (respB B S ∘ₗ proj (ker (respA (W := W) A))) ∘ₗ augInr = S := by
    ext w
    simp only [LinearMap.comp_apply, proj_ker_respA, respB, LinearMap.add_apply, map_add,
      augFst_inl, augSnd_inl, augFst_inr, augSnd_inr, map_zero, zero_add]
  rw [floor, hs_aug, e1, e2]
  rfl

theorem range_respA (A : Z →ₗ[ℝ] X) : range (respA (W := W) A) = range A := by
  apply range_comp_of_range_eq_top
  rw [range_eq_top]
  intro z
  exact ⟨augInl z, rfl⟩

theorem ker_comp_respA (A : Z →ₗ[ℝ] X) (c : X →ₗ[ℝ] (Fin p → ℝ)) (hc : ker (c ∘ₗ A) = ker A) :
    ker (c ∘ₗ respA (W := W) A) = ker (respA (W := W) A) := by
  rw [respA, ← LinearMap.comp_assoc, ker_comp, hc, ← ker_comp]

/-- The response noise is isotropic when the augmented state is. -/
theorem iso_snd {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {z : Ω → Z} {ζ : Ω → W}
    (h : Isotropic μ 1 fun ω => augMk (z ω) (ζ ω)) : Isotropic μ 1 ζ := by
  intro w
  have hw := h (augInr w)
  have e1 : ∀ ω, ⟪augMk (z ω) (ζ ω), augInr (Z := Z) w⟫ = ⟪ζ ω, w⟫ := fun ω => by
    rw [inner_aug, augFst_mk, augSnd_mk, augFst_inr, augSnd_inr, inner_zero_right, zero_add]
  have e2 : ‖augInr (Z := Z) w‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_aug, augFst_inr,
      augSnd_inr, inner_zero_left, zero_add]
  simp only [e1, e2] at hw
  exact hw

end Resp

section RespNoise
set_option linter.unusedSectionVars false
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z X Y W : Type*}
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [AddCommGroup X] [Module ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace (Aug Z W)] [BorelSpace (Aug Z W)]
variable {m p : ℕ}

/-- Training and test responses carry noise `S ζ` uncorrelated with the readout, of total
variance `ν = E ‖S ζ₀‖² = hs S`: least squares has expected error
`(H + ν) (m - 1) / (m - p - 1)`. The Gaussian inputs concern the augmented states `(z_i, ζ_i)`. -/
theorem response_noise_contexts (A : Z →ₗ[ℝ] X) (B : Z →ₗ[ℝ] Y) (S : W →ₗ[ℝ] Y)
    {v : Fin p → Aug Z W} (hv : Orthonormal ℝ v)
    (hspan : Submodule.span ℝ (Set.range v) = (ker (respA (W := W) A))ᗮ)
    (c : X →ₗ[ℝ] (Fin p → ℝ)) (hc : ker (c ∘ₗ A) = ker A)
    {z : Fin m → Ω → Z} {ζ : Fin m → Ω → W} {z₀ : Ω → Z} {ζ₀ : Ω → W}
    (hG : LatentInputs μ (respA A) v (fun i ω => augMk (z i ω) (ζ i ω))
      (fun ω => augMk (z₀ ω) (ζ₀ ω)))
    (hdiag : DiagMean μ fun ω => wdesign v fun i => augMk (z i ω) (ζ i ω))
    (hmp : p + 2 ≤ m) :
    p = finrank ℝ (range A) ∧
    ∫ ω, ‖S (ζ₀ ω)‖ ^ 2 ∂μ = hs S ∧
    Integrable (fun ω => ‖(B (z₀ ω) + S (ζ₀ ω)) - olsPredict (rdesign c fun i => A (z i ω))
      (fun i => B (z i ω) + S (ζ i ω)) (c (A (z₀ ω)))‖ ^ 2) μ ∧
    ∫ ω, ‖(B (z₀ ω) + S (ζ₀ ω)) - olsPredict (rdesign c fun i => A (z i ω))
      (fun i => B (z i ω) + S (ζ i ω)) (c (A (z₀ ω)))‖ ^ 2 ∂μ =
      (floor A B + hs S) * (((m : ℝ) - 1) / ((m : ℝ) - p - 1)) := by
  have h := latent_risk (respA A) (respB B S) hv hspan c (ker_comp_respA A c hc) hG hdiag hmp
  simp only [respA_mk, respB_mk, floor_resp] at h
  refine ⟨?_, ?_, h⟩
  · rw [p_eq_rank (respA (W := W) A) hv hspan, range_respA (W := W) A]
  · have hi := integral_norm_sq (iso_snd hG.iso₀) S
    rw [one_mul] at hi
    exact hi

end RespNoise

end Ceiling.OLS
