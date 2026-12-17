import OLSRisk
import Moments

/-!
# Finite training contexts in the latent model of paper A (Proposition `prop:contexts`)

The state `z ∈ Z` of a context is read out as `A z ∈ X`, the response is `B z ∈ Y`, and
`P = proj (ker A)` projects onto the hidden directions. Let `v_1, …, v_p` be an orthonormal
basis of `(ker A)ᗮ`, so `p = rank A` (`p_eq_rank`). The readout is used in coordinates
`c : X →ₗ[ℝ] ℝ^p` that are injective on `range A` (`ker (c ∘ A) = ker A`), i.e. the readout is
restricted to its range. On `m` training contexts `z_1, …, z_m` and a new context `z₀`,
`olsPredict` is the ordinary least squares predictor of the response from the readout.

Deterministic part:

* `decomp`: `z = Σ_j ⟪z, v_j⟫ v_j + P z`;
* `readout_coords`, `isUnit_cmat`: the readout coordinates are an invertible linear transform of
  the whitened coordinates `u(z) = (⟪z, v_j⟫)_j`, so by equivariance (`predict_mul`) the fitted
  predictor is the OLS predictor on `u`;
* `err_coord`: each coordinate of the error is minus the scalar OLS error with regressors `u`,
  coefficients `β_j = ⟪B v_j, b⟫` and residual `⟪B P z, b⟫` (the hidden part).

Probabilistic part. The inputs about the random states are collected in `LatentInputs`
(identity covariance and mean zero, independent contexts, independence of hidden and visible
parts, a.s. full rank of the whitened design); together with `DiagMean` for the whitened design:

* `latent_risk`: `E ‖B z₀ - F̂_m(A z₀)‖² = H (m - 1) / (m - p - 1)` for `m ≥ p + 2`, with
  `H = floor A B = hs (B ∘ P)`;
* `latent_infinite`: for `H > 0`, if `E[1 / ‖(I - P_{-j}) u_j‖²] = ∞` for some column of the
  whitened design (the case `m ∈ {p, p + 1}`), the expected error is infinite;
* `not_determined`: for `m < p` the Gram matrix is never invertible.
-/

namespace Ceiling.OLS
open MeasureTheory ProbabilityTheory Matrix LinearMap Ceiling.Linear Ceiling.Moments

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

variable {m p : ℕ}

section Decomp
set_option linter.unusedSectionVars false
variable {Z X Y : Type*}
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [AddCommGroup X] [Module ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  (A : Z →ₗ[ℝ] X) (B : Z →ₗ[ℝ] Y) {v : Fin p → Z}

theorem mem_orth_of_span (hspan : Submodule.span ℝ (Set.range v) = (ker A)ᗮ) (j : Fin p) :
    v j ∈ (ker A)ᗮ :=
  hspan ▸ Submodule.subset_span ⟨j, rfl⟩

theorem inner_proj_v (hspan : Submodule.span ℝ (Set.range v) = (ker A)ᗮ) (z : Z) (j : Fin p) :
    ⟪proj (ker A) z, v j⟫ = 0 :=
  Submodule.inner_right_of_mem_orthogonal (proj_mem _ z) (mem_orth_of_span A hspan j)

theorem proj_v (hspan : Submodule.span ℝ (Set.range v) = (ker A)ᗮ) (j : Fin p) :
    proj (ker A) (v j) = 0 := by
  have h := (Submodule.orthogonalProjection_eq_zero_iff (K := ker A)).2
    (mem_orth_of_span A hspan j)
  simp only [Ceiling.Linear.proj, LinearMap.comp_apply, Submodule.subtype_apply]
  rw [ContinuousLinearMap.coe_coe, h]
  rfl

theorem inner_sub_proj (hspan : Submodule.span ℝ (Set.range v) = (ker A)ᗮ) (z : Z)
    (j : Fin p) : ⟪z - proj (ker A) z, v j⟫ = ⟪z, v j⟫ := by
  rw [inner_sub_left, inner_proj_v A hspan, sub_zero]

/-- Every state splits into its visible coordinates and its hidden part. -/
theorem decomp (hv : Orthonormal ℝ v) (hspan : Submodule.span ℝ (Set.range v) = (ker A)ᗮ)
    (z : Z) : z = ∑ j, ⟪z, v j⟫ • v j + proj (ker A) z := by
  have hx : z - proj (ker A) z ∈ Submodule.span ℝ (Set.range v) := by
    rw [hspan]
    exact Submodule.sub_orthogonalProjection_mem_orthogonal z
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hx
  have hcj : ∀ j, c j = ⟪z, v j⟫ := by
    intro j
    have h1 := hv.inner_right_fintype c j
    rw [hc, real_inner_comm, inner_sub_proj A hspan] at h1
    exact h1.symm
  have h2 : ∑ j, ⟪z, v j⟫ • v j = z - proj (ker A) z := by
    simp_rw [← hcj]
    exact hc
  rw [h2, sub_add_cancel]

/-- The response coordinate along `b` is linear in the visible coordinates plus the hidden
part. -/
theorem inner_B_decomp (hv : Orthonormal ℝ v)
    (hspan : Submodule.span ℝ (Set.range v) = (ker A)ᗮ) (z : Z) (b : Y) :
    ⟪B z, b⟫ = (fun j => ⟪z, v j⟫) ⬝ᵥ (fun j => ⟪B (v j), b⟫) + ⟪B (proj (ker A) z), b⟫ := by
  conv_lhs => rw [decomp A hv hspan z]
  rw [map_add, map_sum, inner_add_left, sum_inner]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, inner_smul_left]
  rfl

/-- The matrix of the readout coordinates `c` in the whitened coordinates. -/
def cmat (c : X →ₗ[ℝ] (Fin p → ℝ)) (v : Fin p → Z) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun j k => c (A (v j)) k

theorem readout_coords (hv : Orthonormal ℝ v)
    (hspan : Submodule.span ℝ (Set.range v) = (ker A)ᗮ) (c : X →ₗ[ℝ] (Fin p → ℝ)) (z : Z) :
    c (A z) = (fun j => ⟪z, v j⟫) ᵥ* cmat A c v := by
  conv_lhs => rw [decomp A hv hspan z]
  have hAP : A (proj (ker A) z) = 0 := mem_ker.1 (proj_mem _ z)
  rw [map_add, hAP, add_zero, map_sum, map_sum]
  funext k
  rw [Finset.sum_apply]
  simp only [map_smul, Pi.smul_apply, smul_eq_mul, vecMul, dotProduct, cmat, Matrix.of_apply]

/-- Coordinates of the readout restricted to its range are an invertible transform of the
whitened coordinates. -/
theorem isUnit_cmat (hv : Orthonormal ℝ v) (hspan : Submodule.span ℝ (Set.range v) = (ker A)ᗮ)
    (c : X →ₗ[ℝ] (Fin p → ℝ)) (hc : ker (c ∘ₗ A) = ker A) : IsUnit (cmat A c v).det := by
  rw [← isUnit_iff_isUnit_det, ← vecMul_injective_iff_isUnit]
  intro a a' haa
  have hd : (a - a') ᵥ* cmat A c v = 0 := by
    simp only at haa
    rw [sub_vecMul, haa, sub_self]
  set x := ∑ j, (a - a') j • v j
  have hcx : c (A x) = 0 := by
    rw [← hd]
    simp only [x, map_sum, map_smul]
    funext k
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul, vecMul, dotProduct, cmat, Matrix.of_apply]
  have hk : x ∈ ker A := by
    rw [← hc]
    exact hcx
  have ho : x ∈ (ker A)ᗮ := by
    rw [← hspan]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hx0 : x = 0 := by
    have := Submodule.inf_orthogonal_eq_bot (ker A)
    have hm : x ∈ ker A ⊓ (ker A)ᗮ := ⟨hk, ho⟩
    rw [this] at hm
    exact hm
  have := Fintype.linearIndependent_iff.1 hv.linearIndependent (a - a') hx0
  funext j
  exact sub_eq_zero.1 (this j)

/-- The design of the training readouts in the coordinates `c`. -/
def rdesign (c : X →ₗ[ℝ] (Fin p → ℝ)) (xs : Fin m → X) : Matrix (Fin m) (Fin p) ℝ :=
  Matrix.of fun i k => c (xs i) k

/-- The whitened design `u(z_i)_j = ⟪z_i, v_j⟫`. -/
def wdesign (v : Fin p → Z) (zs : Fin m → Z) : Matrix (Fin m) (Fin p) ℝ :=
  Matrix.of fun i j => ⟪zs i, v j⟫

theorem rdesign_eq (hv : Orthonormal ℝ v) (hspan : Submodule.span ℝ (Set.range v) = (ker A)ᗮ)
    (c : X →ₗ[ℝ] (Fin p → ℝ)) (zs : Fin m → Z) :
    rdesign c (fun i => A (zs i)) = wdesign v zs * cmat A c v := by
  ext i k
  rw [rdesign, Matrix.of_apply, readout_coords A hv hspan c, mul_apply]
  rfl

/-- The ordinary least squares predictor of a vector response: `F̂(x) = Σ_i w_i(x) y_i` with
weights `w(x) = Kᵀ x`, `K = (Dᵀ D)⁻¹ Dᵀ`. Each coordinate is the scalar OLS prediction. -/
noncomputable def olsPredict (D : Matrix (Fin m) (Fin p) ℝ) (ys : Fin m → Y) (x : Fin p → ℝ) :
    Y :=
  ∑ i, ((hatK D)ᵀ *ᵥ x) i • ys i

theorem inner_olsPredict (D : Matrix (Fin m) (Fin p) ℝ) (ys : Fin m → Y) (x : Fin p → ℝ)
    (b : Y) : ⟪olsPredict D ys x, b⟫ = x ⬝ᵥ coef D fun i => ⟪ys i, b⟫ := by
  rw [predict_eq_hat, olsPredict, sum_inner]
  simp only [inner_smul_left, conj_trivial]
  rfl

/-- Each coordinate of the error of the OLS predictor on the readout is minus the scalar OLS
error with whitened regressors, coefficients `⟪B v_j, b⟫` and residual the hidden part. -/
theorem err_coord (hv : Orthonormal ℝ v) (hspan : Submodule.span ℝ (Set.range v) = (ker A)ᗮ)
    (c : X →ₗ[ℝ] (Fin p → ℝ)) (hc : ker (c ∘ₗ A) = ker A) (zs : Fin m → Z) (z₀ : Z) (b : Y) :
    ⟪B z₀ - olsPredict (rdesign c fun i => A (zs i)) (fun i => B (zs i)) (c (A z₀)), b⟫ =
      -predErr (fun j => ⟪B (v j), b⟫) (wdesign v zs) (fun i => ⟪B (proj (ker A) (zs i)), b⟫)
        (fun j => ⟪z₀, v j⟫) ⟪B (proj (ker A) z₀), b⟫ := by
  have hy : (wdesign v zs *ᵥ fun j => ⟪B (v j), b⟫) + (fun i => ⟪B (proj (ker A) (zs i)), b⟫) =
      fun i => ⟪B (zs i), b⟫ := by
    funext i
    rw [Pi.add_apply, inner_B_decomp A B hv hspan (zs i) b]
    rfl
  rw [inner_sub_left, inner_olsPredict, rdesign_eq A hv hspan c, readout_coords A hv hspan c,
    predict_mul _ _ (isUnit_cmat A hv hspan c hc), predErr, hy,
    inner_B_decomp A B hv hspan z₀ b]
  ring

end Decomp

section Rank
set_option linter.unusedSectionVars false
variable {Z X : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [AddCommGroup X] [Module ℝ X] (A : Z →ₗ[ℝ] X) {v : Fin p → Z}

/-- An orthonormal basis of `(ker A)ᗮ` has `rank A` elements. -/
theorem p_eq_rank (hv : Orthonormal ℝ v) (hspan : Submodule.span ℝ (Set.range v) = (ker A)ᗮ) :
    p = Module.finrank ℝ (range A) := by
  have h1 := finrank_span_eq_card hv.linearIndependent
  rw [hspan, Fintype.card_fin] at h1
  have h2 := Submodule.finrank_add_finrank_orthogonal (ker A)
  have h3 := A.finrank_range_add_finrank_ker
  omega

end Rank

section Moments
set_option linter.unusedSectionVars false
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z]

omit [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] in
theorem continuous_inner_const (a : Z) : Continuous fun x : Z => ⟪x, a⟫ :=
  continuous_id.inner continuous_const

theorem measurable_inner_const (a : Z) : Measurable fun x : Z => ⟪x, a⟫ :=
  (continuous_inner_const a).measurable

theorem integrable_inner_of_iso [IsFiniteMeasure μ] {s : ℝ} {z : Ω → Z} (hz : Measurable z)
    (hiso : Isotropic μ s z) (a : Z) : Integrable (fun ω => ⟪z ω, a⟫) μ := by
  have hm : AEStronglyMeasurable (fun ω => ⟪z ω, a⟫) μ :=
    ((measurable_inner_const a).comp hz).aestronglyMeasurable
  exact ((memLp_two_iff_integrable_sq hm).2 (hiso a).1).integrable one_le_two

/-- Identity covariance: `E[⟪z, a⟫ ⟪z, b⟫] = ⟪a, b⟫`. -/
theorem integral_inner_mul_inner {z : Ω → Z} (hiso : Isotropic μ 1 z) (a b : Z) :
    Integrable (fun ω => ⟪z ω, a⟫ * ⟪z ω, b⟫) μ ∧ ∫ ω, ⟪z ω, a⟫ * ⟪z ω, b⟫ ∂μ = ⟪a, b⟫ := by
  have hpt : ∀ ω, ⟪z ω, a⟫ * ⟪z ω, b⟫ =
      (⟪z ω, a + b⟫ ^ 2 - ⟪z ω, a⟫ ^ 2 - ⟪z ω, b⟫ ^ 2) / 2 := by
    intro ω
    rw [inner_add_right]
    ring
  have i1 := (hiso (a + b)).1
  have i2 := (hiso a).1
  have i3 := (hiso b).1
  have hfun : (fun ω => ⟪z ω, a⟫ * ⟪z ω, b⟫) =
      fun ω => (⟪z ω, a + b⟫ ^ 2 - ⟪z ω, a⟫ ^ 2 - ⟪z ω, b⟫ ^ 2) / 2 := funext hpt
  have i12 : Integrable (fun ω => ⟪z ω, a + b⟫ ^ 2 - ⟪z ω, a⟫ ^ 2) μ := i1.sub i2
  have i123 : Integrable (fun ω => ⟪z ω, a + b⟫ ^ 2 - ⟪z ω, a⟫ ^ 2 - ⟪z ω, b⟫ ^ 2) μ :=
    i12.sub i3
  rw [hfun]
  refine ⟨i123.div_const 2, ?_⟩
  rw [integral_div, integral_sub i12 i3, integral_sub i1 i2, (hiso _).2, (hiso _).2,
    (hiso _).2, norm_add_sq_real]
  ring

end Moments

section Latent
set_option linter.unusedSectionVars false
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z X Y : Type*}
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z]
  [AddCommGroup X] [Module ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- The inputs about the random states of the training contexts `z_1, …, z_m` and of the new
context `z₀` (all supplied for independent standard Gaussian states). -/
structure LatentInputs (μ : Measure Ω) (A : Z →ₗ[ℝ] X) (v : Fin p → Z) (z : Fin m → Ω → Z)
    (z₀ : Ω → Z) : Prop where
  meas : ∀ i, Measurable (z i)
  meas₀ : Measurable z₀
  /-- Identity covariance. -/
  iso : ∀ i, Isotropic μ 1 (z i)
  iso₀ : Isotropic μ 1 z₀
  /-- Mean zero. -/
  mean : ∀ i a, ∫ ω, ⟪z i ω, a⟫ ∂μ = 0
  /-- Independent training contexts. -/
  indep : Pairwise fun i k => IndepFun (z i) (z k) μ
  /-- The new context is independent of the training contexts. -/
  test : IndepFun (fun ω i => z i ω) z₀ μ
  /-- The hidden parts `P z_i` are independent of the visible parts `(I - P) z_i`. -/
  split : IndepFun (fun ω i => proj (ker A) (z i ω)) (fun ω i => z i ω - proj (ker A) (z i ω)) μ
  /-- The whitened design has linearly independent columns almost surely. -/
  full : LinIndepAE μ fun ω => wdesign v fun i => z i ω

theorem measurable_matrix_of {f : Ω → Fin m → Fin p → ℝ}
    (hf : ∀ i j, Measurable fun ω => f ω i j) :
    Measurable fun ω => (Matrix.of (f ω) : Matrix (Fin m) (Fin p) ℝ) :=
  measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => hf i j

theorem continuous_linear {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (T : Z →ₗ[ℝ] W) : Continuous T :=
  LinearMap.continuous_of_finiteDimensional T

/-- The scalar regression model of one response coordinate `b`. -/
theorem latent_model (A : Z →ₗ[ℝ] X) (B : Z →ₗ[ℝ] Y) {v : Fin p → Z} (hv : Orthonormal ℝ v)
    (hspan : Submodule.span ℝ (Set.range v) = (ker A)ᗮ) {z : Fin m → Ω → Z} {z₀ : Ω → Z}
    (hG : LatentInputs μ A v z z₀) (b : Y) :
    Model μ (fun ω => wdesign v fun i => z i ω)
      (fun ω i => ⟪B (proj (ker A) (z i ω)), b⟫) (fun ω j => ⟪z₀ ω, v j⟫)
      (fun ω => ⟪B (proj (ker A) (z₀ ω)), b⟫) (‖adjoint (B ∘ₗ proj (ker A)) b‖ ^ 2) := by
  set P := proj (ker A)
  set a := adjoint (B ∘ₗ P) b
  have ha : ∀ x : Z, ⟪B (P x), b⟫ = ⟪x, a⟫ := fun x => by
    rw [adjoint_inner_right]
    rfl
  have cP : Continuous P := continuous_linear P
  have cB : Continuous B := continuous_linear B
  -- measurable maps on the training block and on a single state
  let Φ : (Fin m → Z) → Matrix (Fin m) (Fin p) ℝ := fun zs => wdesign v zs
  let Ψ : (Fin m → Z) → Fin m → ℝ := fun hs i => ⟪B (hs i), b⟫
  have hΦ : Measurable Φ := measurable_matrix_of fun i j =>
    (measurable_inner_const (v j)).comp (measurable_pi_apply i)
  have hΨ : Measurable Ψ := measurable_pi_lambda _ fun i =>
    ((continuous_inner_const b).comp cB).measurable.comp (measurable_pi_apply i)
  have hPm : Measurable fun zs : Fin m → Z => fun i => P (zs i) :=
    measurable_pi_lambda _ fun i => cP.measurable.comp (measurable_pi_apply i)
  have hzs : Measurable fun ω i => z i ω := measurable_pi_lambda _ hG.meas
  have hX : Measurable fun ω => wdesign v fun i => z i ω := hΦ.comp hzs
  have he : Measurable fun ω i => ⟪B (P (z i ω)), b⟫ := (hΨ.comp hPm).comp hzs
  have hx₀ : Measurable fun ω j => ⟪z₀ ω, v j⟫ :=
    measurable_pi_lambda _ fun j => (measurable_inner_const (v j)).comp hG.meas₀
  have he₀ : Measurable fun ω => ⟪B (P (z₀ ω)), b⟫ :=
    ((continuous_inner_const b).comp (cB.comp cP)).measurable.comp hG.meas₀
  -- the residuals as inner products with `a`
  have hint : ∀ i, Integrable (fun ω => ⟪z i ω, a⟫) μ := fun i =>
    integrable_inner_of_iso (hG.meas i) (hG.iso i) a
  have hmom : ∀ i k, Integrable (fun ω => ⟪B (P (z i ω)), b⟫ * ⟪B (P (z k ω)), b⟫) μ ∧
      ∫ ω, ⟪B (P (z i ω)), b⟫ * ⟪B (P (z k ω)), b⟫ ∂μ = if i = k then ‖a‖ ^ 2 else 0 := by
    intro i k
    simp only [ha]
    split_ifs with hik
    · subst hik
      have h := hG.iso i a
      simp only [← sq, one_mul] at h ⊢
      exact h
    · have hI := (hG.indep hik).comp (measurable_inner_const a) (measurable_inner_const a)
      refine ⟨hI.integrable_mul (hint i) (hint k), ?_⟩
      have h2 : ∫ ω, ⟪z i ω, a⟫ * ⟪z k ω, a⟫ ∂μ =
          (∫ ω, ⟪z i ω, a⟫ ∂μ) * ∫ ω, ⟪z k ω, a⟫ ∂μ :=
        hI.integral_mul_of_integrable (hint i) (hint k)
      rw [h2, hG.mean i a, zero_mul]
  -- independence of the design and the residuals
  have hUe : IndepFun (fun ω => wdesign v fun i => z i ω)
      (fun ω i => ⟪B (P (z i ω)), b⟫) μ := by
    have h := hG.split.symm.comp hΦ hΨ
    have e1 : (Φ ∘ fun ω i => z i ω - P (z i ω)) = fun ω => wdesign v fun i => z i ω := by
      funext ω
      ext i j
      simp only [Φ, Function.comp_apply, wdesign, Matrix.of_apply]
      exact inner_sub_proj A hspan (z i ω) j
    rw [e1] at h
    exact h
  refine
    { measX := hX
      meas_e := he
      meas_x₀ := hx₀
      meas_e₀ := he₀
      full := isUnit_ae hG.full
      white := whiteGiven_of_indep hUe hmom
      indep := ?_
      cov₀ := ?_
      cross₀ := ?_
      var₀ := ?_ }
  · have hF : Measurable fun zs : Fin m → Z => (Φ zs, Ψ fun i => P (zs i)) :=
      hΦ.prodMk (hΨ.comp hPm)
    have hG' : Measurable fun x : Z => ((fun j => ⟪x, v j⟫ : Fin p → ℝ), ⟪B (P x), b⟫) :=
      (measurable_pi_lambda _ fun j => measurable_inner_const (v j)).prodMk
        ((continuous_inner_const b).comp (cB.comp cP)).measurable
    exact hG.test.comp hF hG'
  · intro j l
    have h := integral_inner_mul_inner hG.iso₀ (v j) (v l)
    rw [orthonormal_iff_ite.1 hv j l] at h
    exact h
  · intro j
    have h := integral_inner_mul_inner hG.iso₀ (v j) a
    simp only [ha]
    refine ⟨h.1, ?_⟩
    rw [h.2, adjoint_inner_right, LinearMap.comp_apply, proj_v A hspan, map_zero, inner_zero_left]
  · simp only [ha]
    have h := hG.iso₀ a
    rw [one_mul] at h
    exact h

/-- `Σ_c ‖(B P)ᵀ b_c‖² = hs (B P) = H` over an orthonormal basis of the response space. -/
theorem sum_sigma (A : Z →ₗ[ℝ] X) (B : Z →ₗ[ℝ] Y) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℝ Y) :
    ∑ c, ‖adjoint (B ∘ₗ proj (ker A)) (b c)‖ ^ 2 = floor A B := by
  rw [floor, ← hs_adjoint, hs_eq_sum b]

/-- The squared error of the OLS predictor is the sum over response coordinates of the scalar
OLS errors. -/
theorem norm_err_sq (A : Z →ₗ[ℝ] X) (B : Z →ₗ[ℝ] Y) {v : Fin p → Z} (hv : Orthonormal ℝ v)
    (hspan : Submodule.span ℝ (Set.range v) = (ker A)ᗮ) (c : X →ₗ[ℝ] (Fin p → ℝ))
    (hc : ker (c ∘ₗ A) = ker A) {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ Y)
    (zs : Fin m → Z) (z₀ : Z) :
    ‖B z₀ - olsPredict (rdesign c fun i => A (zs i)) (fun i => B (zs i)) (c (A z₀))‖ ^ 2 =
      ∑ k, predErr (fun j => ⟪B (v j), b k⟫) (wdesign v zs)
        (fun i => ⟪B (proj (ker A) (zs i)), b k⟫) (fun j => ⟪z₀, v j⟫)
        ⟪B (proj (ker A) z₀), b k⟫ ^ 2 := by
  rw [← b.sum_sq_norm_inner]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Real.norm_eq_abs, sq_abs, real_inner_comm, err_coord A B hv hspan c hc, neg_sq]

/-- Proposition `prop:contexts`, generic form: OLS fitted on `m ≥ p + 2` independent training
contexts with exact readouts has expected error `H (m - 1) / (m - p - 1)`. -/
theorem latent_risk (A : Z →ₗ[ℝ] X) (B : Z →ₗ[ℝ] Y) {v : Fin p → Z} (hv : Orthonormal ℝ v)
    (hspan : Submodule.span ℝ (Set.range v) = (ker A)ᗮ) (c : X →ₗ[ℝ] (Fin p → ℝ))
    (hc : ker (c ∘ₗ A) = ker A) {z : Fin m → Ω → Z} {z₀ : Ω → Z}
    (hG : LatentInputs μ A v z z₀) (hdiag : DiagMean μ fun ω => wdesign v fun i => z i ω)
    (hmp : p + 2 ≤ m) :
    Integrable (fun ω => ‖B (z₀ ω) - olsPredict (rdesign c fun i => A (z i ω))
      (fun i => B (z i ω)) (c (A (z₀ ω)))‖ ^ 2) μ ∧
    ∫ ω, ‖B (z₀ ω) - olsPredict (rdesign c fun i => A (z i ω))
      (fun i => B (z i ω)) (c (A (z₀ ω)))‖ ^ 2 ∂μ =
      floor A B * (((m : ℝ) - 1) / ((m : ℝ) - p - 1)) := by
  classical
  let b := stdOrthonormalBasis ℝ Y
  have hfun : (fun ω => ‖B (z₀ ω) - olsPredict (rdesign c fun i => A (z i ω))
      (fun i => B (z i ω)) (c (A (z₀ ω)))‖ ^ 2) = fun ω =>
      ∑ k, predErr (fun j => ⟪B (v j), b k⟫) (wdesign v fun i => z i ω)
        (fun i => ⟪B (proj (ker A) (z i ω)), b k⟫) (fun j => ⟪z₀ ω, v j⟫)
        ⟪B (proj (ker A) (z₀ ω)), b k⟫ ^ 2 := by
    funext ω
    exact norm_err_sq A B hv hspan c hc b _ _
  rw [hfun, ← sum_sigma A B b]
  exact risk_sum (fun k j => ⟪B (v j), b k⟫) (fun k => latent_model A B hv hspan hG (b k))
    hG.full hdiag hmp

/-- Proposition `prop:contexts`, divergence: for `H > 0`, if `E[1 / ‖(I - P_{-j}) u_j‖²] = ∞`
for a column of the whitened design (the case `m ∈ {p, p + 1}` for Gaussian states), the
expected error of OLS is infinite. -/
theorem latent_infinite (A : Z →ₗ[ℝ] X) (B : Z →ₗ[ℝ] Y) {v : Fin p → Z} (hv : Orthonormal ℝ v)
    (hspan : Submodule.span ℝ (Set.range v) = (ker A)ᗮ) (c : X →ₗ[ℝ] (Fin p → ℝ))
    (hc : ker (c ∘ₗ A) = ker A) {z : Fin m → Ω → Z} {z₀ : Ω → Z}
    (hG : LatentInputs μ A v z z₀) (hH : 0 < floor A B) {j : Fin p}
    (hn : ¬ Integrable (fun ω => 1 / ‖resid (wdesign v fun i => z i ω) j‖ ^ 2) μ) :
    ∫⁻ ω, ENNReal.ofReal (‖B (z₀ ω) - olsPredict (rdesign c fun i => A (z i ω))
      (fun i => B (z i ω)) (c (A (z₀ ω)))‖ ^ 2) ∂μ = ⊤ := by
  classical
  let b := stdOrthonormalBasis ℝ Y
  rw [← sum_sigma A B b] at hH
  obtain ⟨k, -, hk⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ)
    (f := fun _ => (0 : ℝ)) (g := fun k => ‖adjoint (B ∘ₗ proj (ker A)) (b k)‖ ^ 2)
    (by simpa using hH)
  have htop := risk_infinite (latent_model A B hv hspan hG (b k)) (fun j => ⟪B (v j), b k⟫)
    hG.full hk hn
  rw [eq_top_iff, ← htop]
  refine lintegral_mono fun ω => ENNReal.ofReal_le_ofReal ?_
  rw [norm_err_sq A B hv hspan c hc b]
  exact Finset.single_le_sum (f := fun k => predErr (fun j => ⟪B (v j), b k⟫)
    (wdesign v fun i => z i ω) (fun i => ⟪B (proj (ker A) (z i ω)), b k⟫)
    (fun j => ⟪z₀ ω, v j⟫) ⟪B (proj (ker A) (z₀ ω)), b k⟫ ^ 2)
    (fun k _ => sq_nonneg _) (Finset.mem_univ k)

end Latent

/-- For `m < p` ordinary least squares is not determined: the Gram matrix of any design with
fewer rows than columns is singular. -/
theorem not_determined (hmp : m < p) (D : Matrix (Fin m) (Fin p) ℝ) :
    ¬ IsUnit (gram D).det :=
  not_isUnit_of_lt hmp D

end Ceiling.OLS
