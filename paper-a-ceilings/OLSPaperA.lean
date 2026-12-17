import OLSLatent
import OLSNoisy
import OLSCondExp
import Contexts

/-!
# Paper A, Section 6: how many training contexts

Statements in the form of the paper, with the Gaussian inputs as explicit hypotheses
(`LatentInputs`, `DiagMean`, or the non-integrability of `1 / ‖(I - P_{-j}) u_j‖²`).

* `prop_contexts`: for `m ≥ p + 2`, `p = rank A` and
  `E ‖B z₀ - F̂_m(A z₀)‖² = H (m - 1) / (m - p - 1)`;
* `prop_contexts_infinite`: the expectation is infinite when `H > 0` and
  `E[1 / ‖(I - P_{-j}) u_j‖²] = ∞` (the case `m ∈ {p, p + 1}`);
* `prop_contexts_undetermined`: for `m < p` least squares is not determined;
* `cor_contexts`: the mean baseline has error `H + V`, and least squares beats it exactly when
  `m > 1 + p (1 + H / V)`;
* `cor_contexts_response_noise`: with response noise of variance `ν` the residual is `H + ν`,
  the baseline `H + ν + V`, and the threshold `m > 1 + p (1 + (H + ν) / V)`.

The noisy-readout statement is `noisy_contexts` in `OLSNoisy`; duplicated records are
`Contexts.dup_minimizers`.
-/

namespace Ceiling.OLS
open MeasureTheory ProbabilityTheory LinearMap Ceiling.Linear Ceiling.Moments Module

section PaperA
set_option linter.unusedSectionVars false
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z X Y : Type*}
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z]
  [AddCommGroup X] [Module ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
variable {m p : ℕ}

theorem denom_pos (hmp : p + 2 ≤ m) : 0 < (m : ℝ) - p - 1 := by
  have : ((p + 2 : ℕ) : ℝ) ≤ m := Nat.cast_le.2 hmp
  push_cast at this
  linarith

/-- Proposition `prop:contexts` (finite case). `F̂_m` is the ordinary least squares predictor
fitted on `m ≥ p + 2` training contexts with exact readouts, the readout restricted to its range
(coordinates `c` with `ker (c ∘ A) = ker A`), and `p = rank A`. -/
theorem prop_contexts (A : Z →ₗ[ℝ] X) (B : Z →ₗ[ℝ] Y) {v : Fin p → Z} (hv : Orthonormal ℝ v)
    (hspan : Submodule.span ℝ (Set.range v) = (ker A)ᗮ) (c : X →ₗ[ℝ] (Fin p → ℝ))
    (hc : ker (c ∘ₗ A) = ker A) {z : Fin m → Ω → Z} {z₀ : Ω → Z}
    (hG : LatentInputs μ A v z z₀) (hdiag : DiagMean μ fun ω => wdesign v fun i => z i ω)
    (hmp : p + 2 ≤ m) :
    p = finrank ℝ (range A) ∧
    Integrable (fun ω => ‖B (z₀ ω) - olsPredict (rdesign c fun i => A (z i ω))
      (fun i => B (z i ω)) (c (A (z₀ ω)))‖ ^ 2) μ ∧
    ∫ ω, ‖B (z₀ ω) - olsPredict (rdesign c fun i => A (z i ω))
      (fun i => B (z i ω)) (c (A (z₀ ω)))‖ ^ 2 ∂μ =
      floor A B * (((m : ℝ) - 1) / ((m : ℝ) - p - 1)) :=
  ⟨p_eq_rank A hv hspan, latent_risk A B hv hspan c hc hG hdiag hmp⟩

/-- Proposition `prop:contexts` (divergence). For `H > 0`, if `E[1 / ‖(I - P_{-j}) u_j‖²] = ∞`
for some column of the whitened design, which is the case `m ∈ {p, p + 1}` for Gaussian
states, the expected error is infinite. -/
theorem prop_contexts_infinite (A : Z →ₗ[ℝ] X) (B : Z →ₗ[ℝ] Y) {v : Fin p → Z}
    (hv : Orthonormal ℝ v) (hspan : Submodule.span ℝ (Set.range v) = (ker A)ᗮ)
    (c : X →ₗ[ℝ] (Fin p → ℝ)) (hc : ker (c ∘ₗ A) = ker A) {z : Fin m → Ω → Z} {z₀ : Ω → Z}
    (hG : LatentInputs μ A v z z₀) (hH : 0 < floor A B) {j : Fin p}
    (hn : ¬ Integrable (fun ω => 1 / ‖resid (wdesign v fun i => z i ω) j‖ ^ 2) μ) :
    ∫⁻ ω, ENNReal.ofReal (‖B (z₀ ω) - olsPredict (rdesign c fun i => A (z i ω))
      (fun i => B (z i ω)) (c (A (z₀ ω)))‖ ^ 2) ∂μ = ⊤ :=
  latent_infinite A B hv hspan c hc hG hH hn

/-- Proposition `prop:contexts` (`m < p`): least squares is not determined, since the Gram
matrix of the training readouts is singular for every set of training contexts. -/
theorem prop_contexts_undetermined (hmp : m < p) (A : Z →ₗ[ℝ] X) (c : X →ₗ[ℝ] (Fin p → ℝ))
    (zs : Fin m → Z) : ¬ IsUnit (gram (rdesign c fun i => A (zs i))).det :=
  not_isUnit_of_lt hmp _

/-- Corollary `cor:contexts`. The mean baseline has error `H + V`, and for `V > 0` least squares
beats it exactly when `m > 1 + p (1 + H / V)`. -/
theorem cor_contexts (A : Z →ₗ[ℝ] X) (B : Z →ₗ[ℝ] Y) {v : Fin p → Z} (hv : Orthonormal ℝ v)
    (hspan : Submodule.span ℝ (Set.range v) = (ker A)ᗮ) (c : X →ₗ[ℝ] (Fin p → ℝ))
    (hc : ker (c ∘ₗ A) = ker A) {z : Fin m → Ω → Z} {z₀ : Ω → Z}
    (hG : LatentInputs μ A v z z₀) (hdiag : DiagMean μ fun ω => wdesign v fun i => z i ω)
    (hmp : p + 2 ≤ m) (hV : 0 < visible A B) :
    ∫ ω, ‖B (z₀ ω)‖ ^ 2 ∂μ = floor A B + visible A B ∧
    (∫ ω, ‖B (z₀ ω) - olsPredict (rdesign c fun i => A (z i ω))
      (fun i => B (z i ω)) (c (A (z₀ ω)))‖ ^ 2 ∂μ < ∫ ω, ‖B (z₀ ω)‖ ^ 2 ∂μ ↔
      1 + p * (1 + floor A B / visible A B) < m) := by
  have hbase : ∫ ω, ‖B (z₀ ω)‖ ^ 2 ∂μ = floor A B + visible A B := by
    rw [integral_norm_sq hG.iso₀ B, one_mul]
    exact hs_split B (proj (ker A)) (proj_adjoint _) (proj_idem _)
  refine ⟨hbase, ?_⟩
  rw [hbase, (latent_risk A B hv hspan c hc hG hdiag hmp).2, ← mul_div_assoc]
  exact Contexts.beats_iff_hidden (denom_pos hmp) hV

end PaperA

section PaperANoise
set_option linter.unusedSectionVars false
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z X Y W : Type*}
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [AddCommGroup X] [Module ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasurableSpace (Aug Z W)] [BorelSpace (Aug Z W)]
variable {m p : ℕ}

theorem hs_respB (B : Z →ₗ[ℝ] Y) (S : W →ₗ[ℝ] Y) : hs (respB B S) = hs B + hs S := by
  have e1 : respB B S ∘ₗ augInl = B := by
    ext z
    simp only [respB, LinearMap.comp_apply, LinearMap.add_apply, augFst_inl, augSnd_inl,
      map_zero, add_zero]
  have e2 : respB B S ∘ₗ augInr = S := by
    ext w
    simp only [respB, LinearMap.comp_apply, LinearMap.add_apply, augFst_inr, augSnd_inr,
      map_zero, zero_add]
  rw [hs_aug, e1, e2]

/-- Corollary `cor:contexts` with response noise of variance `ν = hs S`: the residual is
`H + ν`, the mean baseline has error `H + ν + V`, and least squares beats it exactly when
`m > 1 + p (1 + (H + ν) / V)`. -/
theorem cor_contexts_response_noise (A : Z →ₗ[ℝ] X) (B : Z →ₗ[ℝ] Y) (S : W →ₗ[ℝ] Y)
    {v : Fin p → Aug Z W} (hv : Orthonormal ℝ v)
    (hspan : Submodule.span ℝ (Set.range v) = (ker (respA (W := W) A))ᗮ)
    (c : X →ₗ[ℝ] (Fin p → ℝ)) (hc : ker (c ∘ₗ A) = ker A)
    {z : Fin m → Ω → Z} {ζ : Fin m → Ω → W} {z₀ : Ω → Z} {ζ₀ : Ω → W}
    (hG : LatentInputs μ (respA A) v (fun i ω => augMk (z i ω) (ζ i ω))
      (fun ω => augMk (z₀ ω) (ζ₀ ω)))
    (hdiag : DiagMean μ fun ω => wdesign v fun i => augMk (z i ω) (ζ i ω))
    (hmp : p + 2 ≤ m) (hV : 0 < visible A B) :
    ∫ ω, ‖B (z₀ ω) + S (ζ₀ ω)‖ ^ 2 ∂μ = floor A B + hs S + visible A B ∧
    (∫ ω, ‖(B (z₀ ω) + S (ζ₀ ω)) - olsPredict (rdesign c fun i => A (z i ω))
      (fun i => B (z i ω) + S (ζ i ω)) (c (A (z₀ ω)))‖ ^ 2 ∂μ <
        ∫ ω, ‖B (z₀ ω) + S (ζ₀ ω)‖ ^ 2 ∂μ ↔
      1 + p * (1 + (floor A B + hs S) / visible A B) < m) := by
  have hbase : ∫ ω, ‖B (z₀ ω) + S (ζ₀ ω)‖ ^ 2 ∂μ = floor A B + hs S + visible A B := by
    have h := integral_norm_sq hG.iso₀ (respB B S)
    simp only [respB_mk, one_mul, hs_respB] at h
    rw [h, hs_split B (proj (ker A)) (proj_adjoint _) (proj_idem _)]
    simp only [floor, visible]
    ring
  refine ⟨hbase, ?_⟩
  rw [hbase, (response_noise_contexts A B S hv hspan c hc hG hdiag hmp).2.2.2, ← mul_div_assoc]
  exact Contexts.beats_iff_noise (denom_pos hmp) hV

end PaperANoise

end Ceiling.OLS
