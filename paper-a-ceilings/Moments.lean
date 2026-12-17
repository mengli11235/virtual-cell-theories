import Aniso
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Expected squared errors

The ceilings in `Linear`, `Cells` and `Aniso` are stated as Hilbert–Schmidt quantities.
This module identifies them with expectations over a random state.

A random state `z` is isotropic with scale `s` when `E⟨z, v⟩² = s ‖v‖²` for every direction
`v`, which is the identity covariance up to the scale `s` (no Gaussian assumption and no
mean-zero assumption are needed for second moments).

* `integral_norm_sq`: `E ‖N z‖² = s · hs N`;
* `integral_inner_eq_zero`: uncorrelated state and noise give a vanishing cross term;
* `linear_risk`: the expected error of a linear predictor is `risk A B F`;
* `noisy_risk`: with readout noise `R ξ`, `ξ` isotropic with scale `τ` and uncorrelated with
  the state, the expected error is `grisk A B τ R F = hs (B - F A) + τ hs (F R)`;
* `isotropic_risk`: the case `R = id`, which is `nrisk` of `Cells`.
-/

namespace Ceiling.Moments
open MeasureTheory LinearMap Ceiling.Linear Finset

section Moments
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
variable {Z Y : Type*}
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Second moments `E⟨z, v⟩² = s ‖v‖²` in every direction `v`. -/
def Isotropic (s : ℝ) (z : Ω → Z) : Prop :=
  ∀ v : Z, Integrable (fun ω => (inner (z ω) v : ℝ) ^ 2) μ ∧
    ∫ ω, (inner (z ω) v : ℝ) ^ 2 ∂μ = s * ‖v‖ ^ 2

/-- State and noise are uncorrelated in every pair of directions. -/
def Uncorrelated {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (z : Ω → Z) (ξ : Ω → X) : Prop :=
  ∀ (v : Z) (w : X), Integrable (fun ω => (inner (z ω) v : ℝ) * inner (ξ ω) w) μ ∧
    ∫ ω, (inner (z ω) v : ℝ) * inner (ξ ω) w ∂μ = 0

theorem hs_adjoint (N : Z →ₗ[ℝ] Y) : hs (adjoint N) = hs N := by
  unfold hs
  rw [adjoint_adjoint]
  exact trace_comp_comm' (adjoint N) N

/-- `‖N x‖²` in the coordinates of an orthonormal basis of the response space. -/
theorem norm_sq_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ Y)
    (N : Z →ₗ[ℝ] Y) (x : Z) :
    ‖N x‖ ^ 2 = ∑ i, (inner x (adjoint N (b i)) : ℝ) ^ 2 := by
  rw [← b.sum_sq_norm_inner (N x)]
  refine sum_congr rfl fun i _ => ?_
  rw [adjoint_inner_right, real_inner_comm, Real.norm_eq_abs, sq_abs]

variable {μ}

theorem integrable_norm_sq {s : ℝ} {z : Ω → Z} (hz : Isotropic μ s z) (N : Z →ₗ[ℝ] Y) :
    Integrable (fun ω => ‖N (z ω)‖ ^ 2) μ := by
  let b := stdOrthonormalBasis ℝ Y
  simp_rw [norm_sq_eq_sum b N]
  exact integrable_finset_sum _ fun i _ => (hz _).1

/-- The expected squared norm of `N z` is `s · hs N`. -/
theorem integral_norm_sq {s : ℝ} {z : Ω → Z} (hz : Isotropic μ s z) (N : Z →ₗ[ℝ] Y) :
    ∫ ω, ‖N (z ω)‖ ^ 2 ∂μ = s * hs N := by
  classical
  let b := stdOrthonormalBasis ℝ Y
  simp_rw [norm_sq_eq_sum b N]
  rw [integral_finset_sum _ fun i _ => (hz _).1, ← hs_adjoint, hs_eq_sum b (adjoint N),
    mul_sum]
  exact sum_congr rfl fun i _ => (hz _).2

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

theorem inner_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ Y)
    (M : Z →ₗ[ℝ] Y) (N : X →ₗ[ℝ] Y) (x : Z) (e : X) :
    (inner (M x) (N e) : ℝ) =
      ∑ i, (inner x (adjoint M (b i)) : ℝ) * inner e (adjoint N (b i)) := by
  rw [← b.sum_inner_mul_inner (M x) (N e)]
  refine sum_congr rfl fun i _ => ?_
  rw [adjoint_inner_right, adjoint_inner_right, real_inner_comm (b i) (N e)]

theorem integrable_inner {z : Ω → Z} {ξ : Ω → X} (hc : Uncorrelated μ z ξ)
    (M : Z →ₗ[ℝ] Y) (N : X →ₗ[ℝ] Y) :
    Integrable (fun ω => (inner (M (z ω)) (N (ξ ω)) : ℝ)) μ := by
  let b := stdOrthonormalBasis ℝ Y
  simp_rw [inner_eq_sum b M N]
  exact integrable_finset_sum _ fun i _ => (hc _ _).1

/-- Uncorrelated state and noise contribute no cross term. -/
theorem integral_inner_eq_zero {z : Ω → Z} {ξ : Ω → X} (hc : Uncorrelated μ z ξ)
    (M : Z →ₗ[ℝ] Y) (N : X →ₗ[ℝ] Y) :
    ∫ ω, (inner (M (z ω)) (N (ξ ω)) : ℝ) ∂μ = 0 := by
  let b := stdOrthonormalBasis ℝ Y
  simp_rw [inner_eq_sum b M N]
  rw [integral_finset_sum _ fun i _ => (hc _ _).1]
  exact sum_eq_zero fun i _ => (hc _ _).2

omit [FiniteDimensional ℝ X] in
/-- The expected squared error of a linear predictor on an isotropic state is `risk`. -/
theorem linear_risk {z : Ω → Z} (hz : Isotropic μ 1 z) (A : Z →ₗ[ℝ] X) (B : Z →ₗ[ℝ] Y)
    (F : X →ₗ[ℝ] Y) :
    ∫ ω, ‖B (z ω) - F (A (z ω))‖ ^ 2 ∂μ = risk A B F := by
  have h := integral_norm_sq hz (B - F ∘ₗ A)
  rw [one_mul] at h
  rw [risk, ← h]
  rfl

/-- With readout `A z + R ξ`, the expected squared error of a linear predictor is `grisk`. -/
theorem noisy_risk {τ : ℝ} {z : Ω → Z} {ξ : Ω → X} (hz : Isotropic μ 1 z)
    (hξ : Isotropic μ τ ξ) (hc : Uncorrelated μ z ξ) (A : Z →ₗ[ℝ] X) (B : Z →ₗ[ℝ] Y)
    (R : X →ₗ[ℝ] X) (F : X →ₗ[ℝ] Y) :
    ∫ ω, ‖B (z ω) - F (A (z ω) + R (ξ ω))‖ ^ 2 ∂μ = Aniso.grisk A B τ R F := by
  set M := B - F ∘ₗ A
  set N := F ∘ₗ R
  have hpt : ∀ ω, ‖B (z ω) - F (A (z ω) + R (ξ ω))‖ ^ 2 =
      ‖M (z ω)‖ ^ 2 - 2 * (inner (M (z ω)) (N (ξ ω)) : ℝ) + ‖N (ξ ω)‖ ^ 2 := by
    intro ω
    rw [← norm_sub_sq_real]
    congr 2
    simp only [M, N, LinearMap.sub_apply, LinearMap.comp_apply, map_add]
    abel
  simp_rw [hpt]
  have i1 := integrable_norm_sq hz M
  have i2 := (integrable_inner hc M N).const_mul 2
  have i3 := integrable_norm_sq hξ N
  rw [integral_add (f := fun ω => ‖M (z ω)‖ ^ 2 - 2 * (inner (M (z ω)) (N (ξ ω)) : ℝ))
      (i1.sub i2) i3, integral_sub i1 i2, integral_const_mul,
    integral_norm_sq hz, integral_norm_sq hξ, integral_inner_eq_zero hc, one_mul]
  simp only [Aniso.grisk, M, N]
  ring

/-- Isotropic readout noise of variance `τ`: the expected error is `nrisk` of `Cells`. -/
theorem isotropic_risk {τ : ℝ} {z : Ω → Z} {ξ : Ω → X} (hz : Isotropic μ 1 z)
    (hξ : Isotropic μ τ ξ) (hc : Uncorrelated μ z ξ) (A : Z →ₗ[ℝ] X) (B : Z →ₗ[ℝ] Y)
    (F : X →ₗ[ℝ] Y) :
    ∫ ω, ‖B (z ω) - F (A (z ω) + ξ ω)‖ ^ 2 ∂μ = Cells.nrisk A B τ F := by
  have h := noisy_risk hz hξ hc A B LinearMap.id F
  simp only [LinearMap.id_apply, Aniso.grisk, LinearMap.comp_id] at h
  rw [h, Cells.nrisk]

end Moments
end Ceiling.Moments
