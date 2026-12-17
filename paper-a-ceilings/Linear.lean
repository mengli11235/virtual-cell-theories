import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# The linear ceiling for a new context

The latent state `z` of a context is isotropic (mean zero, identity covariance); a general
covariance `S Sᵀ` reduces to this case by replacing `A, B` with `A ∘ S, B ∘ S`.
For a linear predictor `F` from the control, the expected squared error is
`hs (B - F ∘ A) = tr((B - F A)ᵀ (B - F A))`.

Main results, with `K = ker A` and `P` the orthogonal projection onto `K`:

* `risk_eq`: every risk splits into `hs (B ∘ P)` plus a nonnegative remainder;
* `floor_le`, `exists_optimal`: the least risk is exactly `floor = hs (B ∘ P)`;
* `baseline_eq`: the shared-effect baseline (`F = 0`) pays `floor + visible`;
* `floor_eq_zero_iff`: the floor vanishes iff `ker A ≤ ker B` (structural identifiability);
* `floor_rank`: the unpredictable part has rank `dim B(ker A)`, the hidden dimension
  `h` of the finite-panel modules;
* `floor_antitone`: a control that sees more (smaller kernel) has a lower floor.
-/

namespace Ceiling.Linear
open LinearMap Module

section HS
variable {Z Y : Type*}
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- Expected squared norm of `N z` for an isotropic random state `z`. -/
noncomputable def hs (N : Z →ₗ[ℝ] Y) : ℝ := trace ℝ Z (adjoint N ∘ₗ N)

omit [FiniteDimensional ℝ Z] in
theorem trace_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ Z)
    (T : Z →ₗ[ℝ] Z) : trace ℝ Z T = ∑ i, (inner (b i) (T (b i)) : ℝ) := by
  rw [trace_eq_matrix_trace ℝ b.toBasis, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply,
    b.repr_apply_apply, b.coe_toBasis]

/-- The same quantity as a sum of squared norms over any orthonormal basis. -/
theorem hs_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ Z)
    (N : Z →ₗ[ℝ] Y) : hs N = ∑ i, ‖N (b i)‖ ^ 2 := by
  rw [hs, trace_eq_sum b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [comp_apply, adjoint_inner_right, real_inner_self_eq_norm_sq]

theorem hs_nonneg (N : Z →ₗ[ℝ] Y) : 0 ≤ hs N := by
  classical
  rw [hs_eq_sum (stdOrthonormalBasis ℝ Z)]
  exact Finset.sum_nonneg fun i _ => by positivity

theorem hs_eq_zero_iff (N : Z →ₗ[ℝ] Y) : hs N = 0 ↔ N = 0 := by
  classical
  let b := stdOrthonormalBasis ℝ Z
  rw [hs_eq_sum b]
  constructor
  · intro h
    have h' := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp h
    apply b.toBasis.ext
    intro i
    rw [b.coe_toBasis, zero_apply]
    have h2 : ‖N (b i)‖ ^ 2 = 0 := h' i (Finset.mem_univ i)
    exact norm_eq_zero.mp (pow_eq_zero_iff (n := 2) two_ne_zero |>.mp h2)
  · rintro rfl
    simp

theorem adjoint_id_lin : adjoint (LinearMap.id : Z →ₗ[ℝ] Z) = LinearMap.id :=
  ((eq_adjoint_iff _ _).mpr fun _ _ => rfl).symm

/-- For a self-adjoint idempotent `E`, `hs (M ∘ E) = tr (Mᵀ M E)`. -/
theorem hs_comp_proj (M : Z →ₗ[ℝ] Y) (E : Z →ₗ[ℝ] Z) (hE : adjoint E = E)
    (hEE : E ∘ₗ E = E) : hs (M ∘ₗ E) = trace ℝ Z ((adjoint M ∘ₗ M) ∘ₗ E) := by
  rw [hs, adjoint_comp, hE]
  calc trace ℝ Z ((E ∘ₗ adjoint M) ∘ₗ (M ∘ₗ E))
      = trace ℝ Z (E ∘ₗ ((adjoint M ∘ₗ M) ∘ₗ E)) := rfl
    _ = trace ℝ Z (((adjoint M ∘ₗ M) ∘ₗ E) ∘ₗ E) := trace_comp_comm' _ _
    _ = trace ℝ Z ((adjoint M ∘ₗ M) ∘ₗ E) := by rw [comp_assoc, hEE]

/-- Pythagoras for the expected squared error along complementary orthogonal projections. -/
theorem hs_split (M : Z →ₗ[ℝ] Y) (E : Z →ₗ[ℝ] Z) (hE : adjoint E = E)
    (hEE : E ∘ₗ E = E) : hs M = hs (M ∘ₗ E) + hs (M ∘ₗ (LinearMap.id - E)) := by
  have hF : adjoint (LinearMap.id - E) = LinearMap.id - E := by
    rw [map_sub, adjoint_id_lin, hE]
  have hFF : (LinearMap.id - E) ∘ₗ (LinearMap.id - E) = LinearMap.id - E := by
    ext z
    have := LinearMap.congr_fun hEE z
    simp only [comp_apply, sub_apply, id_apply, map_sub] at this ⊢
    rw [this]
    abel
  rw [hs_comp_proj M E hE hEE, hs_comp_proj M _ hF hFF, ← map_add, ← comp_add,
    add_sub_cancel, comp_id, hs]

end HS

section Projection
variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]

/-- Orthogonal projection onto `K`, as an endomorphism. -/
noncomputable def proj (K : Submodule ℝ Z) : Z →ₗ[ℝ] Z :=
  K.subtype ∘ₗ (K.orthogonalProjection : Z →ₗ[ℝ] K)

theorem proj_mem (K : Submodule ℝ Z) (z : Z) : proj K z ∈ K :=
  (K.orthogonalProjection z).2

theorem proj_of_mem {K : Submodule ℝ Z} {z : Z} (h : z ∈ K) : proj K z = z :=
  (Submodule.orthogonalProjection_eq_self_iff (K := K)).mpr h

theorem proj_adjoint (K : Submodule ℝ Z) : adjoint (proj K) = proj K :=
  ((eq_adjoint_iff _ _).mpr fun x y => K.orthogonalProjection_isSymmetric x y).symm

theorem proj_idem (K : Submodule ℝ Z) : proj K ∘ₗ proj K = proj K := by
  ext z
  exact proj_of_mem (proj_mem K z)

theorem range_proj (K : Submodule ℝ Z) : range (proj K) = K := by
  apply le_antisymm
  · rintro _ ⟨z, rfl⟩
    exact proj_mem K z
  · intro z hz
    exact ⟨z, proj_of_mem hz⟩

end Projection

section Decoder
variable {Z X Y : Type*} [AddCommGroup Z] [Module ℝ Z] [AddCommGroup X] [Module ℝ X]
  [AddCommGroup Y] [Module ℝ Y]

/-- A linear map `C` factors through `A` when `ker A ≤ ker C`
(same construction as `VCC.linear_decoder_iff_ker` in `Identifiability`). -/
theorem exists_decoder (A : Z →ₗ[ℝ] X) (C : Z →ₗ[ℝ] Y) (hk : ker A ≤ ker C) :
    ∃ L : X →ₗ[ℝ] Y, L ∘ₗ A = C := by
  let D : range A →ₗ[ℝ] Y :=
    ((ker A).liftQ C hk).comp A.quotKerEquivRange.symm.toLinearMap
  obtain ⟨L, hL⟩ := D.exists_extend
  refine ⟨L, LinearMap.ext fun z => ?_⟩
  let hz : A z ∈ range A := ⟨z, rfl⟩
  calc
    L (A z) = D ⟨A z, hz⟩ := LinearMap.congr_fun hL ⟨A z, hz⟩
    _ = (ker A).liftQ C hk (A.quotKerEquivRange.symm ⟨A z, hz⟩) := rfl
    _ = C z := by rw [A.quotKerEquivRange_symm_apply_image]; rfl

end Decoder

section Main
variable {Z X Y : Type*}
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [AddCommGroup X] [Module ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  (A : Z →ₗ[ℝ] X) (B : Z →ₗ[ℝ] Y)

/-- Expected squared error of the linear predictor `F` applied to the control. -/
noncomputable def risk (F : X →ₗ[ℝ] Y) : ℝ := hs (B - F ∘ₗ A)

/-- Response variance along directions the control cannot see. -/
noncomputable def floor : ℝ := hs (B ∘ₗ proj (ker A))

/-- Response variance along directions the control can see. -/
noncomputable def visible : ℝ := hs (B ∘ₗ (LinearMap.id - proj (ker A)))

theorem comp_proj_ker : A ∘ₗ proj (ker A) = 0 := by
  ext z
  exact mem_ker.mp (proj_mem (ker A) z)

theorem risk_eq (F : X →ₗ[ℝ] Y) :
    risk A B F = floor A B + hs ((B - F ∘ₗ A) ∘ₗ (LinearMap.id - proj (ker A))) := by
  rw [risk, hs_split (B - F ∘ₗ A) (proj (ker A)) (proj_adjoint _) (proj_idem _)]
  congr 1
  rw [sub_comp, comp_assoc, comp_proj_ker, comp_zero, sub_zero]
  rfl

/-- No linear predictor of the control beats the floor. -/
theorem floor_le (F : X →ₗ[ℝ] Y) : floor A B ≤ risk A B F := by
  rw [risk_eq A B F]
  linarith [hs_nonneg ((B - F ∘ₗ A) ∘ₗ (LinearMap.id - proj (ker A)))]

/-- Some linear predictor attains the floor. -/
theorem exists_optimal : ∃ F : X →ₗ[ℝ] Y, risk A B F = floor A B := by
  let Q := LinearMap.id - proj (ker A)
  have hk : ker A ≤ ker (B ∘ₗ Q) := by
    intro z hz
    rw [mem_ker, comp_apply]
    have : Q z = 0 := by
      show z - proj (ker A) z = 0
      rw [proj_of_mem hz, sub_self]
    rw [this, map_zero]
  obtain ⟨F, hF⟩ := exists_decoder A (B ∘ₗ Q) hk
  refine ⟨F, ?_⟩
  rw [risk_eq A B F]
  have hAQ : A ∘ₗ Q = A := by
    show A ∘ₗ (LinearMap.id - proj (ker A)) = A
    rw [comp_sub, comp_proj_ker, comp_id, sub_zero]
  have h0 : (B - F ∘ₗ A) ∘ₗ Q = 0 := by
    rw [sub_comp, comp_assoc, hAQ, hF, sub_self]
  show floor A B + hs ((B - F ∘ₗ A) ∘ₗ Q) = floor A B
  rw [h0, (hs_eq_zero_iff (0 : Z →ₗ[ℝ] Y)).mpr rfl, add_zero]

/-- The shared-effect baseline predicts `0`: it pays the floor plus the visible variance. -/
theorem baseline_eq : risk A B 0 = floor A B + visible A B := by
  rw [risk_eq A B 0, zero_comp, sub_zero]
  rfl

/-- No linear predictor improves on the baseline by more than the visible variance. -/
theorem gain_le (F : X →ₗ[ℝ] Y) : risk A B 0 - risk A B F ≤ visible A B := by
  rw [baseline_eq A B]
  linarith [floor_le A B F]

/-- The floor vanishes exactly under structural identifiability. -/
theorem floor_eq_zero_iff : floor A B = 0 ↔ ker A ≤ ker B := by
  rw [floor, hs_eq_zero_iff]
  constructor
  · intro h z hz
    have := LinearMap.congr_fun h z
    rw [comp_apply, proj_of_mem hz, zero_apply] at this
    exact mem_ker.mpr this
  · intro h
    ext z
    rw [comp_apply, zero_apply]
    exact mem_ker.mp (h (proj_mem (ker A) z))

omit [FiniteDimensional ℝ Y] in
/-- The unpredictable part has rank `dim B(ker A)`, the hidden dimension. -/
theorem floor_rank : finrank ℝ (range (B ∘ₗ proj (ker A))) = finrank ℝ ((ker A).map B) := by
  rw [range_comp, range_proj]

/-- A control that sees more, `ker A' ≤ ker A`, has a floor at most as large. -/
theorem floor_antitone {X' : Type*} [AddCommGroup X'] [Module ℝ X']
    (A' : Z →ₗ[ℝ] X') (h : ker A' ≤ ker A) :
    floor A' B ≤ floor A B := by
  obtain ⟨F, hF⟩ := exists_optimal A B
  obtain ⟨G, hG⟩ := exists_decoder A' A h
  calc floor A' B ≤ risk A' B (F ∘ₗ G) := floor_le A' B (F ∘ₗ G)
    _ = risk A B F := by rw [risk, risk, comp_assoc, hG]
    _ = floor A B := hF

end Main
end Ceiling.Linear
