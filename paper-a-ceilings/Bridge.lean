import Information
import Panels
import Dual

/-!
# Two bridges for Section 8

* `hidden_eq`: for the model `W = im(A, B)` of complete records, the hidden dimension
  `h(W) = dim (W ∩ ({0} × Y))` equals `dim B(ker A)`, the hidden rank of Section 3;
* `hidden_eq_zero_iff`: it vanishes exactly when the response is determined by the readout;
* `model_dim`: modulo a kernel `Kᵢ ≤ 𝒦`, a model `W ⊇ U` with hidden dimension at most `k`
  has dimension at most `d + k - dim (U ∩ Kᵢ)`, where `d = dim V - dim 𝒦`;
* `excluded`: with the dual certificate of `Dual`, no model with hidden dimension at most `k`
  contains `U` and fits the perturbed historical columns, so the proposal is excluded.
-/

namespace Ceiling.Bridge
open Module LinearMap StateInfo

section Hidden
variable {𝕜 V X Y : Type*} [Field 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [AddCommGroup X] [Module 𝕜 X]
  [AddCommGroup Y] [Module 𝕜 Y]

/-- The hidden records of `im(A, B)` are the images of `B(ker A)` under `y ↦ (0, y)`. -/
theorem range_inf_inr (A : V →ₗ[𝕜] X) (B : V →ₗ[𝕜] Y) :
    range (A.prod B) ⊓ range (LinearMap.inr 𝕜 X Y) =
      (invisible A B).map (LinearMap.inr 𝕜 X Y) := by
  ext ⟨x, y⟩
  simp only [Submodule.mem_inf, mem_range, prod_apply, Pi.prod, inr_apply,
    Prod.mk.injEq, invisible, Submodule.mem_map, mem_ker]
  constructor
  · rintro ⟨⟨v, hv1, hv2⟩, ⟨w, hw1, hw2⟩⟩
    exact ⟨y, ⟨v, by rw [hv1, ← hw1], hv2⟩, hw1, rfl⟩
  · rintro ⟨y', ⟨v, hv, rfl⟩, h1, h2⟩
    exact ⟨⟨v, by rw [hv, h1], h2⟩, ⟨B v, h1, h2⟩⟩

/-- `h(im(A, B)) = dim B(ker A)`. -/
theorem hidden_eq (A : V →ₗ[𝕜] X) (B : V →ₗ[𝕜] Y) :
    Panel.load (range (A.prod B)) (range (LinearMap.inr 𝕜 X Y)) =
      finrank 𝕜 (invisible A B) := by
  unfold Panel.load
  rw [range_inf_inr]
  exact (Submodule.equivMapOfInjective _ (LinearMap.inr_injective) _).finrank_eq.symm

/-- The hidden dimension of `im(A, B)` vanishes exactly when the readout determines the
response. -/
theorem hidden_eq_zero_iff [FiniteDimensional 𝕜 V] (A : V →ₗ[𝕜] X) (B : V →ₗ[𝕜] Y) :
    Panel.load (range (A.prod B)) (range (LinearMap.inr 𝕜 X Y)) = 0 ↔
      VCC.Identifiable A B := by
  rw [hidden_eq, ← zero_iff]
  haveI : FiniteDimensional 𝕜 (ker A) := inferInstance
  haveI : FiniteDimensional 𝕜 (invisible A B) := by
    unfold invisible; infer_instance
  exact Submodule.finrank_eq_zero

end Hidden

section Exclusion
open Matrix
variable {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {n : Type*} [Fintype n]

omit [Fintype n] in
/-- Modulo `Kᵢ`, a model `W ⊇ U` has dimension at most `d + h(W) - dim (U ∩ Kᵢ)`. -/
theorem model_dim (K Ki U W : Submodule ℝ V) (φ : V →ₗ[ℝ] (n → ℝ)) (hφ : ker φ = Ki)
    (hUW : U ≤ W) :
    finrank ℝ (W.map φ) + finrank ℝ (U ⊓ Ki : Submodule ℝ V) ≤
      (finrank ℝ V - finrank ℝ K) + finrank ℝ (W ⊓ K : Submodule ℝ V) := by
  have h1 := rank_on W φ
  rw [hφ] at h1
  have h2 := Submodule.finrank_mono (inf_le_inf_right Ki hUW)
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq W K
  have h4 := Submodule.finrank_le (W ⊔ K)
  have h5 := Submodule.finrank_le K
  omega

variable {a c : Type*} [Fintype a] [Fintype c] [DecidableEq c]

/-- The dual certificate excludes the proposal: no model containing `U` with hidden dimension
at most `k` fits the historical columns after entrywise moves of at most `ε`. -/
theorem excluded (K Ki U : Submodule ℝ V) (φ : V →ₗ[ℝ] (n → ℝ)) (hφ : ker φ = Ki)
    {Λ : Matrix c n ℝ} {M : Matrix n c ℝ} {AU : Matrix n a ℝ} {κ ε : ℝ} {k : ℕ}
    (hΛM : Λ * M = 1) (hΛA : Λ * AU = 0) (hκ : Dual.CubeBound Λ κ) (hε : 0 ≤ ε)
    (hsmall : ε * κ < 1) (hA : ∀ y, AU *ᵥ y = 0 → y = 0)
    (hAU : ∀ j, AUᵀ j ∈ U.map φ)
    (hcount : Fintype.card a + Fintype.card c + finrank ℝ (U ⊓ Ki : Submodule ℝ V) =
      (finrank ℝ V - finrank ℝ K) + k + 1) :
    ¬ ∃ (W : Submodule ℝ V) (D : Matrix n c ℝ), U ≤ W ∧
      finrank ℝ (W ⊓ K : Submodule ℝ V) ≤ k ∧ (∀ r j, |D r j| ≤ ε) ∧
      ∀ j, (M + D)ᵀ j ∈ W.map φ := by
  rintro ⟨W, D, hUW, hk, hD, hWM⟩
  have hge := Dual.finrank_ge hΛM hΛA hD hκ hε hsmall hA (W.map φ)
    (fun j => Submodule.map_mono hUW (hAU j)) hWM
  have hle := model_dim K Ki U W φ hφ hUW
  omega

end Exclusion
end Ceiling.Bridge
