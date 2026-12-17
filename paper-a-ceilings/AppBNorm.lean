import Dual

/-!
# The norm `‖Λ‖_{∞→1}` through sign vectors (Appendix B, last sentence)

For `Λ : Matrix c n ℝ`, `‖Λ‖_{∞→1}` is the supremum of `∑ k, |(Λ v) k|` over the cube
`v ∈ [-1, 1]ⁿ`.

* `cubeValues Λ`: the set of these values, and `infOne Λ` its supremum;
* `signs c`: the sign vectors `{±1}^c`, and `signMax Λ = max_{σ ∈ {±1}^c} ∑ r, |(Λᵀ σ) r|`;
* `isGreatest_cubeValues`: the supremum is attained and equals `signMax Λ`;
* `infOne_eq_signMax`: `‖Λ‖_{∞→1} = max_σ ‖Λᵀ σ‖₁`;
* `infOne_le_sum_abs`: `‖Λ‖_{∞→1}` is at most the sum of the absolute entries of `Λ`;
* `cubeBound_iff_signMax`, `cubeBound_iff_infOne`: `Ceiling.Dual.CubeBound Λ κ` holds exactly
  when `max_σ ‖Λᵀ σ‖₁ ≤ κ`, that is, when `‖Λ‖_{∞→1} ≤ κ`;
* `cubeBound_infOne`: `‖Λ‖_{∞→1}` itself is an admissible `κ` in `Ceiling.Dual`.
-/

namespace Ceiling.AppB.Norm
open Matrix Finset Ceiling.Dual

variable {n c : Type*} [Fintype n] [Fintype c] [DecidableEq c]

/-- The values `‖Λ v‖₁` for `v` in the cube `[-1, 1]ⁿ`. -/
def cubeValues (Λ : Matrix c n ℝ) : Set ℝ :=
  {x | ∃ v : n → ℝ, (∀ r, |v r| ≤ 1) ∧ ∑ k, |(Λ *ᵥ v) k| = x}

/-- `‖Λ‖_{∞→1} = sup {‖Λ v‖₁ : v ∈ [-1, 1]ⁿ}`. -/
noncomputable def infOne (Λ : Matrix c n ℝ) : ℝ := sSup (cubeValues Λ)

/-- The sign vectors `{±1}^c`. -/
noncomputable def signs (c : Type*) [Fintype c] [DecidableEq c] : Finset (c → ℝ) :=
  Fintype.piFinset fun _ => ({1, -1} : Finset ℝ)

theorem mem_signs {σ : c → ℝ} : σ ∈ signs c ↔ ∀ k, σ k = 1 ∨ σ k = -1 := by
  simp [signs, Fintype.mem_piFinset]

theorem one_mem_signs : (1 : c → ℝ) ∈ signs c := mem_signs.mpr fun _ => Or.inl rfl

/-- `max_{σ ∈ {±1}^c} ‖Λᵀ σ‖₁`. -/
noncomputable def signMax (Λ : Matrix c n ℝ) : ℝ :=
  (signs c).sup' ⟨1, one_mem_signs⟩ fun σ => ∑ r, |(Λᵀ *ᵥ σ) r|

/-- A sign of a real number, `1` at zero. -/
noncomputable def sgn (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

theorem sgn_mul (x : ℝ) : sgn x * x = |x| := by
  unfold sgn
  split
  · next h => rw [one_mul, abs_of_nonneg h]
  · next h => rw [neg_one_mul, abs_of_neg (not_le.mp h)]

theorem sgn_cases (x : ℝ) : sgn x = 1 ∨ sgn x = -1 := by
  unfold sgn; split <;> simp

theorem abs_sgn_le (x : ℝ) : |sgn x| ≤ 1 := by
  rcases sgn_cases x with h | h <;> simp [h]

theorem abs_le_one_of_sign {s : ℝ} (h : s = 1 ∨ s = -1) : |s| ≤ 1 := by
  rcases h with h | h <;> simp [h]

omit [Fintype c] [DecidableEq c] in
/-- `∑ r, w r * v r ≤ ∑ r, |w r|` on the cube. -/
theorem dot_le_sum_abs (w v : n → ℝ) (hv : ∀ r, |v r| ≤ 1) :
    ∑ r, w r * v r ≤ ∑ r, |w r| := by
  refine sum_le_sum fun r _ => ?_
  calc w r * v r ≤ |w r * v r| := le_abs_self _
    _ = |w r| * |v r| := abs_mul _ _
    _ ≤ |w r| := mul_le_of_le_one_right (abs_nonneg _) (hv r)

omit [DecidableEq c] in
/-- The duality step: `σ ⬝ (Λ v) = (Λᵀ σ) ⬝ v`. -/
theorem dot_transpose (Λ : Matrix c n ℝ) (σ : c → ℝ) (v : n → ℝ) :
    ∑ k, σ k * (Λ *ᵥ v) k = ∑ r, (Λᵀ *ᵥ σ) r * v r := by
  have h := dotProduct_mulVec σ Λ v
  rw [← mulVec_transpose] at h
  exact h

/-- Every value on the cube is at most `max_σ ‖Λᵀ σ‖₁`. -/
theorem cube_le_signMax (Λ : Matrix c n ℝ) (v : n → ℝ) (hv : ∀ r, |v r| ≤ 1) :
    ∑ k, |(Λ *ᵥ v) k| ≤ signMax Λ := by
  let σ : c → ℝ := fun k => sgn ((Λ *ᵥ v) k)
  have hσ : σ ∈ signs c := mem_signs.mpr fun k => sgn_cases _
  calc ∑ k, |(Λ *ᵥ v) k| = ∑ k, σ k * (Λ *ᵥ v) k :=
        sum_congr rfl fun k _ => (sgn_mul _).symm
    _ = ∑ r, (Λᵀ *ᵥ σ) r * v r := dot_transpose Λ σ v
    _ ≤ ∑ r, |(Λᵀ *ᵥ σ) r| := dot_le_sum_abs _ v hv
    _ ≤ signMax Λ := le_sup' (fun σ => ∑ r, |(Λᵀ *ᵥ σ) r|) hσ

/-- The supremum over the cube is attained and equals `max_σ ‖Λᵀ σ‖₁`. -/
theorem isGreatest_cubeValues (Λ : Matrix c n ℝ) : IsGreatest (cubeValues Λ) (signMax Λ) := by
  obtain ⟨σ, hσ, hmax⟩ := exists_mem_eq_sup' (⟨1, one_mem_signs⟩ : (signs c).Nonempty)
    (fun σ => ∑ r, |(Λᵀ *ᵥ σ) r|)
  have hσ' := mem_signs.mp hσ
  let v : n → ℝ := fun r => sgn ((Λᵀ *ᵥ σ) r)
  have hv : ∀ r, |v r| ≤ 1 := fun r => abs_sgn_le _
  have ge : signMax Λ ≤ ∑ k, |(Λ *ᵥ v) k| := by
    calc signMax Λ = ∑ r, |(Λᵀ *ᵥ σ) r| := hmax
      _ = ∑ r, (Λᵀ *ᵥ σ) r * v r := sum_congr rfl fun r _ => by rw [mul_comm]; exact (sgn_mul _).symm
      _ = ∑ k, σ k * (Λ *ᵥ v) k := (dot_transpose Λ σ v).symm
      _ ≤ ∑ k, |(Λ *ᵥ v) k| := by
        rw [← sum_congr rfl fun k _ => (one_mul |(Λ *ᵥ v) k|)]
        refine sum_le_sum fun k _ => ?_
        calc σ k * (Λ *ᵥ v) k ≤ |σ k * (Λ *ᵥ v) k| := le_abs_self _
          _ = |σ k| * |(Λ *ᵥ v) k| := abs_mul _ _
          _ ≤ 1 * |(Λ *ᵥ v) k| :=
            mul_le_mul_of_nonneg_right (abs_le_one_of_sign (hσ' k)) (abs_nonneg _)
  refine ⟨⟨v, hv, le_antisymm (cube_le_signMax Λ v hv) ge⟩, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  exact cube_le_signMax Λ w hw

/-- `‖Λ‖_{∞→1} = max_{σ ∈ {±1}^c} ‖Λᵀ σ‖₁`. -/
theorem infOne_eq_signMax (Λ : Matrix c n ℝ) : infOne Λ = signMax Λ :=
  (isGreatest_cubeValues Λ).csSup_eq

/-- `CubeBound Λ κ` (the hypothesis of `Ceiling.Dual.dual_certificate`) holds exactly when
`max_σ ‖Λᵀ σ‖₁ ≤ κ`. -/
theorem cubeBound_iff_signMax (Λ : Matrix c n ℝ) (κ : ℝ) :
    CubeBound Λ κ ↔ signMax Λ ≤ κ := by
  constructor
  · intro h
    obtain ⟨v, hv, e⟩ := (isGreatest_cubeValues Λ).1
    rw [← e]
    exact h v hv
  · intro h v hv
    exact (cube_le_signMax Λ v hv).trans h

/-- `CubeBound Λ κ` holds exactly when `‖Λ‖_{∞→1} ≤ κ`. -/
theorem cubeBound_iff_infOne (Λ : Matrix c n ℝ) (κ : ℝ) :
    CubeBound Λ κ ↔ infOne Λ ≤ κ := by
  rw [infOne_eq_signMax, cubeBound_iff_signMax]

/-- `‖Λ‖_{∞→1}` itself is an admissible constant in the dual certificate. -/
theorem cubeBound_infOne (Λ : Matrix c n ℝ) : CubeBound Λ (infOne Λ) :=
  (cubeBound_iff_infOne Λ _).mpr le_rfl

/-- The sum of the absolute entries of `Λ` bounds `‖Λ‖_{∞→1} = max_σ ‖Λᵀ σ‖₁`. -/
theorem infOne_le_sum_abs (Λ : Matrix c n ℝ) : infOne Λ ≤ ∑ k, ∑ r, |Λ k r| :=
  (cubeBound_iff_infOne Λ _).mp (sum_abs_bound Λ)

theorem signMax_le_sum_abs (Λ : Matrix c n ℝ) : signMax Λ ≤ ∑ k, ∑ r, |Λ k r| :=
  (cubeBound_iff_signMax Λ _).mp (sum_abs_bound Λ)

/-- The dual certificate of Section 8 with the constant `‖Λ‖_{∞→1}`, written through sign
vectors: if `ε · max_σ ‖Λᵀ σ‖₁ < 1`, perturbed columns stay independent modulo `A`. -/
theorem dual_certificate_signs {a : Type*} [Fintype a]
    {Λ : Matrix c n ℝ} {M D : Matrix n c ℝ} {A : Matrix n a ℝ} {ε : ℝ}
    (hΛM : Λ * M = 1) (hΛA : Λ * A = 0) (hD : ∀ r j, |D r j| ≤ ε) (hε : 0 ≤ ε)
    (hsmall : ε * signMax Λ < 1)
    {x : c → ℝ} {y : a → ℝ} (hdep : (M + D) *ᵥ x + A *ᵥ y = 0) : x = 0 :=
  dual_certificate hΛM hΛA hD ((cubeBound_iff_signMax Λ _).mpr le_rfl) hε hsmall hdep

end Ceiling.AppB.Norm
