import Escape
/-! Positive radius certificates.  The gain bound is on a selected frame of records. -/
namespace Noise
open LinearMap Module StateInfo StateInfo.Panel
variable {V B Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
local notation "S" => Submodule ℝ V

theorem gain (A A' : Z →ₗ[ℝ] B) {γ δ : ℝ}
    (a : ∀ c, γ * ‖c‖ ≤ ‖A c‖) (e : ∀ c, ‖A' c - A c‖ ≤ δ * ‖c‖) (c : Z) :
    (γ-δ) * ‖c‖ ≤ ‖A' c‖ := by
  have h := norm_sub_norm_le (A c) (A' c)
  rw [norm_sub_rev] at h
  linarith [a c,e c]

theorem gain_injective (A A' : Z →ₗ[ℝ] B) {γ δ : ℝ} (gap : δ < γ)
    (a : ∀ c, γ * ‖c‖ ≤ ‖A c‖) (e : ∀ c, ‖A' c - A c‖ ≤ δ * ‖c‖) :
    Function.Injective A' := by
  apply ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro c h
  have t := gain A A' a e c
  rw [mem_ker.mp h,norm_zero] at t
  apply (Submodule.mem_bot ℝ).mpr
  by_contra n
  exact (not_lt_of_ge t) (mul_pos (sub_pos.mpr gap) (norm_pos_iff.mpr n))

theorem output_error (A A' : Z →ₗ[ℝ] B) (t t' : Z →ₗ[ℝ] ℝ)
    {γ δ τ L q : ℝ} (gap : δ < γ) (lt : 0 ≤ L) (nt : 0 ≤ τ)
    (a : ∀ c, γ * ‖c‖ ≤ ‖A c‖) (e : ∀ c, ‖A' c - A c‖ ≤ δ * ‖c‖)
    (et : ∀ c, |t' c - t c| ≤ τ * ‖c‖)
    (f : B → ℝ) (lip : ∀ x y, |f x - f y| ≤ L * ‖x-y‖) (cal : ∀ c, f (A c) = t c)
    (b : B) (c : Z) (h : ‖A' c-b‖ ≤ q) (nd : 0 ≤ δ) :
    |t' c - f b| ≤ (τ + L*δ) * ((‖b‖+q)/(γ-δ)) + L*q := by
  have t₁ := norm_sub_norm_le (A' c) b
  have r : ‖c‖ ≤ (‖b‖+q)/(γ-δ) :=
    (le_div_iff₀ (sub_pos.mpr gap)).mpr (by linarith [gain A A' a e c])
  have u : ‖A c-b‖ ≤ δ*‖c‖+q := by
    have y := norm_sub_le (A c-A' c) (b-A' c)
    rw [sub_sub_sub_cancel_right,norm_sub_rev (A c) (A' c),norm_sub_rev b (A' c)] at y
    linarith [e c]
  calc
    _ ≤ |t' c - t c| + |t c - f b| := abs_sub_le _ _ _
    _ ≤ τ * ‖c‖ + L * (δ * ‖c‖ + q) := by
      apply add_le_add (et c)
      rw [← cal]
      exact (lip _ _).trans (mul_le_mul_of_nonneg_left u lt)
    _ = (τ+L*δ) * ‖c‖ + L*q := by ring
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left r
      (add_nonneg nt (mul_nonneg lt nd))) _

variable [FiniteDimensional ℝ V]
theorem rank_certificate (K W : S) (G G' : Z →ₗ[ℝ] V) {γ δ : ℝ}
    (gap : δ < γ) (a : ∀ c, γ * ‖c‖ ≤ ‖G c‖) (e : ∀ c, ‖G' c - G c‖ ≤ δ * ‖c‖)
    (fit : range G' ≤ W) :
    finrank ℝ Z ≤ controls K + load W K := by
  have f := Submodule.finrank_mono fit
  rw [finrank_range_of_inj (gain_injective _ _ gap a e)] at f
  have r := W.finrank_sup_add_finrank_inf_eq K
  have s := (W ⊔ K : S).finrank_le
  unfold controls load
  omega

theorem frame_full (K W : S) (G' : Z →ₗ[ℝ] V) (inj : Function.Injective G')
    (fit : range G' ≤ W) (budget : controls K + load W K ≤ finrank ℝ Z) :
    range G' = W := by
  apply Submodule.eq_of_le_of_finrank_le fit
  rw [finrank_range_of_inj inj]
  have r := W.finrank_sup_add_finrank_inf_eq K
  have s := (W ⊔ K : S).finrank_le
  unfold controls load at budget
  omega

theorem query_bound (K W : S) (G G' : Z →ₗ[ℝ] V) (P : V →ₗ[ℝ] B) (T : V →ₗ[ℝ] ℝ)
    (fit : range G' ≤ W) (budget : controls K + load W K ≤ finrank ℝ Z)
    {γ δ τ L q : ℝ} (gap : δ < γ) (lt : 0 ≤ L) (nt : 0 ≤ τ) (nd : 0 ≤ δ)
    (a : ∀ c, γ * ‖c‖ ≤ ‖P (G c)‖) (e : ∀ c, ‖P (G' c) - P (G c)‖ ≤ δ * ‖c‖)
    (et : ∀ c, |T (G' c) - T (G c)| ≤ τ * ‖c‖)
    (f : B → ℝ) (lip : ∀ x y, |f x - f y| ≤ L * ‖x-y‖) (cal : ∀ c, f (P (G c)) = T (G c))
    (b : B) (v : V) (hv : v ∈ W) (h : ‖P v-b‖ ≤ q) :
    |T v - f b| ≤ (τ+L*δ)*((‖b‖+q)/(γ-δ)) + L*q := by
  have inj := gain_injective (P.comp G) (P.comp G') gap a e
  have i : Function.Injective G' := fun _ _ eq => inj (congrArg P eq)
  rw [← frame_full K W G' i fit budget] at hv
  obtain ⟨c,rfl⟩ := hv
  exact output_error (P.comp G) (P.comp G') (T.comp G) (T.comp G') gap lt nt a e et f lip cal b c h nd
end Noise
