import FiniteNoise
/-! Match the noise model to measurements of control and raw perturbed levels. -/
namespace Noise
open Module LinearMap StateInfo
variable {V X Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- For shared baseline subtraction, the two data errors can reinforce each other. -/
theorem common_error (P P₀ X X₀ : V →ₗ[ℝ] Y) {α β : ℝ}
    (ep : ∀ c, ‖P c - P₀ c‖ ≤ β * ‖c‖)
    (ex : ∀ c, ‖X c - X₀ c‖ ≤ α * ‖c‖) (c : V) :
    ‖(P-X) c - (P₀-X₀) c‖ ≤ (β+α) * ‖c‖ := by
  rw [sub_apply,sub_apply,sub_sub_sub_comm,add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (ep c) (ex c))

theorem margin (A A₀ : V →ₗ[ℝ] X) (B B₀ : V →ₗ[ℝ] Y) {α β L : ℝ}
    (l : 0 ≤ L) (ea : ∀ c, ‖A c - A₀ c‖ ≤ α * ‖c‖)
    (eb : ∀ c, ‖B c - B₀ c‖ ≤ β * ‖c‖)
    (c : V) (test : L * ‖A₀ c‖ + (β + L * α) * ‖c‖ < ‖B₀ c‖) :
    L * ‖A c‖ < ‖B c‖ := by
  have u := norm_sub_norm_le (A c) (A₀ c)
  have v := norm_sub_norm_le (B₀ c) (B c)
  rw [norm_sub_rev] at v
  have r := mul_le_mul_of_nonneg_left (u.trans (ea c)) l
  linarith [eb c]

/-- Even with auxiliary measurements one needs enough coordinates on the contrast space. -/
theorem stable_channels {D : Type*} [AddCommGroup D] [Module ℝ D]
    (A A₀ : V →ₗ[ℝ] X) (B B₀ : V →ₗ[ℝ] Y) {α β L : ℝ}
    (l : 0 ≤ L) (ea : ∀ c, ‖A c - A₀ c‖ ≤ α * ‖c‖)
    (eb : ∀ c, ‖B c - B₀ c‖ ≤ β * ‖c‖)
    (H : Submodule ℝ V)
    (test : ∀ c ∈ H, c ≠ 0 → L * ‖A₀ c‖ + (β + L * α) * ‖c‖ < ‖B₀ c‖)
    (C : V →ₗ[ℝ] D) (stable : ∀ c, C c = 0 → ‖B c‖ ≤ L * ‖A c‖) :
    finrank ℝ (H.map C) = finrank ℝ H := by
  rw [← range_domRestrict]
  apply finrank_range_of_inj
  apply ker_eq_bot.mp
  apply eq_bot_iff.mpr
  intro u h
  apply (Submodule.mem_bot ℝ).mpr
  apply Subtype.ext
  by_contra n
  exact (not_lt_of_ge (stable u (mem_ker.mp h)))
    (margin A A₀ B B₀ l ea eb u (test _ u.property n))

/-- A trusted cap on the true control rank changes a statement about slope into
a certificate of nonzero hidden dimension. -/
theorem structural [FiniteDimensional ℝ V] (A : V →ₗ[ℝ] X) (B : V →ₗ[ℝ] Y)
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (S : Z →ₗ[ℝ] V)
    (M : Z →ₗ[ℝ] X × Y) {γ δ : ℝ} {r : ℕ} (cap : finrank ℝ (range A) ≤ r)
    (gap : δ < γ) (g : ∀ c, γ * ‖c‖ ≤ ‖M c‖)
    (err : ∀ c, ‖(A.prod B) (S c) - M c‖ ≤ δ * ‖c‖) :
    finrank ℝ Z ≤ r + finrank ℝ (invisible A B) := by
  have i := gain_injective M ((A.prod B).comp S) gap g err
  have a := Submodule.finrank_mono (range_comp_le_range S (A.prod B))
  rw [finrank_range_of_inj i] at a
  have b := rank_identity A B
  omega

/-- A nonzero control can encode any response in a single dimension, however small. -/
theorem tiny_control (δ : ℝ) (d : 0 < δ) :
    ∃ f : ℝ → ℝ, (∀ x, f (δ*x) = x) ∧
    ∀ L : ℝ, (∀ x y, |f x - f y| ≤ L*|x-y|) → 1 ≤ L*δ := by
  let f := fun t : ℝ => t/δ
  have e (x : ℝ) : f (δ*x) = x := mul_div_cancel_left₀ _ d.ne'
  refine ⟨f,e,fun L h => ?_⟩
  have b := h (δ*1) (δ*0)
  rwa [e,e,sub_zero,abs_one,mul_one,mul_zero,sub_zero,abs_of_pos d] at b

theorem sharp_bound {γ δ τ L q : ℝ} (d : δ < γ) (b : ℝ) :
    (L*γ+τ)*((b+q)/(γ-δ)) - L*b =
    (τ+L*δ)*((b+q)/(γ-δ)) + L*q := by
  have e := div_mul_cancel₀ (b+q) (sub_ne_zero.mpr d.ne')
  linarith only [congrArg (fun x : ℝ => L*x) e]

end Noise
