import Linear

/-!
# What extra measurements in the new context buy

Suppose the new context is measured beyond its control, for instance its responses to a few
other perturbations `C z`. The predictor then sees `A' z = (A z, C z)`, and `ker A' ≤ ker A`.
The floor of `Ceiling.Linear` drops by exactly the response variance on the directions that
were hidden from `A` but are seen by `A'`:

  `floor A B = floor A' B + hs (B ∘ P_{ker A} ∘ (1 - P_{ker A'}))`.

The drop is zero exactly when the extra measurements reveal no hidden direction that the
response depends on.
-/

namespace Ceiling.FewShot
open LinearMap Module Ceiling.Linear

variable {Z X X' Y : Type*}
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [AddCommGroup X] [Module ℝ X] [AddCommGroup X'] [Module ℝ X']
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  (A : Z →ₗ[ℝ] X) (A' : Z →ₗ[ℝ] X') (B : Z →ₗ[ℝ] Y)

/-- The drop of the floor when the new context is seen through `A'` instead of `A`. -/
noncomputable def drop : ℝ := hs ((B ∘ₗ Linear.proj (ker A)) ∘ₗ (LinearMap.id - Linear.proj (ker A')))

/-- Exact decomposition of the floor. -/
theorem floor_split (h : ker A' ≤ ker A) : floor A B = floor A' B + drop A A' B := by
  have hc : Linear.proj (ker A) ∘ₗ Linear.proj (ker A') = Linear.proj (ker A') := by
    ext z
    exact proj_of_mem (h (proj_mem (ker A') z))
  unfold floor drop
  rw [hs_split (B ∘ₗ Linear.proj (ker A)) (Linear.proj (ker A')) (proj_adjoint _) (proj_idem _), comp_assoc, hc]

theorem drop_nonneg : 0 ≤ drop A A' B := hs_nonneg _

/-- No drop exactly when every hidden direction of `A` that `A'` sees is irrelevant to `B`. -/
theorem drop_eq_zero_iff (h : ker A' ≤ ker A) :
    drop A A' B = 0 ↔ ∀ z ∈ ker A, B (z - Linear.proj (ker A') z) = 0 := by
  have hc : Linear.proj (ker A) ∘ₗ Linear.proj (ker A') = Linear.proj (ker A') := by
    ext z
    exact proj_of_mem (h (proj_mem (ker A') z))
  have hc' : Linear.proj (ker A') ∘ₗ Linear.proj (ker A) = Linear.proj (ker A') := by
    have := congrArg adjoint hc
    simp only [adjoint_comp, proj_adjoint] at this
    exact this
  unfold drop
  rw [hs_eq_zero_iff]
  constructor
  · intro h0 z hz
    have e := LinearMap.congr_fun h0 z
    simp only [comp_apply, sub_apply, id_apply, zero_apply, map_sub] at e
    rw [proj_of_mem hz, proj_of_mem (h (proj_mem (ker A') z))] at e
    rwa [map_sub]
  · intro h1
    ext z
    simp only [comp_apply, sub_apply, id_apply, zero_apply]
    set w := Linear.proj (ker A) (z - Linear.proj (ker A') z) with hwdef
    have hw : w ∈ ker A := proj_mem _ _
    have hw' : Linear.proj (ker A') w = 0 := by
      show (Linear.proj (ker A') ∘ₗ Linear.proj (ker A)) (z - Linear.proj (ker A') z) = 0
      rw [hc', map_sub]
      have hi := LinearMap.congr_fun (proj_idem (ker A')) z
      rw [comp_apply] at hi
      rw [hi, sub_self]
    have := h1 w hw
    rwa [hw', sub_zero] at this

omit [FiniteDimensional ℝ Z] in
/-- Measuring other perturbations `C` in the new context: `A' = (A, C)` sees at least as much. -/
theorem ker_prod_le {W : Type*} [AddCommGroup W] [Module ℝ W] (C : Z →ₗ[ℝ] W) :
    ker (A.prod C) ≤ ker A := by
  rw [ker_prod]
  exact inf_le_left

end Ceiling.FewShot
