import Gating

/-!
# Multiplicative responses along a fixed vector (Remark `rem:gating`, vector form)

The response is `x · e · b` in a real inner product space `Y`, with a fixed vector `b`, a
visible level `x` measurable for the readout σ-algebra `m`, and a hidden efficiency `e`
independent of `m`. For every `Y`-valued predictor `f` that is `m`-strongly measurable and
square integrable,

* `vgating_eq`: `E‖x e b - f‖² = E[x²] Var(e) ‖b‖² + E‖x E[e] b - f‖²`;
* `vgating_ge`: `E‖x e b - f‖² ≥ E[x²] Var(e) ‖b‖²`;
* `vgating_attained`: equality holds for `f = x E[e] b`.

The variance is written `∫ (e - ∫ e)²`, as in `Ceiling.Gating`. The proof splits `f` into its
component along `b` and an orthogonal remainder and applies the scalar case
`Ceiling.Gating.gating_eq` to the coefficient `⟪b, f⟫ / ‖b‖²`.
-/

namespace Ceiling.AppB.VGating
open MeasureTheory ProbabilityTheory Ceiling.Gating
open scoped RealInnerProductSpace

variable {Ω Y : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure[m0] Ω} [IsProbabilityMeasure μ]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Pythagoras along `b`: with `g = ⟪b, y⟫ / ‖b‖²`, the vector `g • b - y` is orthogonal
to `b`. -/
theorem split_along {b : Y} (hb : b ≠ 0) (a : ℝ) (y : Y) :
    ‖a • b - y‖ ^ 2 =
      (a - (‖b‖ ^ 2)⁻¹ * ⟪b, y⟫) ^ 2 * ‖b‖ ^ 2 +
        ‖((‖b‖ ^ 2)⁻¹ * ⟪b, y⟫) • b - y‖ ^ 2 := by
  set g := (‖b‖ ^ 2)⁻¹ * ⟪b, y⟫
  have hb2 : ‖b‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
  have hg : g * ‖b‖ ^ 2 = ⟪b, y⟫ := by
    simp only [g]; field_simp
  have e : a • b - y = (a - g) • b + (g • b - y) := by
    rw [sub_smul]; abel
  have o : ⟪(a - g) • b, g • b - y⟫ = 0 := by
    rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hg, sub_self, mul_zero]
  rw [e, norm_add_sq_real, o, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  ring

/-- The error of every readout-measurable square-integrable predictor splits into the
ceiling `E[x²] Var(e) ‖b‖²` and the distance to `x E[e] b`. -/
theorem vgating_eq (hm : m ≤ m0) {x e : Ω → ℝ} {f : Ω → Y} (b : Y)
    (hx : StronglyMeasurable[m] x) (he : Measurable e)
    (hind : Indep (MeasurableSpace.comap e inferInstance) m μ)
    (he2 : MemLp e 2 μ) (hxe2 : MemLp (fun ω => x ω * e ω) 2 μ)
    (hf2 : MemLp f 2 μ) (hfm : StronglyMeasurable[m] f) :
    ∫ ω, ‖(x ω * e ω) • b - f ω‖ ^ 2 ∂μ =
      (∫ ω, x ω ^ 2 ∂μ) * (∫ ω, (e ω - ∫ ω', e ω' ∂μ) ^ 2 ∂μ) * ‖b‖ ^ 2 +
        ∫ ω, ‖(x ω * ∫ ω', e ω' ∂μ) • b - f ω‖ ^ 2 ∂μ := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  set c := ∫ ω', e ω' ∂μ
  set g : Ω → ℝ := fun ω => (‖b‖ ^ 2)⁻¹ * ⟪b, f ω⟫ with hgdef
  have hg2 : MemLp g 2 μ := (hf2.const_inner b).const_mul _
  have hgm : StronglyMeasurable[m] g := (stronglyMeasurable_const.inner hfm).const_mul _
  have hxc2 : MemLp (fun ω => x ω * c) 2 μ :=
    (hxe2.condExp (m := m)).ae_eq
      (cond_mean hm hx he hind (hxe2.integrable one_le_two) (he2.integrable one_le_two))
  have key := gating_eq hm hx he hind he2 hxe2 hg2 hgm
  have i1 : Integrable (fun ω => (x ω * e ω - g ω) ^ 2) μ := (hxe2.sub hg2).integrable_sq
  have i2 : Integrable (fun ω => (x ω * c - g ω) ^ 2) μ := (hxc2.sub hg2).integrable_sq
  have hgb : MemLp (fun ω => g ω • b - f ω) 2 μ := by
    refine MemLp.sub ?_ hf2
    refine hg2.of_le_mul (c := ‖b‖) (hg2.1.smul aestronglyMeasurable_const) ?_
    exact Filter.Eventually.of_forall fun ω => by rw [norm_smul, mul_comm]
  have i3 : Integrable (fun ω => ‖g ω • b - f ω‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hgb.1).mp hgb
  have p1 : ∀ ω, ‖(x ω * e ω) • b - f ω‖ ^ 2 =
      (x ω * e ω - g ω) ^ 2 * ‖b‖ ^ 2 + ‖g ω • b - f ω‖ ^ 2 := fun ω => split_along hb _ _
  have p2 : ∀ ω, ‖(x ω * c) • b - f ω‖ ^ 2 =
      (x ω * c - g ω) ^ 2 * ‖b‖ ^ 2 + ‖g ω • b - f ω‖ ^ 2 := fun ω => split_along hb _ _
  simp_rw [p1, p2]
  rw [integral_add (i1.mul_const _) i3, integral_add (i2.mul_const _) i3,
    integral_mul_const, integral_mul_const, key]
  ring

/-- The ceiling for a multiplicative response along a fixed vector `b`. -/
theorem vgating_ge (hm : m ≤ m0) {x e : Ω → ℝ} {f : Ω → Y} (b : Y)
    (hx : StronglyMeasurable[m] x) (he : Measurable e)
    (hind : Indep (MeasurableSpace.comap e inferInstance) m μ)
    (he2 : MemLp e 2 μ) (hxe2 : MemLp (fun ω => x ω * e ω) 2 μ)
    (hf2 : MemLp f 2 μ) (hfm : StronglyMeasurable[m] f) :
    (∫ ω, x ω ^ 2 ∂μ) * (∫ ω, (e ω - ∫ ω', e ω' ∂μ) ^ 2 ∂μ) * ‖b‖ ^ 2 ≤
      ∫ ω, ‖(x ω * e ω) • b - f ω‖ ^ 2 ∂μ := by
  rw [vgating_eq hm b hx he hind he2 hxe2 hf2 hfm]
  have : 0 ≤ ∫ ω, ‖(x ω * ∫ ω', e ω' ∂μ) • b - f ω‖ ^ 2 ∂μ :=
    integral_nonneg fun ω => by positivity
  linarith

/-- The predictor `x E[e] b` attains the ceiling. -/
theorem vgating_attained (hm : m ≤ m0) {x e : Ω → ℝ} (b : Y)
    (hx : StronglyMeasurable[m] x) (he : Measurable e)
    (hind : Indep (MeasurableSpace.comap e inferInstance) m μ)
    (he2 : MemLp e 2 μ) (hxe2 : MemLp (fun ω => x ω * e ω) 2 μ) (hx2 : MemLp x 2 μ) :
    ∫ ω, ‖(x ω * e ω) • b - (x ω * ∫ ω', e ω' ∂μ) • b‖ ^ 2 ∂μ =
      (∫ ω, x ω ^ 2 ∂μ) * (∫ ω, (e ω - ∫ ω', e ω' ∂μ) ^ 2 ∂μ) * ‖b‖ ^ 2 := by
  have p : ∀ ω, ‖(x ω * e ω) • b - (x ω * ∫ ω', e ω' ∂μ) • b‖ ^ 2 =
      (x ω * e ω - x ω * ∫ ω', e ω' ∂μ) ^ 2 * ‖b‖ ^ 2 := fun ω => by
    rw [← sub_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp_rw [p]
  rw [integral_mul_const, gating_attained hm hx he hind he2 hxe2 hx2]

/-- The minimal error over all readout-measurable square-integrable `Y`-valued predictors is
`E[x²] Var(e) ‖b‖²`: it bounds every such error and `x E[e] b` is such a predictor that
attains it. -/
theorem vgating_ceiling (hm : m ≤ m0) {x e : Ω → ℝ} (b : Y)
    (hx : StronglyMeasurable[m] x) (he : Measurable e)
    (hind : Indep (MeasurableSpace.comap e inferInstance) m μ)
    (he2 : MemLp e 2 μ) (hxe2 : MemLp (fun ω => x ω * e ω) 2 μ) (hx2 : MemLp x 2 μ) :
    IsLeast {r : ℝ | ∃ f : Ω → Y, MemLp f 2 μ ∧ StronglyMeasurable[m] f ∧
        r = ∫ ω, ‖(x ω * e ω) • b - f ω‖ ^ 2 ∂μ}
      ((∫ ω, x ω ^ 2 ∂μ) * (∫ ω, (e ω - ∫ ω', e ω' ∂μ) ^ 2 ∂μ) * ‖b‖ ^ 2) := by
  refine ⟨⟨fun ω => (x ω * ∫ ω', e ω' ∂μ) • b, ?_, ?_,
    (vgating_attained hm b hx he hind he2 hxe2 hx2).symm⟩, ?_⟩
  · have hxc : MemLp (fun ω => x ω * ∫ ω', e ω' ∂μ) 2 μ := by
      simpa only [mul_comm] using hx2.const_mul (∫ ω', e ω' ∂μ)
    exact hxc.of_le_mul (c := ‖b‖) (hxc.1.smul aestronglyMeasurable_const)
      (Filter.Eventually.of_forall fun ω => by rw [norm_smul, mul_comm])
  · exact (hx.mul_const _).smul_const b
  · rintro r ⟨f, hf2, hfm, rfl⟩
    exact vgating_ge hm b hx he hind he2 hxe2 hf2 hfm

end Ceiling.AppB.VGating
