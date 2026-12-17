import AnyPredictor
import Mathlib.Probability.Integration

/-!
# Multiplicative responses

A knockdown may act with a strength `x · e` that multiplies a visible level `x`, a function of
the readout, by a hidden efficiency `e` independent of the readout. Then

* `cond_mean`: the conditional mean given the readout is `x · E[e]`;
* `gating_eq`: every square-integrable predictor `f` measurable for the readout has error
  `E[x²] Var(e) + E (x E[e] - f)²`;
* `gating_ge`: hence every such predictor has error at least `E[x²] Var(e)`, with equality for
  `f = x E[e]`.

For a response `x e b` along a fixed direction `b`, every error is multiplied by `‖b‖²`.
-/

namespace Ceiling.Gating
open MeasureTheory ProbabilityTheory Ceiling.Cond

variable {Ω : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure[m0] Ω} [IsProbabilityMeasure μ]

theorem cond_mean (hm : m ≤ m0) {x e : Ω → ℝ} (hx : StronglyMeasurable[m] x)
    (he : Measurable e) (hind : Indep (MeasurableSpace.comap e inferInstance) m μ)
    (hxe : Integrable (fun ω => x ω * e ω) μ) (he1 : Integrable e μ) :
    μ[fun ω => x ω * e ω | m] =ᵐ[μ] fun ω => x ω * ∫ ω', e ω' ∂μ := by
  have h1 : μ[x * e | m] =ᵐ[μ] x * μ[e | m] :=
    condExp_mul_of_stronglyMeasurable_left hx hxe he1
  have h2 : μ[e | m] =ᵐ[μ] fun _ => ∫ ω', e ω' ∂μ :=
    condExp_indep_eq he.comap_le hm (comap_measurable e).stronglyMeasurable hind
  filter_upwards [h1, h2] with ω h1 h2
  change (μ[x * e | m]) ω = _
  rw [h1, Pi.mul_apply, h2]

theorem gating_eq (hm : m ≤ m0) {x e f : Ω → ℝ} (hx : StronglyMeasurable[m] x)
    (he : Measurable e) (hind : Indep (MeasurableSpace.comap e inferInstance) m μ)
    (he2 : MemLp e 2 μ) (hxe2 : MemLp (fun ω => x ω * e ω) 2 μ)
    (hf2 : MemLp f 2 μ) (hfm : StronglyMeasurable[m] f) :
    ∫ ω, (x ω * e ω - f ω) ^ 2 ∂μ =
      (∫ ω, x ω ^ 2 ∂μ) * ∫ ω, (e ω - ∫ ω', e ω' ∂μ) ^ 2 ∂μ +
        ∫ ω, (x ω * ∫ ω', e ω' ∂μ - f ω) ^ 2 ∂μ := by
  set c := ∫ ω', e ω' ∂μ
  have hcm := cond_mean hm hx he hind (hxe2.integrable one_le_two) (he2.integrable one_le_two)
  rw [split hm hxe2 hf2 hfm]
  congr 1
  · -- the residual of the conditional mean
    have hr : ∫ ω, (x ω * e ω - (μ[fun ω => x ω * e ω | m]) ω) ^ 2 ∂μ =
        ∫ ω, x ω ^ 2 * (e ω - c) ^ 2 ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hcm] with ω hω
      rw [hω]; ring
    rw [hr]
    have hx2 : Measurable[m] fun ω => x ω ^ 2 := hx.measurable.pow_const 2
    have he' : Measurable[MeasurableSpace.comap e inferInstance] fun ω => (e ω - c) ^ 2 :=
      ((comap_measurable e).sub_const c).pow_const 2
    have hI : IndepFun (fun ω => x ω ^ 2) (fun ω => (e ω - c) ^ 2) μ := by
      rw [IndepFun_iff_Indep]
      exact (indep_of_indep_of_le_right (indep_of_indep_of_le_left hind he'.comap_le)
        hx2.comap_le).symm
    exact hI.integral_mul ((hx2.mono hm le_rfl).aestronglyMeasurable)
      ((he.sub_const c).pow_const 2).aestronglyMeasurable
  · refine integral_congr_ae ?_
    filter_upwards [hcm] with ω hω
    rw [hω]

/-- The ceiling for a multiplicative response. -/
theorem gating_ge (hm : m ≤ m0) {x e f : Ω → ℝ} (hx : StronglyMeasurable[m] x)
    (he : Measurable e) (hind : Indep (MeasurableSpace.comap e inferInstance) m μ)
    (he2 : MemLp e 2 μ) (hxe2 : MemLp (fun ω => x ω * e ω) 2 μ)
    (hf2 : MemLp f 2 μ) (hfm : StronglyMeasurable[m] f) :
    (∫ ω, x ω ^ 2 ∂μ) * ∫ ω, (e ω - ∫ ω', e ω' ∂μ) ^ 2 ∂μ ≤
      ∫ ω, (x ω * e ω - f ω) ^ 2 ∂μ := by
  rw [gating_eq hm hx he hind he2 hxe2 hf2 hfm]
  have : 0 ≤ ∫ ω, (x ω * ∫ ω', e ω' ∂μ - f ω) ^ 2 ∂μ :=
    integral_nonneg fun ω => by positivity
  linarith

/-- The predictor `x E[e]` attains it. -/
theorem gating_attained (hm : m ≤ m0) {x e : Ω → ℝ} (hx : StronglyMeasurable[m] x)
    (he : Measurable e) (hind : Indep (MeasurableSpace.comap e inferInstance) m μ)
    (he2 : MemLp e 2 μ) (hxe2 : MemLp (fun ω => x ω * e ω) 2 μ) (hx2 : MemLp x 2 μ) :
    ∫ ω, (x ω * e ω - x ω * ∫ ω', e ω' ∂μ) ^ 2 ∂μ =
      (∫ ω, x ω ^ 2 ∂μ) * ∫ ω, (e ω - ∫ ω', e ω' ∂μ) ^ 2 ∂μ := by
  have hf2 : MemLp (fun ω => x ω * ∫ ω', e ω' ∂μ) 2 μ := by
    convert hx2.const_smul (∫ ω', e ω' ∂μ) using 1
    funext ω; simp [mul_comm]
  rw [gating_eq hm hx he hind he2 hxe2 hf2 (hx.mul_const _)]
  simp

end Ceiling.Gating
