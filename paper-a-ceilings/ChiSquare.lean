import Gauss
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Radial integrals and inverse chi-square moments

* `lintegral_fun_norm`, `integrable_fun_norm_iff`: polar coordinates for an additive Haar measure,
  for nonnegative functions and for integrability;
* `integral_fun_norm_eq_div`, `integrable_fun_norm_iff_radial`: radial functions of a standard
  Gaussian vector reduce to one-dimensional integrals;
* `integral_norm_rpow`, `integrable_norm_rpow_iff`: `E ‖g‖^s = 2^(s/2) Γ((k+s)/2) / Γ(k/2)`,
  finite exactly when `s > -k`;
* `integral_norm_sq`: `E ‖g‖² = k`;
* `inverse_chiSquare`, `not_integrable_inv_norm_sq`: `E [1/‖g‖²] = 1/(k-2)` for `k ≥ 3`, and
  `1/‖g‖²` is not integrable for `k ∈ {1, 2}`;
* `map_orthogonalProjection`, `inverse_chiSquare_proj`, `inverse_chiSquare_symm_idem`: the same
  for `‖Q g‖` with `Q` an orthogonal projection of rank `r`;
* `map_inner_of_norm_one`, `integral_inner_sq`: identity covariance.
-/

namespace Ceiling.Gauss
open MeasureTheory Set Metric Module Filter
open scoped ENNReal InnerProductSpace

section Radial
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ E] [Nontrivial E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- Polar coordinates for nonnegative radial functions. -/
theorem lintegral_fun_norm (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ x, f ‖x‖ ∂μ = finrank ℝ E * μ (ball 0 1) *
      ∫⁻ y in Ioi (0 : ℝ), ENNReal.ofReal (y ^ (finrank ℝ E - 1)) * f y := by
  calc ∫⁻ x, f ‖x‖ ∂μ = ∫⁻ x : ({(0 : E)}ᶜ : Set E), f ‖x.1‖ ∂(μ.comap (↑)) := by
        rw [lintegral_subtype_comap (measurableSet_singleton _).compl (fun x : E => f ‖x‖),
          restrict_compl_singleton]
    _ = ∫⁻ x : sphere (0 : E) 1 × Ioi (0 : ℝ), f x.2
          ∂(μ.toSphere.prod (Measure.volumeIoiPow (finrank ℝ E - 1))) :=
        μ.measurePreserving_homeomorphUnitSphereProd.lintegral_comp_emb
          (Homeomorph.measurableEmbedding _) (fun x => f x.2)
    _ = μ.toSphere univ * ∫⁻ r : Ioi (0 : ℝ), f r ∂(Measure.volumeIoiPow (finrank ℝ E - 1)) := by
        have := lintegral_prod_mul (μ := μ.toSphere) (ν := Measure.volumeIoiPow (finrank ℝ E - 1))
          (f := fun _ => (1 : ℝ≥0∞)) (g := fun r : Ioi (0 : ℝ) => f r) aemeasurable_const
          (hf.comp measurable_subtype_coe).aemeasurable
        simpa using this
    _ = _ := by
        rw [Measure.toSphere_apply_univ, Measure.volumeIoiPow,
          lintegral_withDensity_eq_lintegral_mul _
            ((measurable_subtype_coe.pow_const _).ennreal_ofReal)
            (show Measurable fun r : Ioi (0 : ℝ) => f r from hf.comp measurable_subtype_coe),
          ← lintegral_subtype_comap measurableSet_Ioi
            (fun y : ℝ => ENNReal.ofReal (y ^ (finrank ℝ E - 1)) * f y)]
        rfl

/-- Integrability of radial functions in polar coordinates. -/
theorem integrable_fun_norm_iff {f : ℝ → ℝ} (hf : Measurable f) :
    Integrable (fun x => f ‖x‖) μ ↔
      IntegrableOn (fun y => y ^ (finrank ℝ E - 1) * f y) (Ioi 0) := by
  have hC0 : (finrank ℝ E : ℝ≥0∞) * μ (ball 0 1) ≠ 0 :=
    mul_ne_zero (by simp [finrank_pos.ne']) (measure_ball_pos μ 0 one_pos).ne'
  have hCt : (finrank ℝ E : ℝ≥0∞) * μ (ball 0 1) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) measure_ball_lt_top.ne
  have hl : ∫⁻ x, ‖f ‖x‖‖ₑ ∂μ = finrank ℝ E * μ (ball 0 1) *
      ∫⁻ y in Ioi (0 : ℝ), ‖y ^ (finrank ℝ E - 1) * f y‖ₑ := by
    rw [lintegral_fun_norm μ (fun y => ‖f y‖ₑ) hf.enorm]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioi (Eventually.of_forall fun y hy => ?_)
    rw [enorm_mul, Real.enorm_eq_ofReal (pow_nonneg (le_of_lt hy) _)]
  constructor
  · intro h
    refine ⟨((measurable_id.pow_const _).mul hf).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have h2 := h.2
    rw [hasFiniteIntegral_iff_enorm, hl] at h2
    exact ENNReal.lt_top_of_mul_ne_top_right h2.ne hC0
  · intro h
    refine ⟨(hf.comp measurable_norm).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm, hl]
    exact ENNReal.mul_lt_top hCt.lt_top (hasFiniteIntegral_iff_enorm.1 h.2)

end Radial

section GaussRadial
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The radial integral `∫₀^∞ y^(k-1) exp (-y²/2) f y dy`. -/
noncomputable def radial (k : ℕ) (f : ℝ → ℝ) : ℝ :=
  ∫ y in Ioi (0 : ℝ), y ^ (k - 1) * (Real.exp (-(y ^ 2 / 2)) * f y)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem density_smul_eq (f : ℝ → ℝ) : (fun x : E => density x • f ‖x‖) =
    fun x => (fun y => (2 * Real.pi) ^ (-(finrank ℝ E : ℝ) / 2) *
      (Real.exp (-(y ^ 2 / 2)) * f y)) ‖x‖ := by
  funext x
  simp only [density, smul_eq_mul]
  ring

variable [Nontrivial E]

/-- Integrability of a radial function under the standard Gaussian. -/
theorem integrable_fun_norm_iff_radial {f : ℝ → ℝ} (hf : Measurable f) :
    Integrable (fun x => f ‖x‖) (stdGaussian E) ↔
      IntegrableOn (fun y => y ^ (finrank ℝ E - 1) * (Real.exp (-(y ^ 2 / 2)) * f y)) (Ioi 0) := by
  have hc : (2 * Real.pi) ^ (-(finrank ℝ E : ℝ) / 2) ≠ 0 := by positivity
  rw [integrable_stdGaussian_iff, density_smul_eq,
    integrable_fun_norm_iff (volume : Measure E) (f := fun y => (2 * Real.pi) ^
      (-(finrank ℝ E : ℝ) / 2) * (Real.exp (-(y ^ 2 / 2)) * f y)) (by fun_prop)]
  have h2 : (fun y : ℝ => y ^ (finrank ℝ E - 1) * ((2 * Real.pi) ^ (-(finrank ℝ E : ℝ) / 2) *
      (Real.exp (-(y ^ 2 / 2)) * f y))) = fun y => (2 * Real.pi) ^ (-(finrank ℝ E : ℝ) / 2) *
        (y ^ (finrank ℝ E - 1) * (Real.exp (-(y ^ 2 / 2)) * f y)) := by
    funext y; ring
  rw [h2, IntegrableOn, IntegrableOn, integrable_const_mul_iff (isUnit_iff_ne_zero.2 hc)]

theorem integral_fun_norm_eq_mul (f : ℝ → ℝ) :
    ∫ x, f ‖x‖ ∂(stdGaussian E) = finrank ℝ E * volume.real (ball (0 : E) 1) *
      (2 * Real.pi) ^ (-(finrank ℝ E : ℝ) / 2) * radial (finrank ℝ E) f := by
  rw [integral_stdGaussian, density_smul_eq, integral_fun_norm_addHaar (volume : Measure E)
    (fun y => (2 * Real.pi) ^ (-(finrank ℝ E : ℝ) / 2) * (Real.exp (-(y ^ 2 / 2)) * f y))]
  have h2 : (fun y : ℝ => y ^ (finrank ℝ E - 1) • ((2 * Real.pi) ^ (-(finrank ℝ E : ℝ) / 2) *
      (Real.exp (-(y ^ 2 / 2)) * f y))) = fun y => (2 * Real.pi) ^ (-(finrank ℝ E : ℝ) / 2) *
        (y ^ (finrank ℝ E - 1) * (Real.exp (-(y ^ 2 / 2)) * f y)) := by
    funext y; rw [smul_eq_mul]; ring
  rw [h2, integral_const_mul, nsmul_eq_mul, smul_eq_mul, radial]
  ring

/-- Radial functions of a standard Gaussian vector: `E f(‖g‖)` is a ratio of one-dimensional
integrals (the chi distribution with `finrank ℝ E` degrees of freedom). -/
theorem integral_fun_norm_eq_div (f : ℝ → ℝ) :
    ∫ x, f ‖x‖ ∂(stdGaussian E) = radial (finrank ℝ E) f / radial (finrank ℝ E) (fun _ => 1) := by
  have h0 := integral_fun_norm_eq_mul (E := E) (fun _ => 1)
  simp only [integral_const, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one,
    measureReal_univ_eq_one] at h0
  have hr : radial (finrank ℝ E) (fun _ => 1) ≠ 0 := by
    intro h; rw [h, mul_zero] at h0; exact one_ne_zero h0
  rw [eq_div_iff hr, integral_fun_norm_eq_mul]
  linear_combination (-(radial (finrank ℝ E) f)) * h0

omit [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem radial_integrand_eqOn {k : ℕ} (hk : 1 ≤ k) (s : ℝ) :
    EqOn (fun y : ℝ => y ^ (k - 1) * (Real.exp (-(y ^ 2 / 2)) * y ^ s))
      (fun y => y ^ ((k : ℝ) - 1 + s) * Real.exp (-(1 / 2) * y ^ (2 : ℝ))) (Ioi 0) := by
  intro y hy
  have hy0 : (0 : ℝ) < y := hy
  have e1 : y ^ ((k : ℝ) - 1) = y ^ (k - 1) := by
    rw [← Real.rpow_natCast, Nat.cast_sub hk, Nat.cast_one]
  simp only
  rw [Real.rpow_add hy0, e1, Real.rpow_two]
  ring_nf

omit [Nontrivial E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The radial integral of a power, through the Gamma function. -/
theorem radial_rpow {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : -(k : ℝ) < s) :
    radial k (fun y => y ^ s) =
      (1 / 2 : ℝ) ^ (-((k : ℝ) + s) / 2) * (1 / 2) * Real.Gamma (((k : ℝ) + s) / 2) := by
  have hq : -1 < (k : ℝ) - 1 + s := by linarith
  rw [radial, setIntegral_congr_fun measurableSet_Ioi (radial_integrand_eqOn hk s),
    integral_rpow_mul_exp_neg_mul_rpow (by norm_num) hq (by norm_num)]
  rw [show (k : ℝ) - 1 + s + 1 = k + s by ring]

end GaussRadial

section Moments
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Moments of the chi distribution: `E ‖g‖^s = 2^(s/2) Γ((k+s)/2) / Γ(k/2)` for `s > -k`. -/
theorem integral_norm_rpow (hk : 1 ≤ finrank ℝ E) {s : ℝ} (hs : -(finrank ℝ E : ℝ) < s) :
    ∫ x, ‖x‖ ^ s ∂(stdGaussian E) = 2 ^ (s / 2) *
      Real.Gamma (((finrank ℝ E : ℝ) + s) / 2) / Real.Gamma ((finrank ℝ E : ℝ) / 2) := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rw [integral_fun_norm_eq_div (fun y => y ^ s)]
  have h1 : (fun _ : ℝ => (1 : ℝ)) = fun y => y ^ (0 : ℝ) := funext fun y => (Real.rpow_zero y).symm
  have hk0 : (0 : ℝ) < finrank ℝ E := by exact_mod_cast (show 0 < finrank ℝ E by omega)
  rw [h1, radial_rpow hk hs, radial_rpow hk (by linarith), add_zero]
  have key : ∀ x : ℝ, (1 / 2 : ℝ) ^ x = 2 ^ (-x) := fun x => by
    rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
  rw [key, key, show -(-((finrank ℝ E : ℝ) + s) / 2) = (finrank ℝ E : ℝ) / 2 + s / 2 by ring,
    show -(-(finrank ℝ E : ℝ) / 2) = (finrank ℝ E : ℝ) / 2 by ring,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  have hG : Real.Gamma ((finrank ℝ E : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hp : (2 : ℝ) ^ ((finrank ℝ E : ℝ) / 2) ≠ 0 := by positivity
  field_simp
  ring

/-- `‖g‖^s` is integrable under the standard Gaussian exactly when `s > -k`. -/
theorem integrable_norm_rpow_iff (hk : 1 ≤ finrank ℝ E) (s : ℝ) :
    Integrable (fun x => ‖x‖ ^ s) (stdGaussian E) ↔ -(finrank ℝ E : ℝ) < s := by
  haveI : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  rw [integrable_fun_norm_iff_radial (f := fun y => y ^ s) (measurable_id.pow_const s)]
  constructor
  · intro h
    by_contra hs
    push_neg at hs
    have h' := h.mono_set (Ioo_subset_Ioi_self (b := (1 : ℝ)))
    have hpow : IntegrableOn (fun y : ℝ => y ^ ((finrank ℝ E : ℝ) - 1 + s)) (Ioo (0 : ℝ) 1) := by
      refine Integrable.mono' (h'.const_mul (Real.exp (1 / 2)))
        (measurable_id.pow_const _).aestronglyMeasurable ?_
      refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun y hy => ?_)
      have hy0 : 0 < y := hy.1
      have e := radial_integrand_eqOn hk s (show y ∈ Ioi 0 from hy0)
      simp only at e
      rw [e, Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hy0.le _)]
      have hex : 1 ≤ Real.exp (1 / 2) * Real.exp (-(1 / 2) * y ^ 2) := by
        rw [← Real.exp_add]
        apply Real.one_le_exp
        nlinarith [hy.1, hy.2]
      calc y ^ ((finrank ℝ E : ℝ) - 1 + s) = y ^ ((finrank ℝ E : ℝ) - 1 + s) * 1 := by ring
        _ ≤ y ^ ((finrank ℝ E : ℝ) - 1 + s) * (Real.exp (1 / 2) * Real.exp (-(1 / 2) * y ^ 2)) :=
          mul_le_mul_of_nonneg_left hex (Real.rpow_nonneg hy0.le _)
        _ = _ := by ring
    have := (intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).1 hpow
    linarith
  · intro hs
    have hq : -1 < (finrank ℝ E : ℝ) - 1 + s := by linarith
    exact (integrableOn_rpow_mul_exp_neg_mul_rpow hq one_le_two (by norm_num : (0 : ℝ) < 1 / 2)).congr_fun
      (radial_integrand_eqOn hk s).symm measurableSet_Ioi

/-- Mean of the chi-square distribution: `E ‖g‖² = k`. -/
theorem integral_norm_sq : ∫ x, ‖x‖ ^ 2 ∂(stdGaussian E) = finrank ℝ E := by
  by_cases hk : finrank ℝ E = 0
  · haveI : Subsingleton E := Module.finrank_zero_iff.1 hk
    have h0 : ∀ x : E, ‖x‖ ^ 2 = 0 := fun x => by simp [Subsingleton.elim x 0]
    simp_rw [h0]
    simp [hk]
  · have hk1 : 1 ≤ finrank ℝ E := Nat.one_le_iff_ne_zero.2 hk
    have hk0 : (0 : ℝ) < finrank ℝ E := by exact_mod_cast Nat.pos_of_ne_zero hk
    have h := integral_norm_rpow hk1 (s := 2) (by linarith)
    simp_rw [Real.rpow_two] at h
    rw [h, show ((finrank ℝ E : ℝ) + 2) / 2 = (finrank ℝ E : ℝ) / 2 + 1 by ring,
      Real.Gamma_add_one (by positivity), show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
    have hG : Real.Gamma ((finrank ℝ E : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    field_simp

theorem integrable_norm_sq : Integrable (fun x => ‖x‖ ^ 2) (stdGaussian E) := by
  by_cases hk : finrank ℝ E = 0
  · haveI : Subsingleton E := Module.finrank_zero_iff.1 hk
    have h0 : (fun x : E => ‖x‖ ^ 2) = fun _ => 0 := funext fun x => by
      simp [Subsingleton.elim x 0]
    rw [h0]
    exact integrable_zero _ _ _
  · have hk1 : 1 ≤ finrank ℝ E := Nat.one_le_iff_ne_zero.2 hk
    have h := (integrable_norm_rpow_iff (E := E) hk1 2).2 (by
      have : (0 : ℝ) ≤ finrank ℝ E := Nat.cast_nonneg _
      linarith)
    simp_rw [Real.rpow_two] at h
    exact h

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem inv_norm_sq_eq : (fun x : E => 1 / ‖x‖ ^ 2) = fun x => ‖x‖ ^ (-2 : ℝ) := by
  funext x
  rw [Real.rpow_neg (norm_nonneg x), Real.rpow_two, one_div]

/-- Inverse moment of the chi-square distribution, integrability: for `k ≥ 3`,
`1 / ‖g‖²` is integrable. -/
theorem integrable_inv_norm_sq (hk : 3 ≤ finrank ℝ E) :
    Integrable (fun x => 1 / ‖x‖ ^ 2) (stdGaussian E) := by
  rw [inv_norm_sq_eq, integrable_norm_rpow_iff (by omega)]
  have : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hk
  linarith

/-- Inverse moment of the chi-square distribution: `E [1 / ‖g‖²] = 1 / (k - 2)` for `k ≥ 3`. -/
theorem integral_inv_norm_sq (hk : 3 ≤ finrank ℝ E) :
    ∫ x, 1 / ‖x‖ ^ 2 ∂(stdGaussian E) = 1 / ((finrank ℝ E : ℝ) - 2) := by
  have hk3 : (3 : ℝ) ≤ finrank ℝ E := by exact_mod_cast hk
  rw [inv_norm_sq_eq, integral_norm_rpow (by omega) (by linarith),
    show ((finrank ℝ E : ℝ) + -2) / 2 = ((finrank ℝ E : ℝ) - 2) / 2 by ring,
    show (finrank ℝ E : ℝ) / 2 = ((finrank ℝ E : ℝ) - 2) / 2 + 1 by ring,
    Real.Gamma_add_one (by
      have : (0 : ℝ) < ((finrank ℝ E : ℝ) - 2) / 2 := by linarith
      exact this.ne'),
    show (-2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
  have hG : Real.Gamma (((finrank ℝ E : ℝ) - 2) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have h2 : (finrank ℝ E : ℝ) - 2 ≠ 0 := by linarith
  field_simp
  ring

/-- Item 5, both cases together: for `k ≥ 3`, `1/‖g‖²` is integrable with mean `1/(k-2)`. -/
theorem inverse_chiSquare (hk : 3 ≤ finrank ℝ E) :
    Integrable (fun x => 1 / ‖x‖ ^ 2) (stdGaussian E) ∧
      ∫ x, 1 / ‖x‖ ^ 2 ∂(stdGaussian E) = 1 / ((finrank ℝ E : ℝ) - 2) :=
  ⟨integrable_inv_norm_sq hk, integral_inv_norm_sq hk⟩

/-- For `k ∈ {1, 2}`, `1 / ‖g‖²` is not integrable (infinite inverse moment). -/
theorem not_integrable_inv_norm_sq (hk1 : 1 ≤ finrank ℝ E) (hk2 : finrank ℝ E ≤ 2) :
    ¬Integrable (fun x => 1 / ‖x‖ ^ 2) (stdGaussian E) := by
  rw [inv_norm_sq_eq, integrable_norm_rpow_iff hk1]
  have : (finrank ℝ E : ℝ) ≤ 2 := by exact_mod_cast hk2
  linarith

end Moments

section Projection
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The orthogonal projection onto `K` sends the standard Gaussian of `E` to the standard
Gaussian of `K`. -/
theorem map_orthogonalProjection (K : Submodule ℝ E) :
    (stdGaussian E).map (fun x => K.orthogonalProjection x) = stdGaussian K := by
  have h := map_of_inner (E := E) (F := K) (K.orthogonalProjection : E →ₗ[ℝ] K) Subtype.val
    (fun x t => by
      simp only [ContinuousLinearMap.coe_coe]
      exact Submodule.inner_orthogonalProjection_eq_of_mem_right (K := K) t x)
    (fun t => rfl)
  exact h

omit [MeasurableSpace E] [BorelSpace E] in
theorem norm_proj_eq (K : Submodule ℝ E) (x : E) :
    ‖Ceiling.Linear.proj K x‖ = ‖K.orthogonalProjection x‖ := rfl

theorem measurable_inv_norm_sq {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F]
    [OpensMeasurableSpace F] : Measurable fun y : F => 1 / ‖y‖ ^ 2 :=
  measurable_const.div (measurable_norm.pow_const 2)

/-- Item 6: for the orthogonal projection `Q = proj K` of rank `r ≥ 3`,
`1 / ‖Q g‖²` is integrable with mean `1 / (r - 2)`. -/
theorem inverse_chiSquare_proj (K : Submodule ℝ E) (hr : 3 ≤ finrank ℝ K) :
    Integrable (fun x => 1 / ‖Ceiling.Linear.proj K x‖ ^ 2) (stdGaussian E) ∧
      ∫ x, 1 / ‖Ceiling.Linear.proj K x‖ ^ 2 ∂(stdGaussian E) = 1 / ((finrank ℝ K : ℝ) - 2) := by
  have hπ : Measurable fun x => K.orthogonalProjection x :=
    K.orthogonalProjection.continuous.measurable
  have hg := (measurable_inv_norm_sq (F := K)).aestronglyMeasurable
    (μ := (stdGaussian E).map (fun x => K.orthogonalProjection x))
  have he : (fun x => 1 / ‖Ceiling.Linear.proj K x‖ ^ 2) =
      (fun y : K => 1 / ‖y‖ ^ 2) ∘ fun x => K.orthogonalProjection x := by
    funext x; simp only [Function.comp_apply, norm_proj_eq]
  constructor
  · rw [he, ← integrable_map_measure hg hπ.aemeasurable, map_orthogonalProjection]
    exact integrable_inv_norm_sq hr
  · have h := integral_map (μ := stdGaussian E) hπ.aemeasurable hg
    rw [map_orthogonalProjection, integral_inv_norm_sq hr] at h
    rw [h]
    rfl

/-- Item 6, small ranks: for `Q = proj K` of rank `1` or `2`, `1 / ‖Q g‖²` is not integrable. -/
theorem not_integrable_inv_norm_sq_proj (K : Submodule ℝ E) (hr1 : 1 ≤ finrank ℝ K)
    (hr2 : finrank ℝ K ≤ 2) :
    ¬Integrable (fun x => 1 / ‖Ceiling.Linear.proj K x‖ ^ 2) (stdGaussian E) := by
  have hπ : Measurable fun x => K.orthogonalProjection x :=
    K.orthogonalProjection.continuous.measurable
  have hg := (measurable_inv_norm_sq (F := K)).aestronglyMeasurable
    (μ := (stdGaussian E).map (fun x => K.orthogonalProjection x))
  have he : (fun x => 1 / ‖Ceiling.Linear.proj K x‖ ^ 2) =
      (fun y : K => 1 / ‖y‖ ^ 2) ∘ fun x => K.orthogonalProjection x := by
    funext x; simp only [Function.comp_apply, norm_proj_eq]
  rw [he, ← integrable_map_measure hg hπ.aemeasurable, map_orthogonalProjection]
  exact not_integrable_inv_norm_sq hr1 hr2

omit [MeasurableSpace E] [BorelSpace E] in
/-- A self-adjoint idempotent is the orthogonal projection onto its range. -/
theorem proj_range_eq {Q : E →ₗ[ℝ] E} (hsym : Q.IsSymmetric) (hidem : Q ∘ₗ Q = Q) :
    Ceiling.Linear.proj (LinearMap.range Q) = Q := by
  ext x
  have hQQ : ∀ y, Q (Q y) = Q y := fun y => LinearMap.congr_fun hidem y
  change ((LinearMap.range Q).orthogonalProjection x : E) = Q x
  refine Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero (LinearMap.mem_range_self Q x)
    fun w hw => ?_
  obtain ⟨y, rfl⟩ := hw
  rw [← hsym, map_sub, hQQ, sub_self, inner_zero_left]

/-- Item 6 for an arbitrary orthogonal projection `Q` (self-adjoint idempotent) of rank
`r ≥ 3`. -/
theorem inverse_chiSquare_symm_idem {Q : E →ₗ[ℝ] E} (hsym : Q.IsSymmetric) (hidem : Q ∘ₗ Q = Q)
    (hr : 3 ≤ finrank ℝ (LinearMap.range Q)) :
    Integrable (fun x => 1 / ‖Q x‖ ^ 2) (stdGaussian E) ∧
      ∫ x, 1 / ‖Q x‖ ^ 2 ∂(stdGaussian E) = 1 / ((finrank ℝ (LinearMap.range Q) : ℝ) - 2) := by
  have h := inverse_chiSquare_proj (LinearMap.range Q) hr
  rwa [proj_range_eq hsym hidem] at h

/-- Item 6 for an arbitrary orthogonal projection `Q` of rank `1` or `2`. -/
theorem not_integrable_symm_idem {Q : E →ₗ[ℝ] E} (hsym : Q.IsSymmetric) (hidem : Q ∘ₗ Q = Q)
    (hr1 : 1 ≤ finrank ℝ (LinearMap.range Q)) (hr2 : finrank ℝ (LinearMap.range Q) ≤ 2) :
    ¬Integrable (fun x => 1 / ‖Q x‖ ^ 2) (stdGaussian E) := by
  have h := not_integrable_inv_norm_sq_proj (LinearMap.range Q) hr1 hr2
  rwa [proj_range_eq hsym hidem] at h

end Projection

section Isotropy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The coordinate of a standard Gaussian vector along a unit vector is standard normal. -/
theorem map_inner_of_norm_one {v : E} (hv : ‖v‖ = 1) :
    (stdGaussian E).map (fun x => ⟪v, x⟫_ℝ) = stdGaussian ℝ := by
  have h := map_of_inner (E := E) (F := ℝ) ((innerSL ℝ v : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ)
    (fun s => s • v)
    (fun x t => by
      simp only [ContinuousLinearMap.coe_coe, innerSL_apply, real_inner_smul_right]
      rw [real_inner_comm x v]
      simp [mul_comm])
    (fun t => by rw [norm_smul, hv, mul_one])
  simpa using h

/-- Second moments, integrability: `⟪v, g⟫²` is integrable. -/
theorem integrable_inner_sq (v : E) : Integrable (fun x => ⟪v, x⟫_ℝ ^ 2) (stdGaussian E) := by
  refine Integrable.mono' (integrable_norm_sq.const_mul (‖v‖ ^ 2))
    ((continuous_const.inner continuous_id).pow 2).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← mul_pow]
  calc ⟪v, x⟫_ℝ ^ 2 = |⟪v, x⟫_ℝ| ^ 2 := (sq_abs _).symm
    _ ≤ (‖v‖ * ‖x‖) ^ 2 := by gcongr; exact abs_real_inner_le_norm v x

/-- Second moments: `E ⟪v, g⟫² = ‖v‖²`, the identity covariance. -/
theorem integral_inner_sq (v : E) : ∫ x, ⟪v, x⟫_ℝ ^ 2 ∂(stdGaussian E) = ‖v‖ ^ 2 := by
  by_cases hv : v = 0
  · simp [hv]
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  set u : E := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := norm_smul_inv_norm hv
  have hpt : ∀ x : E, ⟪v, x⟫_ℝ ^ 2 = ‖v‖ ^ 2 * ⟪u, x⟫_ℝ ^ 2 := fun x => by
    simp only [u, real_inner_smul_left]
    field_simp
  simp_rw [hpt]
  rw [integral_const_mul]
  have hm : Measurable fun x : E => ⟪u, x⟫_ℝ := (continuous_const.inner continuous_id).measurable
  have h1 : ∫ x, ⟪u, x⟫_ℝ ^ 2 ∂(stdGaussian E) = 1 := by
    rw [← integral_map (f := fun y : ℝ => y ^ 2) hm.aemeasurable
      (continuous_pow 2).aestronglyMeasurable, map_inner_of_norm_one hu]
    have h := integral_norm_sq (E := ℝ)
    simp only [Real.norm_eq_abs, sq_abs, finrank_self, Nat.cast_one] at h
    exact h
  rw [h1, mul_one]

end Isotropy
end Ceiling.Gauss
