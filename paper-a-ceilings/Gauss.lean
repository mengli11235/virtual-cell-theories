import Mathlib.Probability.Distributions.Gaussian
import Mathlib.MeasureTheory.Measure.CharacteristicFunction
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Independence.Basic
import Linear

/-!
# The standard Gaussian measure on a finite-dimensional real inner product space

* `stdGaussian E`: the image of `finrank ℝ E` independent `gaussianReal 0 1` coordinates under
  the standard orthonormal basis; `isProbabilityMeasure_stdGaussian`;
* `charFun_stdGaussian`: its characteristic function is `exp (-‖t‖² / 2)`;
* `map_synth`, `map_coord`: in every orthonormal basis the coordinates are i.i.d. standard normal;
* `map_of_inner`, `map_linearIsometryEquiv`: rotation invariance (more generally, invariance under
  every linear map whose adjoint is an isometry);
* `stdGaussian_eq_withDensity`: density `(2π)^(-n/2) exp (-‖x‖²/2)` with respect to the volume;
  `stdGaussian_submodule`: proper subspaces are null sets;
* `integral_odd`, `integral_inner_proj`: odd functions and the hidden part have mean zero;
* `map_addPair`, `indepFun_proj`: `P z` and `z - P z` are independent for every orthogonal
  projection `P`;
* `ae_linearIndependent`: `p ≤ finrank E` independent standard Gaussian vectors are linearly
  independent almost surely.
-/

namespace Ceiling.Gauss
open MeasureTheory ProbabilityTheory Complex Module
open scoped InnerProductSpace

/-- Fubini for a product of one-variable functions under a finite product of measures. -/
theorem integral_pi_prod {ι : Type*} [Fintype ι] (μ : ι → Measure ℝ) [∀ i, SigmaFinite (μ i)]
    (f : ι → ℝ → ℂ) :
    ∫ y, ∏ i, f i (y i) ∂(Measure.pi μ) = ∏ i, ∫ x, f i x ∂(μ i) :=
  @integral_fintype_prod_eq_prod ℂ _ ι _ (fun _ => ℝ) f (fun i => ⟨μ i⟩)
    (fun i => inferInstanceAs (SigmaFinite (μ i)))

section Def
variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The vector with coordinates `y` in the orthonormal basis `b`. -/
noncomputable def synth {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (y : ι → ℝ) : E :=
  ∑ i, y i • b i

/-- The standard Gaussian measure on `E`: the image of `n` independent standard normal
coordinates under the standard orthonormal basis, `n = finrank ℝ E`. -/
noncomputable def stdGaussian : Measure E :=
  (Measure.pi fun _ : Fin (finrank ℝ E) => gaussianReal 0 1).map
    (synth E (stdOrthonormalBasis ℝ E))

variable {E}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_synth {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    Continuous (synth E b) :=
  continuous_finset_sum _ fun i _ => (continuous_apply i).smul continuous_const

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem inner_synth {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (y : ι → ℝ) (t : E) :
    ⟪synth E b y, t⟫_ℝ = ∑ i, y i * ⟪b i, t⟫_ℝ := by
  simp [synth, sum_inner, real_inner_smul_left]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem sum_sq_inner {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (t : E) :
    ∑ i, ⟪b i, t⟫_ℝ ^ 2 = ‖t‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner t t]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm t, sq]

omit [FiniteDimensional ℝ E] in
theorem charFun_synth {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (t : E) :
    charFun ((Measure.pi fun _ : ι => gaussianReal 0 1).map (synth E b)) t =
      cexp (-((‖t‖ ^ 2 / 2 : ℝ) : ℂ)) := by
  rw [charFun_apply, integral_map (continuous_synth b).measurable.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))]
  have h : ∀ y : ι → ℝ, cexp (⟪synth E b y, t⟫_ℝ * I) =
      ∏ i, cexp (↑(⟪b i, t⟫_ℝ) * ↑(y i) * I) := by
    intro y
    rw [inner_synth, ← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  simp_rw [h]
  rw [integral_pi_prod (fun _ => gaussianReal 0 1)
    (fun i x => cexp (↑(⟪b i, t⟫_ℝ) * ↑x * I))]
  simp_rw [← charFun_apply_real, charFun_gaussianReal]
  rw [← Complex.exp_sum, ← sum_sq_inner b t]
  congr 1
  push_cast
  rw [Finset.sum_div, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => by ring

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem measurable_synth {ι : Type*} [Fintype ι] [BorelSpace E] (b : OrthonormalBasis ι ℝ E) :
    Measurable (synth E b) :=
  (continuous_synth b).measurable

instance isProbabilityMeasure_stdGaussian : IsProbabilityMeasure (stdGaussian E) :=
  isProbabilityMeasure_map (measurable_synth _).aemeasurable

/-- The characteristic function of the standard Gaussian is `exp (-‖t‖² / 2)`. -/
theorem charFun_stdGaussian (t : E) :
    charFun (stdGaussian E) t = cexp (-((‖t‖ ^ 2 / 2 : ℝ) : ℂ)) :=
  charFun_synth _ t

/-- A finite measure with characteristic function `exp (-‖t‖² / 2)` is the standard Gaussian. -/
theorem eq_stdGaussian_of_charFun {μ : Measure E} [IsFiniteMeasure μ]
    (h : ∀ t, charFun μ t = cexp (-((‖t‖ ^ 2 / 2 : ℝ) : ℂ))) : μ = stdGaussian E :=
  Measure.ext_of_charFun (funext fun t => by rw [h, charFun_stdGaussian])

/-- Independent standard normal coordinates in any orthonormal basis give the standard
Gaussian. -/
theorem map_synth {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    (Measure.pi fun _ : ι => gaussianReal 0 1).map (synth E b) = stdGaussian E := by
  haveI : IsProbabilityMeasure ((Measure.pi fun _ : ι => gaussianReal 0 1).map (synth E b)) :=
    isProbabilityMeasure_map (measurable_synth b).aemeasurable
  exact eq_stdGaussian_of_charFun (charFun_synth b)

/-- The coordinates of a vector in the orthonormal basis `b`. -/
noncomputable def coord {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (x : E) : ι → ℝ := fun i => ⟪b i, x⟫_ℝ

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem coord_synth {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (y : ι → ℝ) :
    coord b (synth E b y) = y := by
  funext i
  exact b.orthonormal.inner_right_fintype y i

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem synth_coord {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) (x : E) :
    synth E b (coord b x) = x := by
  unfold synth coord
  exact b.sum_repr' x

omit [FiniteDimensional ℝ E] in
theorem measurable_coord {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) : Measurable (coord b) :=
  measurable_pi_lambda _ fun _ => (continuous_const.inner continuous_id).measurable

/-- Rotation invariance, coordinate form: in every orthonormal basis the coordinates of a
standard Gaussian vector are independent standard normal variables. -/
theorem map_coord {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E) :
    (stdGaussian E).map (coord b) = Measure.pi fun _ : ι => gaussianReal 0 1 := by
  rw [← map_synth b, Measure.map_map (measurable_coord b) (measurable_synth b)]
  have : coord b ∘ synth E b = id := funext fun y => coord_synth b y
  rw [this, Measure.map_id]

/-- The characteristic function of an image measure under a linear map with an adjoint `S`. -/
theorem charFun_map_of_inner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] {μ : Measure E}
    (T : E →ₗ[ℝ] F) (S : F → E) (hS : ∀ x t, ⟪T x, t⟫_ℝ = ⟪x, S t⟫_ℝ) (t : F) :
    charFun (μ.map T) t = charFun μ (S t) := by
  rw [charFun_apply, integral_map T.continuous_of_finiteDimensional.measurable.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop)), charFun_apply]
  simp_rw [hS]

/-- A linear map whose adjoint is an isometry sends the standard Gaussian to the standard
Gaussian. -/
theorem map_of_inner {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    (T : E →ₗ[ℝ] F) (S : F → E) (hS : ∀ x t, ⟪T x, t⟫_ℝ = ⟪x, S t⟫_ℝ)
    (hn : ∀ t, ‖S t‖ = ‖t‖) :
    (stdGaussian E).map T = stdGaussian F := by
  haveI : IsProbabilityMeasure ((stdGaussian E).map T) :=
    isProbabilityMeasure_map T.continuous_of_finiteDimensional.measurable.aemeasurable
  refine eq_stdGaussian_of_charFun fun t => ?_
  rw [charFun_map_of_inner T S hS, charFun_stdGaussian, hn]

/-- Rotation invariance: every linear isometry equivalence preserves the standard Gaussian. -/
theorem map_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] (L : E ≃ₗᵢ[ℝ] F) :
    (stdGaussian E).map L = stdGaussian F := by
  have := map_of_inner (L.toLinearEquiv.toLinearMap) L.symm
    (fun x t => by
      rw [← L.inner_map_map x (L.symm t), L.apply_symm_apply]; rfl)
    (fun t => L.symm.norm_map t)
  exact this

/-- Rotation invariance as a measure-preserving statement. -/
theorem measurePreserving_linearIsometryEquiv (L : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving L (stdGaussian E) (stdGaussian E) :=
  ⟨L.continuous.measurable, map_linearIsometryEquiv L⟩

end Def

section Density
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The standard Gaussian density `(2π)^(-n/2) exp (-‖x‖² / 2)` on `E`, `n = finrank ℝ E`. -/
noncomputable def density (x : E) : ℝ :=
  (2 * Real.pi) ^ (-(finrank ℝ E : ℝ) / 2) * Real.exp (-(‖x‖ ^ 2 / 2))

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem density_nonneg (x : E) : 0 ≤ density x := by
  unfold density; positivity

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_density : Continuous (density (E := E)) := by
  unfold density; fun_prop

theorem normConst_mul (k : ℕ) :
    (2 * Real.pi) ^ (-(k : ℝ) / 2) * (Real.pi / (1 / 2)) ^ ((k : ℝ) / 2) = 1 := by
  have h2 : Real.pi / (1 / 2) = 2 * Real.pi := by ring
  rw [h2, neg_div, Real.rpow_neg (by positivity)]
  exact inv_mul_cancel₀ (by positivity)

theorem integral_exp_half :
    ∫ x : E, Real.exp (-(‖x‖ ^ 2 / 2)) = (Real.pi / (1 / 2)) ^ ((finrank ℝ E : ℝ) / 2) := by
  rw [← GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) (by norm_num : (0 : ℝ) < 1 / 2)]
  congr 1
  funext x
  congr 1
  ring

theorem integral_density : ∫ x : E, density x = 1 := by
  unfold density
  rw [integral_const_mul, integral_exp_half, normConst_mul]

theorem integrable_density : Integrable (density (E := E)) :=
  Integrable.of_integral_ne_zero (by rw [integral_density]; exact one_ne_zero)

/-- The Gaussian law as a measure with density with respect to the volume. -/
noncomputable def densityMeasure (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Measure E :=
  volume.withDensity fun x => ENNReal.ofReal (density x)

instance : IsFiniteMeasure (densityMeasure E) :=
  isFiniteMeasure_withDensity_ofReal integrable_density.2

theorem integral_densityMeasure {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (g : E → G) :
    ∫ x, g x ∂(densityMeasure E) = ∫ x, density x • g x := by
  have hm : Measurable fun x : E => (density x).toNNReal :=
    continuous_density.measurable.real_toNNReal
  unfold densityMeasure
  rw [show (fun x : E => ENNReal.ofReal (density x)) = fun x => ((density x).toNNReal : ENNReal)
    from rfl, integral_withDensity_eq_integral_smul hm]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [NNReal.smul_def, Real.coe_toNNReal _ (density_nonneg x)]

theorem charFun_densityMeasure (t : E) :
    charFun (densityMeasure E) t = cexp (-((‖t‖ ^ 2 / 2 : ℝ) : ℂ)) := by
  rw [charFun_apply, integral_densityMeasure]
  have hpt : ∀ x : E, density x • cexp (⟪x, t⟫_ℝ * I) =
      (((2 * Real.pi) ^ (-(finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
        cexp (-(1 / 2 : ℂ) * (‖x‖ : ℂ) ^ 2 + I * ((⟪t, x⟫_ℝ : ℝ) : ℂ)) := by
    intro x
    rw [Complex.real_smul, density, Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc,
      ← Complex.exp_add, real_inner_comm]
    congr 2
    push_cast
    ring
  simp_rw [hpt]
  rw [integral_const_mul, GaussianFourier.integral_cexp_neg_mul_sq_norm_add (by norm_num)]
  have hc : (((2 * Real.pi) ^ (-(finrank ℝ E : ℝ) / 2) : ℝ) : ℂ) *
      ((Real.pi : ℂ) / (1 / 2)) ^ ((finrank ℝ E : ℂ) / 2) = 1 := by
    have e1 : ((Real.pi : ℂ) / (1 / 2)) = ((Real.pi / (1 / 2) : ℝ) : ℂ) := by push_cast; ring
    have e2 : ((finrank ℝ E : ℂ) / 2) = (((finrank ℝ E : ℝ) / 2 : ℝ) : ℂ) := by push_cast; ring
    rw [e1, e2, ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_mul, normConst_mul,
      Complex.ofReal_one]
  rw [← mul_assoc, hc, one_mul]
  congr 1
  rw [I_sq]
  push_cast
  ring

/-- The standard Gaussian has density `density` with respect to the volume of `E`. -/
theorem stdGaussian_eq_withDensity :
    stdGaussian E = volume.withDensity fun x => ENNReal.ofReal (density x) :=
  (eq_stdGaussian_of_charFun charFun_densityMeasure).symm

theorem stdGaussian_eq_densityMeasure : stdGaussian E = densityMeasure E :=
  stdGaussian_eq_withDensity

theorem integral_stdGaussian {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (g : E → G) :
    ∫ x, g x ∂(stdGaussian E) = ∫ x, density x • g x := by
  rw [stdGaussian_eq_densityMeasure, integral_densityMeasure]

theorem integrable_stdGaussian_iff {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : E → G} : Integrable g (stdGaussian E) ↔ Integrable (fun x => density x • g x) := by
  have hm : Measurable fun x : E => (density x).toNNReal :=
    continuous_density.measurable.real_toNNReal
  rw [stdGaussian_eq_withDensity, show (fun x : E => ENNReal.ofReal (density x)) =
    fun x => ((density x).toNNReal : ENNReal) from rfl, integrable_withDensity_iff_integrable_smul hm]
  refine integrable_congr (Filter.Eventually.of_forall fun x => ?_)
  simp only
  rw [NNReal.smul_def, Real.coe_toNNReal _ (density_nonneg x)]

/-- The standard Gaussian is absolutely continuous with respect to the volume. -/
theorem stdGaussian_absolutelyContinuous : stdGaussian E ≪ volume := by
  rw [stdGaussian_eq_withDensity]
  exact withDensity_absolutelyContinuous _ _

/-- A proper subspace is a null set for the standard Gaussian. -/
theorem stdGaussian_submodule {K : Submodule ℝ E} (hK : K ≠ ⊤) : stdGaussian E K = 0 :=
  stdGaussian_absolutelyContinuous (Measure.addHaar_submodule volume K hK)

end Density

section Symmetric
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- An odd function has integral zero under the standard Gaussian (no integrability needed). -/
theorem integral_odd {g : E → ℝ} (hg : ∀ x, g (-x) = -g x) : ∫ x, g x ∂(stdGaussian E) = 0 := by
  let L : E ≃ₗᵢ[ℝ] E := LinearIsometryEquiv.neg ℝ
  have h := (measurePreserving_linearIsometryEquiv L).integral_comp
    L.toHomeomorph.measurableEmbedding g
  have hL : ∀ x, g (L x) = -g x := fun x => hg x
  simp_rw [hL, integral_neg] at h
  linarith

/-- The hidden part of a standard Gaussian state has mean zero in every direction. -/
theorem integral_inner_proj (K : Submodule ℝ E) (w : E) :
    ∫ x, (inner w (Ceiling.Linear.proj K x) : ℝ) ∂(stdGaussian E) = 0 :=
  integral_odd fun x => by rw [map_neg, inner_neg_right]

end Symmetric

section Indep
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (K : Submodule ℝ E)

/-- A subspace carries the Borel σ-algebra of its subspace topology. -/
instance borelSpace_submodule {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] (K : Submodule ℝ F) : BorelSpace K :=
  Subtype.borelSpace (K : Set F)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem continuous_addPair : Continuous fun p : K × Kᗮ => (p.1 : E) + p.2 :=
  (continuous_subtype_val.comp continuous_fst).add (continuous_subtype_val.comp continuous_snd)

/-- A standard Gaussian vector is the sum of independent standard Gaussian vectors in `K` and
in its orthogonal complement. -/
theorem map_addPair :
    ((stdGaussian K).prod (stdGaussian Kᗮ)).map (fun p : K × Kᗮ => (p.1 : E) + p.2) =
      stdGaussian E := by
  have hm : Measurable fun p : K × Kᗮ => (p.1 : E) + p.2 := (continuous_addPair K).measurable
  haveI : IsProbabilityMeasure (((stdGaussian K).prod (stdGaussian Kᗮ)).map
      (fun p : K × Kᗮ => (p.1 : E) + p.2)) := isProbabilityMeasure_map hm.aemeasurable
  refine eq_stdGaussian_of_charFun fun t => ?_
  rw [charFun_apply, integral_map hm.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  have hpt : ∀ p : K × Kᗮ, cexp (⟪(p.1 : E) + p.2, t⟫_ℝ * I) =
      cexp (⟪p.1, K.orthogonalProjection t⟫_ℝ * I) *
        cexp (⟪p.2, Kᗮ.orthogonalProjection t⟫_ℝ * I) := by
    intro p
    rw [← Complex.exp_add, inner_add_left, Submodule.inner_orthogonalProjection_eq_of_mem_left,
      Submodule.inner_orthogonalProjection_eq_of_mem_left]
    push_cast
    ring_nf
  simp_rw [hpt]
  rw [integral_prod_mul (fun u : K => cexp (⟪u, K.orthogonalProjection t⟫_ℝ * I))
    (fun w : Kᗮ => cexp (⟪w, Kᗮ.orthogonalProjection t⟫_ℝ * I)), ← charFun_apply,
    ← charFun_apply, charFun_stdGaussian, charFun_stdGaussian, ← Complex.exp_add,
    Submodule.norm_sq_eq_add_norm_sq_projection t K]
  congr 1
  push_cast
  ring

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem proj_addPair [FiniteDimensional ℝ E] (p : K × Kᗮ) :
    Ceiling.Linear.proj K ((p.1 : E) + p.2) = p.1 := by
  rw [map_add, Ceiling.Linear.proj_of_mem p.1.2]
  have : Ceiling.Linear.proj K (p.2 : E) = 0 := by
    simp [Ceiling.Linear.proj,
      Submodule.orthogonalProjection_mem_subspace_orthogonalComplement_eq_zero p.2.2]
  rw [this, add_zero]

/-- The hidden part `P z` and the visible part `z - P z` of a standard Gaussian state are
independent. -/
theorem indepFun_proj :
    IndepFun (Ceiling.Linear.proj K) (fun x => x - Ceiling.Linear.proj K x) (stdGaussian E) := by
  set P := Ceiling.Linear.proj K
  set ρ := (stdGaussian K).prod (stdGaussian Kᗮ)
  set Φ : K × Kᗮ → E := fun p => (p.1 : E) + p.2
  have hΦ : Measurable Φ := (continuous_addPair K).measurable
  have hP : Measurable P := P.continuous_of_finiteDimensional.measurable
  have hQ : Measurable fun x => x - P x := measurable_id.sub hP
  rw [indepFun_iff_map_prod_eq_prod_map_map hP.aemeasurable hQ.aemeasurable,
    ← map_addPair K, Measure.map_map hP hΦ, Measure.map_map hQ hΦ,
    Measure.map_map (hP.prodMk hQ) hΦ]
  have e1 : P ∘ Φ = Subtype.val ∘ Prod.fst := funext fun p => proj_addPair K p
  have e2 : (fun x => x - P x) ∘ Φ = Subtype.val ∘ Prod.snd := funext fun p => by
    simp only [Function.comp_apply, Φ, P, proj_addPair K p, add_sub_cancel_left]
  have e3 : (fun x => (P x, x - P x)) ∘ Φ = Prod.map Subtype.val Subtype.val :=
    funext fun p => by
      simp only [Function.comp_apply, Φ, P, proj_addPair K p, add_sub_cancel_left, Prod.map]
  rw [e1, e2, e3, ← Measure.map_map measurable_subtype_coe measurable_fst,
    ← Measure.map_map measurable_subtype_coe measurable_snd, Measure.map_fst_prod,
    Measure.map_snd_prod, measure_univ, measure_univ, one_smul, one_smul,
    Measure.map_prod_map _ _ measurable_subtype_coe measurable_subtype_coe]

end Indep

section Rank
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Almost sure full rank: `p ≤ finrank E` independent standard Gaussian vectors are linearly
independent almost surely. -/
theorem ae_linearIndependent {p : ℕ} (hp : p ≤ finrank ℝ E) :
    ∀ᵐ v ∂(Measure.pi fun _ : Fin p => stdGaussian E), LinearIndependent ℝ v := by
  induction p with
  | zero => exact Filter.Eventually.of_forall fun v => linearIndependent_empty_type
  | succ p ih =>
    have ih := ih (Nat.le_of_succ_le hp)
    set γ := stdGaussian E
    set ν := Measure.pi fun _ : Fin p => γ
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p + 1) => E) 0
    have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (p + 1) => γ) (γ.prod ν) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (p + 1) => γ) 0
    set B : Set (Fin (p + 1) → E) := {f | ¬LinearIndependent ℝ f}
    have hB : MeasurableSet B := (isOpen_setOf_linearIndependent).measurableSet.compl
    set S := e.symm ⁻¹' B
    have hS : MeasurableSet S := e.symm.measurable hB
    have hBS : B = e ⁻¹' S := by
      ext f; simp [S]
    rw [ae_iff]
    change (Measure.pi fun _ : Fin (p + 1) => γ) B = 0
    rw [hBS, hmp.measure_preimage_equiv, Measure.prod_apply_symm hS]
    have h0 : (fun w : Fin p → E => γ ((fun x => (x, w)) ⁻¹' S)) =ᵐ[ν] 0 := by
      filter_upwards [ih] with w hw
      have hsec : (fun x => (x, w)) ⁻¹' S = (Submodule.span ℝ (Set.range w) : Set E) := by
        ext x
        simp only [S, B, Set.mem_preimage, Set.mem_setOf_eq, SetLike.mem_coe]
        rw [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
          Fin.insertNth_zero', linearIndependent_fin_cons]
        tauto
      rw [hsec, Pi.zero_apply]
      refine stdGaussian_submodule fun htop => ?_
      have h1 := finrank_range_le_card (R := ℝ) w
      unfold Set.finrank at h1
      rw [htop, finrank_top, Fintype.card_fin] at h1
      omega
    rw [lintegral_congr_ae h0]
    simp

end Rank
end Ceiling.Gauss
