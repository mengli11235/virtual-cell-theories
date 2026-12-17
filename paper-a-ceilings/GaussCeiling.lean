import AnyPredictor
import ChiSquare

/-!
# The Gaussian case of the ceiling for every predictor

For a state with standard Gaussian law (paper A, Corollary `cor:gauss`), the hypotheses of
`Ceiling.Cond.indep_ceiling` hold: the state is isotropic, the hidden part `P z` is independent
of the readout `A z` and has mean zero. Hence every measurable predictor with finite second
moment has error at least `H = hs (B ∘ P)`, gains at most `V` over the mean baseline, and with an
evaluation noise at most the fraction `V / (V + H + ν)`.
-/

namespace Ceiling.Gauss
open MeasureTheory ProbabilityTheory LinearMap Ceiling.Linear Ceiling.Moments Ceiling.Cond Module

section Iso
variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z]

/-- Item 3: the identity map is isotropic with scale `1` under the standard Gaussian. -/
theorem isotropic_id : Isotropic (stdGaussian Z) 1 (id : Z → Z) := fun v => by
  have he : (fun x : Z => (inner (id x) v : ℝ) ^ 2) = fun x => (inner v x : ℝ) ^ 2 :=
    funext fun x => by simp only [id_eq]; rw [real_inner_comm x v]
  refine ⟨?_, ?_⟩
  · rw [he]
    exact integrable_inner_sq v
  · rw [he, integral_inner_sq, one_mul]

end Iso

section Law
variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure[m0] Ω} [IsProbabilityMeasure μ]
variable {Z X : Type*}
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

omit [IsProbabilityMeasure μ] in
/-- A state with standard Gaussian law is isotropic with scale `1`. -/
theorem isotropic_of_map {z : Ω → Z} (hz : Measurable z) (hlaw : μ.map z = stdGaussian Z) :
    Isotropic μ 1 z := by
  intro v
  have hf : Measurable fun x : Z => (inner x v : ℝ) ^ 2 :=
    ((continuous_id.inner continuous_const).pow 2).measurable
  obtain ⟨h1, h2⟩ := isotropic_id (Z := Z) v
  refine ⟨?_, ?_⟩
  · rw [← hlaw] at h1
    exact (integrable_map_measure hf.aestronglyMeasurable hz.aemeasurable).1 h1
  · have h := integral_map (μ := μ) hz.aemeasurable hf.aestronglyMeasurable
    rw [hlaw] at h
    rw [← h]
    simpa using h2

omit [MeasurableSpace Z] [BorelSpace Z] [FiniteDimensional ℝ X] [MeasurableSpace X]
  [BorelSpace X] in
theorem readout_eq_comp (A : Z →ₗ[ℝ] X) (x : Z) : A x = A (x - proj (ker A) x) := by
  have h0 : A (proj (ker A) x) = 0 := by
    have := LinearMap.congr_fun (comp_proj_ker A) x
    rwa [LinearMap.comp_apply, LinearMap.zero_apply] at this
  rw [map_sub, h0, sub_zero]

omit [FiniteDimensional ℝ X] in
/-- For a state with standard Gaussian law, the hidden part `P z` is independent of the
readout `A z`. -/
theorem indep_hidden_readout (A : Z →ₗ[ℝ] X) {z : Ω → Z} (hz : Measurable z)
    (hlaw : μ.map z = stdGaussian Z) :
    Indep (MeasurableSpace.comap (fun ω => proj (ker A) (z ω)) inferInstance)
      (readout A z) μ := by
  set P := proj (ker A)
  have hP : Measurable P := P.continuous_of_finiteDimensional.measurable
  have hQ : Measurable fun x : Z => x - P x := measurable_id.sub hP
  have h1 : IndepFun (fun ω => P (z ω)) (fun ω => z ω - P (z ω)) μ := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (f := fun ω => P (z ω))
      (g := fun ω => z ω - P (z ω)) (hP.comp hz).aemeasurable (hQ.comp hz).aemeasurable]
    have h := indepFun_proj (E := Z) (ker A)
    rw [indepFun_iff_map_prod_eq_prod_map_map hP.aemeasurable hQ.aemeasurable, ← hlaw,
      Measure.map_map hP hz, Measure.map_map hQ hz, Measure.map_map (hP.prodMk hQ) hz] at h
    exact h
  rw [IndepFun_iff_Indep] at h1
  refine indep_of_indep_of_le_right h1 ?_
  have he : (fun ω => A (z ω)) = A ∘ fun ω => z ω - P (z ω) :=
    funext fun ω => readout_eq_comp A (z ω)
  unfold readout
  rw [he, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono A.continuous_of_finiteDimensional.measurable.comap_le

omit [IsProbabilityMeasure μ] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
/-- For a state with standard Gaussian law, the hidden part has mean zero. -/
theorem integral_inner_hidden (A : Z →ₗ[ℝ] X) {z : Ω → Z} (hz : Measurable z)
    (hlaw : μ.map z = stdGaussian Z) (w : Z) :
    ∫ ω, (inner w (proj (ker A) (z ω)) : ℝ) ∂μ = 0 := by
  have hf : Measurable fun x : Z => (inner w (proj (ker A) x) : ℝ) :=
    (continuous_const.inner (proj (ker A)).continuous_of_finiteDimensional).measurable
  rw [← integral_map (f := fun x : Z => (inner w (proj (ker A) x) : ℝ)) hz.aemeasurable
    hf.aestronglyMeasurable, hlaw]
  exact integral_inner_proj (ker A) w

end Law

section Corollary
variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure[m0] Ω} [IsProbabilityMeasure μ]
variable {Z X Y : Type*}
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- Corollary `cor:gauss`, Gaussian case: if the state has standard Gaussian law, every
measurable predictor with finite second moment has error at least `H = hs (B ∘ P)`. -/
theorem gauss_ceiling (A : Z →ₗ[ℝ] X) (B : Z →ₗ[ℝ] Y) {z : Ω → Z} (hz : Measurable z)
    (hlaw : μ.map z = stdGaussian Z) {F : X → Y} (hF : Measurable F)
    (hF2 : MemLp (fun ω => F (A (z ω))) 2 μ) :
    hs (B ∘ₗ proj (ker A)) ≤ err (μ := μ) A B z F :=
  indep_ceiling (A := A) B hz (isotropic_of_map hz hlaw) (indep_hidden_readout A hz hlaw)
    (integral_inner_hidden A hz hlaw) hF hF2

/-- The same with the canonical sample space `Ω = Z`, `μ = stdGaussian Z`, `z = id`. -/
theorem gauss_ceiling_id (A : Z →ₗ[ℝ] X) (B : Z →ₗ[ℝ] Y) {F : X → Y} (hF : Measurable F)
    (hF2 : MemLp (fun x => F (A x)) 2 (stdGaussian Z)) :
    hs (B ∘ₗ proj (ker A)) ≤ err (μ := stdGaussian Z) A B id F :=
  gauss_ceiling A B measurable_id (Measure.map_id) hF hF2

/-- Corollary `cor:gauss`, second claim: for a Gaussian state no predictor improves on the
mean baseline by more than the visible variance `V`. -/
theorem gauss_gain_le (A : Z →ₗ[ℝ] X) (B : Z →ₗ[ℝ] Y) {z : Ω → Z} (hz : Measurable z)
    (hlaw : μ.map z = stdGaussian Z) {F : X → Y} (hF : Measurable F)
    (hF2 : MemLp (fun ω => F (A (z ω))) 2 μ) :
    err (μ := μ) A B z (fun _ => 0) - err (μ := μ) A B z F ≤ visible A B :=
  gain_le (A := A) B (isotropic_of_map hz hlaw) (gauss_ceiling A B hz hlaw hF hF2)

/-- Corollary `cor:gauss`, third claim, with `ν` added to both errors: no predictor improves on
the mean baseline by more than the fraction `V / (V + H + ν)`. -/
theorem gauss_relative_gain_le (A : Z →ₗ[ℝ] X) (B : Z →ₗ[ℝ] Y) {z : Ω → Z} (hz : Measurable z)
    (hlaw : μ.map z = stdGaussian Z) {F : X → Y} (hF : Measurable F)
    (hF2 : MemLp (fun ω => F (A (z ω))) 2 μ) {ν : ℝ} (hν : 0 ≤ ν) :
    ((err (μ := μ) A B z (fun _ => 0) + ν) - (err (μ := μ) A B z F + ν)) /
        (err (μ := μ) A B z (fun _ => 0) + ν) ≤
      visible A B / (visible A B + hs (B ∘ₗ proj (ker A)) + ν) :=
  relative_gain_le (A := A) B (isotropic_of_map hz hlaw) hν (gauss_ceiling A B hz hlaw hF hF2)

/-- Corollary `cor:gauss`, third claim with an explicit evaluation noise `ε` that has mean zero
given the readout and is uncorrelated with `B z`: the relative gain of every predictor over the
mean baseline, both measured against the noisy response `B z + ε`, is at most
`V / (V + H + ν)` with `ν = E ‖ε‖²`. -/
theorem gauss_relative_gain_noise (A : Z →ₗ[ℝ] X) (B : Z →ₗ[ℝ] Y) {z : Ω → Z}
    (hz : Measurable z) (hlaw : μ.map z = stdGaussian Z) {ε : Ω → Y} (hε : MemLp ε 2 μ)
    (hcm : ∀ i, μ[fun ω => (inner (stdOrthonormalBasis ℝ Y i) (ε ω) : ℝ) | readout A z]
      =ᵐ[μ] 0)
    (hcor : ∫ ω, (inner (B (z ω)) (ε ω) : ℝ) ∂μ = 0)
    {F : X → Y} (hF : Measurable F) (hF2 : MemLp (fun ω => F (A (z ω))) 2 μ) :
    ((∫ ω, ‖B (z ω) + ε ω - 0‖ ^ 2 ∂μ) - ∫ ω, ‖B (z ω) + ε ω - F (A (z ω))‖ ^ 2 ∂μ) /
        (∫ ω, ‖B (z ω) + ε ω - 0‖ ^ 2 ∂μ) ≤
      visible A B / (visible A B + hs (B ∘ₗ proj (ker A)) + ∫ ω, ‖ε ω‖ ^ 2 ∂μ) := by
  have hiso := isotropic_of_map hz hlaw
  have hν : 0 ≤ ∫ ω, ‖ε ω‖ ^ 2 ∂μ := integral_nonneg fun ω => by positivity
  have hF0 := eval_noise (A := A) B hz hiso hε hcm hcor (F := fun _ => (0 : Y))
    measurable_const (memLp_const 0)
  have hFF := eval_noise (A := A) B hz hiso hε hcm hcor hF hF2
  rw [hF0, hFF]
  exact gauss_relative_gain_le A B hz hlaw hF hF2 hν

end Corollary
end Ceiling.Gauss
