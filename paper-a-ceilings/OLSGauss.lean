import OLSPaperA
import GaussCeiling

/-!
# Discharging the Gaussian inputs

For independent standard Gaussian states (`Ceiling.Gauss.stdGaussian`) this module proves the
inputs `LatentInputs`, `DiagMean` and the divergence hypothesis that `OLSLatent` takes, so that
Proposition `prop:contexts` holds without probabilistic assumptions beyond the model itself
(`prop_contexts_gaussian`, `prop_contexts_gaussian_infinite`).

* `pi_stdGaussian`: independent standard Gaussian vectors form a standard Gaussian vector of the
  `L²` product;
* `map_block`, `split_of_gauss`: the training block is standard Gaussian, and its hidden parts are
  independent of its visible parts;
* `map_cols`: the columns `(⟪z_i, v_j⟫)_i` of the whitened design are independent standard
  Gaussian vectors of `ℝ^m`;
* `linIndepAE_gauss`: the whitened design has full column rank almost surely (`p ≤ m`);
* `lintegral_diag_pi`, `diagMean_gauss`, `not_integrable_resid_gauss`: by Fubini over the other
  columns and the inverse chi-square mean, `E[1 / ‖(I - P_{-j}) u_j‖²] = 1 / (m - p - 1)` for
  `m ≥ p + 2` and `= ∞` for `m ∈ {p, p + 1}`;
* `latentInputs_gauss`: all of `LatentInputs` for independent standard Gaussian states.

Final statements (only the model assumptions: independent standard Gaussian states):

* `prop_contexts_gaussian`, `prop_contexts_gaussian_infinite`, `cor_contexts_gaussian`;
* `noisy_contexts_gaussian` (readout noise of covariance `τ R Rᵀ`, `R_τ` and `p_τ`);
* `response_noise_contexts_gaussian` (response noise of variance `ν = hs S`, residual `H + ν`).
-/

namespace Ceiling.OLS
open MeasureTheory ProbabilityTheory LinearMap Ceiling.Linear Module Ceiling.Gauss
open scoped ComplexConjugate

local notation "⟪" x ", " y "⟫" => @inner ℝ _ _ x y

section PiLpMeas
set_option linter.unusedSectionVars false
variable {ι : Type*} [Fintype ι] {E : Type*}

/-- The `L²` product carries the product measurable structure. -/
instance measurableSpacePiLp [MeasurableSpace E] : MeasurableSpace (PiLp 2 fun _ : ι => E) :=
  MeasurableSpace.pi

instance borelSpacePiLp [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] : BorelSpace (PiLp 2 fun _ : ι => E) :=
  inferInstanceAs (BorelSpace (ι → E))

theorem measurable_toLp [MeasurableSpace E] :
    Measurable (WithLp.equiv 2 (ι → E)).symm := measurable_id

theorem measurable_ofLp [MeasurableSpace E] :
    Measurable (WithLp.equiv 2 (ι → E)) := measurable_id

/-- Independent standard Gaussian vectors form a standard Gaussian vector of the `L²` product. -/
theorem pi_stdGaussian (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    (Measure.pi fun _ : ι => stdGaussian E).map (WithLp.equiv 2 (ι → E)).symm =
      stdGaussian (PiLp 2 fun _ : ι => E) := by
  haveI : IsProbabilityMeasure
      ((Measure.pi fun _ : ι => stdGaussian E).map (WithLp.equiv 2 (ι → E)).symm) :=
    isProbabilityMeasure_map measurable_toLp.aemeasurable
  refine eq_stdGaussian_of_charFun fun t => ?_
  rw [charFun_apply, integral_map measurable_toLp.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))]
  have hpt : ∀ x : ι → E, Complex.exp (⟪(WithLp.equiv 2 (ι → E)).symm x, t⟫ * Complex.I) =
      ∏ i, Complex.exp (⟪x i, t i⟫ * Complex.I) := by
    intro x
    rw [PiLp.inner_apply, ← Complex.exp_sum]
    push_cast
    rw [Finset.sum_mul]
    rfl
  simp_rw [hpt]
  have hprod : ∫ x, ∏ i, Complex.exp (⟪x i, t i⟫ * Complex.I)
      ∂(Measure.pi fun _ : ι => stdGaussian E) =
      ∏ i, ∫ y, Complex.exp (⟪y, t i⟫ * Complex.I) ∂(stdGaussian E) :=
    @integral_fintype_prod_eq_prod ℂ _ ι _ (fun _ => E)
      (fun i y => Complex.exp (⟪y, t i⟫ * Complex.I)) (fun _ => ⟨stdGaussian E⟩)
      (fun _ => inferInstanceAs (SigmaFinite (stdGaussian E)))
  rw [hprod]
  have hc : ∀ i, ∫ y, Complex.exp (⟪y, t i⟫ * Complex.I) ∂(stdGaussian E) =
      Complex.exp (-((‖t i‖ ^ 2 / 2 : ℝ) : ℂ)) := fun i => by
    rw [← charFun_apply, charFun_stdGaussian]
  simp only [hc]
  rw [← Complex.exp_sum, PiLp.norm_sq_eq_of_L2]
  congr 1
  push_cast
  rw [Finset.sum_div, ← Finset.sum_neg_distrib]

end PiLpMeas

section Transport
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- Independence transported along a random variable with a given law. -/
theorem indepFun_comp_of_map [IsFiniteMeasure μ] {Y : Ω → α} (hY : Measurable Y)
    {ν : Measure α} (hlaw : μ.map Y = ν) {f : α → β} {g : α → γ} (hf : Measurable f)
    (hg : Measurable g) (h : IndepFun f g ν) :
    IndepFun (fun ω => f (Y ω)) (fun ω => g (Y ω)) μ := by
  subst hlaw
  rw [indepFun_iff_map_prod_eq_prod_map_map (f := fun ω => f (Y ω)) (g := fun ω => g (Y ω))
    (hf.comp hY).aemeasurable (hg.comp hY).aemeasurable]
  rw [indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable,
    Measure.map_map hf hY, Measure.map_map hg hY, Measure.map_map (hf.prodMk hg) hY] at h
  exact h

end Transport

section Block
set_option linter.unusedSectionVars false
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z X : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z] [AddCommGroup X] [Module ℝ X]
variable {m p : ℕ}

/-- The training states as one vector of the `L²` product `Z^m`. -/
def block (z : Fin m → Ω → Z) (ω : Ω) : PiLp 2 fun _ : Fin m => Z :=
  (WithLp.equiv 2 (Fin m → Z)).symm fun i => z i ω

theorem measurable_block {z : Fin m → Ω → Z} (hz : ∀ i, Measurable (z i)) :
    Measurable (block z) :=
  measurable_toLp.comp (measurable_pi_lambda _ hz)

/-- Independent standard Gaussian training states form a standard Gaussian block. -/
theorem map_block {z : Fin m → Ω → Z} (hz : ∀ i, Measurable (z i))
    (hlaw : ∀ i, μ.map (z i) = stdGaussian Z) (hind : iIndepFun z μ) :
    μ.map (block z) = stdGaussian (PiLp 2 fun _ : Fin m => Z) := by
  have h1 := (iIndepFun_iff_map_fun_eq_pi_map (f := z) fun i => (hz i).aemeasurable).1 hind
  simp only [hlaw] at h1
  rw [← pi_stdGaussian, ← h1, Measure.map_map measurable_toLp (measurable_pi_lambda _ hz)]
  rfl

/-- The hidden directions of the block: `P` in every coordinate. -/
def blockA (A : Z →ₗ[ℝ] X) : (PiLp 2 fun _ : Fin m => Z) →ₗ[ℝ] (Fin m → X) :=
  (LinearMap.pi fun i => A ∘ₗ LinearMap.proj i) ∘ₗ
    (WithLp.linearEquiv 2 ℝ (Fin m → Z)).toLinearMap

theorem proj_ker_blockA (A : Z →ₗ[ℝ] X) (s : PiLp 2 fun _ : Fin m => Z) :
    Ceiling.Linear.proj (ker (blockA (m := m) A)) s =
      (WithLp.equiv 2 (Fin m → Z)).symm fun i => Ceiling.Linear.proj (ker A) (s i) := by
  have hmem : (WithLp.equiv 2 (Fin m → Z)).symm (fun i => Ceiling.Linear.proj (ker A) (s i)) ∈
      ker (blockA (m := m) A) := by
    rw [mem_ker]
    funext i
    show A (Ceiling.Linear.proj (ker A) (s i)) = 0
    exact mem_ker.1 (proj_mem (ker A) (s i))
  refine Submodule.eq_orthogonalProjection_of_mem_of_inner_eq_zero hmem fun k hk => ?_
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hki : k i ∈ ker A := mem_ker.2 (congr_fun (mem_ker.1 hk) i)
  exact Submodule.inner_left_of_mem_orthogonal hki
    (Submodule.sub_orthogonalProjection_mem_orthogonal (s i))

/-- For Gaussian training states, the hidden parts are independent of the visible parts. -/
theorem split_of_gauss (A : Z →ₗ[ℝ] X) {z : Fin m → Ω → Z} (hz : ∀ i, Measurable (z i))
    (hlaw : ∀ i, μ.map (z i) = stdGaussian Z) (hind : iIndepFun z μ) :
    IndepFun (fun ω i => proj (ker A) (z i ω))
      (fun ω i => z i ω - proj (ker A) (z i ω)) μ := by
  set K := ker (blockA (m := m) A)
  have hP : Measurable (Ceiling.Linear.proj K) :=
    (Ceiling.Linear.proj K).continuous_of_finiteDimensional.measurable
  have hQ : Measurable fun s : PiLp 2 (fun _ : Fin m => Z) => s - Ceiling.Linear.proj K s :=
    measurable_id.sub hP
  have h0 := (indepFun_proj K).comp (measurable_ofLp (ι := Fin m) (E := Z))
    (measurable_ofLp (ι := Fin m) (E := Z))
  have h := indepFun_comp_of_map (measurable_block hz) (map_block hz hlaw hind)
    (measurable_ofLp.comp hP) (measurable_ofLp.comp hQ) h0
  have e1 : (fun ω => (WithLp.equiv 2 (Fin m → Z)) (Ceiling.Linear.proj K (block z ω))) =
      fun ω i => proj (ker A) (z i ω) := by
    funext ω
    rw [proj_ker_blockA]
    rfl
  have e2 : (fun ω => (WithLp.equiv 2 (Fin m → Z))
      (block z ω - Ceiling.Linear.proj K (block z ω))) =
      fun ω i => z i ω - proj (ker A) (z i ω) := by
    funext ω
    rw [proj_ker_blockA]
    rfl
  simp only [Function.comp_apply] at h
  rw [e1, e2] at h
  exact h

end Block

section Columns
set_option linter.unusedSectionVars false
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z]
variable {m p : ℕ}

/-- The columns `(⟪Z_i, v_j⟫)_i` of the whitened design of a block, as one vector. -/
def colMap (v : Fin p → Z) :
    (PiLp 2 fun _ : Fin m => Z) →ₗ[ℝ] PiLp 2 fun _ : Fin p => EuclideanSpace ℝ (Fin m) where
  toFun s := (WithLp.equiv 2 _).symm fun j => (WithLp.equiv 2 _).symm fun i => ⟪s i, v j⟫
  map_add' s s' := by
    ext j i
    simp only [PiLp.add_apply, inner_add_left]
    rfl
  map_smul' r s := by
    ext j i
    simp only [PiLp.smul_apply, real_inner_smul_left, RingHom.id_apply, smul_eq_mul]
    rfl

/-- The adjoint of `colMap`. -/
def colAdj (v : Fin p → Z) (c : PiLp 2 fun _ : Fin p => EuclideanSpace ℝ (Fin m)) :
    PiLp 2 fun _ : Fin m => Z :=
  (WithLp.equiv 2 _).symm fun i => ∑ j, c j i • v j

theorem norm_sum_smul_sq {v : Fin p → Z} (hv : Orthonormal ℝ v) (a : Fin p → ℝ) :
    ‖∑ j, a j • v j‖ ^ 2 = ∑ j, a j ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, hv.inner_right_fintype, sq]

theorem colMap_inner (v : Fin p → Z) (s : PiLp 2 fun _ : Fin m => Z)
    (c : PiLp 2 fun _ : Fin p => EuclideanSpace ℝ (Fin m)) :
    ⟪colMap v s, c⟫ = ⟪s, colAdj v c⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [colMap, colAdj, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply,
    WithLp.equiv_symm_pi_apply, inner_sum, real_inner_smul_right, RCLike.inner_apply,
    conj_trivial]
  rw [Finset.sum_comm]

theorem norm_colAdj {v : Fin p → Z} (hv : Orthonormal ℝ v)
    (c : PiLp 2 fun _ : Fin p => EuclideanSpace ℝ (Fin m)) : ‖colAdj v c‖ = ‖c‖ := by
  rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero, PiLp.norm_sq_eq_of_L2,
    PiLp.norm_sq_eq_of_L2]
  simp only [colAdj, WithLp.equiv_symm_pi_apply, norm_sum_smul_sq hv]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
  simp only [Real.norm_eq_abs, sq_abs]

/-- The columns of the whitened design of a standard Gaussian block are independent standard
Gaussian vectors. -/
theorem map_colMap {v : Fin p → Z} (hv : Orthonormal ℝ v) :
    (stdGaussian (PiLp 2 fun _ : Fin m => Z)).map (colMap v) =
      stdGaussian (PiLp 2 fun _ : Fin p => EuclideanSpace ℝ (Fin m)) :=
  map_of_inner (colMap v) (colAdj v) (colMap_inner v) (norm_colAdj hv)

/-- The matrix with the given columns. -/
def ofColsE (f : Fin p → EuclideanSpace ℝ (Fin m)) : Matrix (Fin m) (Fin p) ℝ :=
  Matrix.of fun i j => f j i

theorem col_ofColsE (f : Fin p → EuclideanSpace ℝ (Fin m)) : col (ofColsE f) = f := rfl

theorem measurable_ofColsE :
    Measurable (ofColsE : (Fin p → EuclideanSpace ℝ (Fin m)) → Matrix (Fin m) (Fin p) ℝ) :=
  measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j =>
    (measurable_pi_apply i).comp (measurable_pi_apply j)

/-- The column family of the whitened design. -/
def colFam (v : Fin p → Z) (z : Fin m → Ω → Z) (ω : Ω) : Fin p → EuclideanSpace ℝ (Fin m) :=
  fun j => (WithLp.equiv 2 _).symm fun i => ⟪z i ω, v j⟫

theorem wdesign_eq (v : Fin p → Z) (z : Fin m → Ω → Z) (ω : Ω) :
    wdesign v (fun i => z i ω) = ofColsE (colFam v z ω) := rfl

theorem colFam_eq (v : Fin p → Z) (z : Fin m → Ω → Z) :
    colFam v z = fun ω => (WithLp.equiv 2 _) (colMap v (block z ω)) := rfl

/-- For independent standard Gaussian states, the columns of the whitened design are independent
standard Gaussian vectors of `ℝ^m`. -/
theorem map_cols {v : Fin p → Z} (hv : Orthonormal ℝ v) {z : Fin m → Ω → Z}
    (hz : ∀ i, Measurable (z i)) (hlaw : ∀ i, μ.map (z i) = stdGaussian Z)
    (hind : iIndepFun z μ) :
    μ.map (colFam v z) = Measure.pi fun _ : Fin p => stdGaussian (EuclideanSpace ℝ (Fin m)) := by
  have hC : Measurable (colMap (m := m) v) := (colMap v).continuous_of_finiteDimensional.measurable
  have e : colFam v z = (⇑(WithLp.equiv 2 (Fin p → EuclideanSpace ℝ (Fin m))) ∘ ⇑(colMap v)) ∘
      block z := rfl
  rw [e, ← Measure.map_map (measurable_ofLp.comp hC) (measurable_block hz),
    map_block hz hlaw hind, ← Measure.map_map measurable_ofLp hC, map_colMap hv,
    ← pi_stdGaussian, Measure.map_map measurable_ofLp measurable_toLp]
  exact Measure.map_id

theorem measurable_colFam (v : Fin p → Z) {z : Fin m → Ω → Z} (hz : ∀ i, Measurable (z i)) :
    Measurable (colFam v z) := by
  rw [colFam_eq]
  exact measurable_ofLp.comp
    ((colMap v).continuous_of_finiteDimensional.measurable.comp (measurable_block hz))

end Columns

section Diag
set_option linter.unusedSectionVars false
variable {m : ℕ}

/-- `E[1 / ‖Q g‖²]` for an orthogonal projection `Q` of rank `r ≥ 1`: `1 / (r - 2)` for `r ≥ 3`
and `∞` for `r ≤ 2`. -/
noncomputable def invChiMean (r : ℕ) : ENNReal :=
  if 3 ≤ r then ENNReal.ofReal (1 / ((r : ℝ) - 2)) else ⊤

theorem lintegral_inv_proj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (K : Submodule ℝ E)
    (hr : 1 ≤ finrank ℝ K) :
    ∫⁻ x, ENNReal.ofReal (1 / ‖Ceiling.Linear.proj K x‖ ^ 2) ∂(stdGaussian E) =
      invChiMean (finrank ℝ K) := by
  have hmeas : Measurable fun x => 1 / ‖Ceiling.Linear.proj K x‖ ^ 2 :=
    (measurable_inv_norm_sq (F := E)).comp
      (Ceiling.Linear.proj K).continuous_of_finiteDimensional.measurable
  have hnn : 0 ≤ᵐ[stdGaussian E] fun x => 1 / ‖Ceiling.Linear.proj K x‖ ^ 2 :=
    ae_of_all _ fun x => by positivity
  unfold invChiMean
  split_ifs with h3
  · obtain ⟨hi, hv⟩ := inverse_chiSquare_proj K h3
    rw [← ofReal_integral_eq_lintegral_ofReal hi hnn, hv]
  · have hni := not_integrable_inv_norm_sq_proj K hr (by omega)
    by_contra hne
    apply hni
    refine ⟨hmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn]
    exact lt_top_iff_ne_top.2 hne

/-- Fubini over the other columns: for independent standard Gaussian columns,
`E[((Xᵀ X)⁻¹)_{jj}] = E[1 / ‖Q g‖²]` with `Q` of rank `m - (p - 1)`. -/
theorem lintegral_diag_pi {p' : ℕ} (hpm : p' + 1 ≤ m) (j : Fin (p' + 1)) :
    ∫⁻ f, ENNReal.ofReal ((gram (ofColsE f))⁻¹ j j)
      ∂(Measure.pi fun _ : Fin (p' + 1) => stdGaussian (EuclideanSpace ℝ (Fin m))) =
      invChiMean (m - p') := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin m))
  set κ' := Measure.pi fun _ : Fin p' => γ
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (p' + 1) => EuclideanSpace ℝ (Fin m)) j
  have hmp : MeasurePreserving e (Measure.pi fun _ => γ) (γ.prod κ') :=
    measurePreserving_piFinSuccAbove (fun _ => γ) j
  have hmp' := MeasurePreserving.symm e hmp
  set G : (Fin (p' + 1) → EuclideanSpace ℝ (Fin m)) → ENNReal :=
    fun f => ENNReal.ofReal ((gram (ofColsE f))⁻¹ j j)
  have hG : Measurable G :=
    ENNReal.measurable_ofReal.comp ((measurable_inv_gram j j).comp measurable_ofColsE)
  have hej : ∀ x o, e.symm (x, o) j = x := fun x o => by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  have heo : ∀ x o k, e.symm (x, o) (j.succAbove k) = o k := fun x o k => by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]
  rw [← hmp'.lintegral_comp hG,
    lintegral_prod_symm (fun q => G (e.symm q)) (hG.comp e.symm.measurable).aemeasurable]
  have hli : MeasurableSet {f : Fin (p' + 1) → EuclideanSpace ℝ (Fin m) | LinearIndependent ℝ f} :=
    isOpen_setOf_linearIndependent.measurableSet
  have hae : ∀ᵐ o ∂κ', ∫⁻ x, G (e.symm (x, o)) ∂γ = invChiMean (m - p') := by
    have h1 : ∀ᵐ o ∂κ', LinearIndependent ℝ o :=
      ae_linearIndependent (by rw [finrank_euclideanSpace_fin]; omega)
    have h2 : ∀ᵐ o ∂κ', ∀ᵐ x ∂γ, LinearIndependent ℝ (e.symm (x, o)) := by
      have hfull : ∀ᵐ f ∂(Measure.pi fun _ : Fin (p' + 1) => γ), LinearIndependent ℝ f :=
        ae_linearIndependent (by rw [finrank_euclideanSpace_fin]; omega)
      have hq : ∀ᵐ q ∂(γ.prod κ'), LinearIndependent ℝ (e.symm q) :=
        hmp'.quasiMeasurePreserving.ae hfull
      have hS : MeasurableSet {q : EuclideanSpace ℝ (Fin m) × (Fin p' → EuclideanSpace ℝ (Fin m)) |
          LinearIndependent ℝ (e.symm (q.1, q.2))} := by
        simp only [Prod.mk.eta]
        exact e.symm.measurable hli
      exact (Measure.ae_ae_comm hS).1 (Measure.ae_ae_of_ae_prod hq)
    filter_upwards [h1, h2] with o ho hxo
    set K := (Submodule.span ℝ (Set.range o))ᗮ
    have hK : finrank ℝ K = m - p' := by
      have ha : finrank ℝ (Submodule.span ℝ (Set.range o)) = p' := by
        rw [finrank_span_eq_card ho, Fintype.card_fin]
      have hb : finrank ℝ (Submodule.span ℝ (Set.range o)) + finrank ℝ K = m := by
        rw [Submodule.finrank_add_finrank_orthogonal, finrank_euclideanSpace_fin]
      omega
    rw [← hK, ← lintegral_inv_proj K (by omega)]
    apply lintegral_congr_ae
    filter_upwards [hxo] with x hx
    have hrange : Set.range
        (fun k : {k : Fin (p' + 1) // k ≠ j} => col (ofColsE (e.symm (x, o))) k) =
        Set.range o := by
      ext y
      constructor
      · rintro ⟨⟨k, hk⟩, rfl⟩
        obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hk
        exact ⟨k', (heo x o k').symm⟩
      · rintro ⟨k', rfl⟩
        exact ⟨⟨j.succAbove k', Fin.succAbove_ne j k'⟩, heo x o k'⟩
    have hres : resid (ofColsE (e.symm (x, o))) j = Ceiling.Linear.proj K x := by
      have hc : col (ofColsE (e.symm (x, o))) j = x := hej x o
      rw [resid, others, hrange, hc]
      exact (Submodule.orthogonalProjection_orthogonal_val x).symm
    show ENNReal.ofReal ((gram (ofColsE (e.symm (x, o))))⁻¹ j j) = _
    rw [inv_gram_diag (ofColsE (e.symm (x, o))) hx j, hres]
  haveI hγ : IsProbabilityMeasure γ := isProbabilityMeasure_stdGaussian
  haveI : IsProbabilityMeasure κ' := Measure.pi.instIsProbabilityMeasure (fun _ : Fin p' => γ)
  rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]

end Diag

section GaussInputs
set_option linter.unusedSectionVars false
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z X Y : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z] [AddCommGroup X] [Module ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
variable {m p : ℕ}

/-- For independent standard Gaussian states, the whitened design has full column rank almost
surely when `p ≤ m`. -/
theorem linIndepAE_gauss {v : Fin p → Z} (hv : Orthonormal ℝ v) {z : Fin m → Ω → Z}
    (hz : ∀ i, Measurable (z i)) (hlaw : ∀ i, μ.map (z i) = stdGaussian Z)
    (hind : iIndepFun z μ) (hpm : p ≤ m) :
    LinIndepAE μ fun ω => wdesign v fun i => z i ω := by
  have hli : MeasurableSet {f : Fin p → EuclideanSpace ℝ (Fin m) | LinearIndependent ℝ f} :=
    isOpen_setOf_linearIndependent.measurableSet
  have h := ae_linearIndependent (E := EuclideanSpace ℝ (Fin m)) (p := p)
    (by rw [finrank_euclideanSpace_fin]; exact hpm)
  rw [← map_cols hv hz hlaw hind] at h
  exact (ae_map_iff (measurable_colFam v hz).aemeasurable hli).1 h

/-- `E[1 / ‖(I - P_{-j}) u_j‖²] = invChiMean (m - p + 1)` for the whitened design. -/
theorem lintegral_resid_gauss {v : Fin p → Z} (hv : Orthonormal ℝ v) {z : Fin m → Ω → Z}
    (hz : ∀ i, Measurable (z i)) (hlaw : ∀ i, μ.map (z i) = stdGaussian Z)
    (hind : iIndepFun z μ) (hpm : p ≤ m) (j : Fin p) :
    ∫⁻ ω, ENNReal.ofReal (1 / ‖resid (wdesign v fun i => z i ω) j‖ ^ 2) ∂μ =
      invChiMean (m - p + 1) := by
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by have := j.2; omega⟩
  have hfull := linIndepAE_gauss hv hz hlaw hind hpm
  have hae : (fun ω => ENNReal.ofReal (1 / ‖resid (wdesign v fun i => z i ω) j‖ ^ 2)) =ᵐ[μ]
      fun ω => ENNReal.ofReal ((gram (ofColsE (colFam v z ω)))⁻¹ j j) := by
    filter_upwards [hfull] with ω hω
    rw [inv_gram_diag (ofColsE (colFam v z ω)) hω j]
    rfl
  rw [lintegral_congr_ae hae]
  have hG : Measurable fun f : Fin (p' + 1) → EuclideanSpace ℝ (Fin m) =>
      ENNReal.ofReal ((gram (ofColsE f))⁻¹ j j) :=
    ENNReal.measurable_ofReal.comp ((measurable_inv_gram j j).comp measurable_ofColsE)
  rw [← lintegral_map hG (measurable_colFam v hz), map_cols hv hz hlaw hind,
    lintegral_diag_pi hpm j]
  congr 1
  omega

theorem aestronglyMeasurable_resid {v : Fin p → Z} (hv : Orthonormal ℝ v)
    {z : Fin m → Ω → Z} (hz : ∀ i, Measurable (z i)) (hlaw : ∀ i, μ.map (z i) = stdGaussian Z)
    (hind : iIndepFun z μ) (hpm : p ≤ m) (j : Fin p) :
    AEStronglyMeasurable (fun ω => 1 / ‖resid (wdesign v fun i => z i ω) j‖ ^ 2) μ := by
  have hfull := linIndepAE_gauss hv hz hlaw hind hpm
  refine (((measurable_inv_gram j j).comp
    (measurable_ofColsE.comp (measurable_colFam v hz))).aestronglyMeasurable).congr ?_
  filter_upwards [hfull] with ω hω
  simp only [Function.comp_apply]
  exact inv_gram_diag (ofColsE (colFam v z ω)) hω j

/-- Discharge of `DiagMean`: `E[1 / ‖(I - P_{-j}) u_j‖²] = 1 / (m - p - 1)` for `m ≥ p + 2`. -/
theorem diagMean_gauss {v : Fin p → Z} (hv : Orthonormal ℝ v) {z : Fin m → Ω → Z}
    (hz : ∀ i, Measurable (z i)) (hlaw : ∀ i, μ.map (z i) = stdGaussian Z)
    (hind : iIndepFun z μ) (hmp : p + 2 ≤ m) :
    DiagMean μ fun ω => wdesign v fun i => z i ω := by
  intro j
  have hl := lintegral_resid_gauss hv hz hlaw hind (by omega) j
  have h3 : 3 ≤ m - p + 1 := by omega
  have hcast : (((m - p + 1 : ℕ) : ℝ) - 2) = (m : ℝ) - p - 1 := by
    rw [Nat.cast_add, Nat.cast_sub (by omega)]
    push_cast
    ring
  simp only [invChiMean, h3, if_true, hcast] at hl
  have hnn : 0 ≤ᵐ[μ] fun ω => 1 / ‖resid (wdesign v fun i => z i ω) j‖ ^ 2 :=
    ae_of_all _ fun ω => by positivity
  have hmeas := aestronglyMeasurable_resid hv hz hlaw hind (by omega) j
  refine ⟨⟨hmeas, ?_⟩, ?_⟩
  · rw [hasFiniteIntegral_iff_ofReal hnn, hl]
    exact ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas, hl, ENNReal.toReal_ofReal]
    have : (0 : ℝ) < (m : ℝ) - p - 1 := denom_pos hmp
    positivity

/-- For `m ∈ {p, p + 1}`, `1 / ‖(I - P_{-j}) u_j‖²` is not integrable. -/
theorem not_integrable_resid_gauss {v : Fin p → Z} (hv : Orthonormal ℝ v)
    {z : Fin m → Ω → Z} (hz : ∀ i, Measurable (z i)) (hlaw : ∀ i, μ.map (z i) = stdGaussian Z)
    (hind : iIndepFun z μ) (hm1 : p ≤ m) (hm2 : m ≤ p + 1) (j : Fin p) :
    ¬ Integrable (fun ω => 1 / ‖resid (wdesign v fun i => z i ω) j‖ ^ 2) μ := by
  have hl := lintegral_resid_gauss hv hz hlaw hind hm1 j
  have h3 : ¬ 3 ≤ m - p + 1 := by omega
  simp only [invChiMean, h3, if_false] at hl
  intro hi
  have hnn : 0 ≤ᵐ[μ] fun ω => 1 / ‖resid (wdesign v fun i => z i ω) j‖ ^ 2 :=
    ae_of_all _ fun ω => by positivity
  have := (hasFiniteIntegral_iff_ofReal hnn).1 hi.2
  rw [hl] at this
  exact lt_irrefl _ this

/-- Discharge of `LatentInputs` for independent standard Gaussian states. -/
theorem latentInputs_gauss (A : Z →ₗ[ℝ] X) {v : Fin p → Z} (hv : Orthonormal ℝ v)
    {z : Fin m → Ω → Z} {z₀ : Ω → Z} (hz : ∀ i, Measurable (z i)) (hz₀ : Measurable z₀)
    (hlaw : ∀ i, μ.map (z i) = stdGaussian Z) (hlaw₀ : μ.map z₀ = stdGaussian Z)
    (hind : iIndepFun z μ) (htest : IndepFun (fun ω i => z i ω) z₀ μ) (hpm : p ≤ m) :
    LatentInputs μ A v z z₀ where
  meas := hz
  meas₀ := hz₀
  iso := fun i => isotropic_of_map (hz i) (hlaw i)
  iso₀ := isotropic_of_map hz₀ hlaw₀
  mean := fun i a => by
    rw [← integral_map (f := fun x : Z => ⟪x, a⟫) (hz i).aemeasurable
      (measurable_inner_const a).aestronglyMeasurable, hlaw i]
    exact integral_odd fun x => by rw [inner_neg_left]
  indep := fun _ _ hik => hind.indepFun hik
  test := htest
  split := split_of_gauss A hz hlaw hind
  full := linIndepAE_gauss hv hz hlaw hind hpm

/-- An orthonormal basis of `(ker A)ᗮ` indexed by `Fin (rank A)`. -/
theorem exists_onb (A : Z →ₗ[ℝ] X) (hp : p = finrank ℝ (range A)) :
    ∃ v : Fin p → Z, Orthonormal ℝ v ∧ Submodule.span ℝ (Set.range v) = (ker A)ᗮ := by
  have hK : finrank ℝ (ker A)ᗮ = p := by
    have h1 := Submodule.finrank_add_finrank_orthogonal (ker A)
    have h2 := A.finrank_range_add_finrank_ker
    omega
  set K := (ker A)ᗮ
  let b := (stdOrthonormalBasis ℝ K).reindex (finCongr hK)
  refine ⟨fun j => (b j : Z), b.orthonormal.comp_linearIsometry K.subtypeₗᵢ, ?_⟩
  have e : (fun j => (b j : Z)) = K.subtype ∘ b := rfl
  rw [e, Set.range_comp, Submodule.span_image, ← b.coe_toBasis, b.toBasis.span_eq,
    Submodule.map_subtype_top]

end GaussInputs

section PaperAGauss
set_option linter.unusedSectionVars false
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z X Y : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z] [AddCommGroup X] [Module ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
variable {m p : ℕ}

/-- **Proposition `prop:contexts`, Gaussian, finite case.** Training states `z_1, …, z_m` and a
new state `z₀`, independent and standard Gaussian. `F̂_m` is the ordinary least squares
predictor fitted on the `m` training contexts with exact readouts `A z_i`, the readout being
restricted to its range by coordinates `c` (`ker (c ∘ A) = ker A`, `p = rank A`). For
`m ≥ p + 2`, `E ‖B z₀ - F̂_m(A z₀)‖² = H (m - 1) / (m - p - 1)` with `H = floor A B`. -/
theorem prop_contexts_gaussian (A : Z →ₗ[ℝ] X) (B : Z →ₗ[ℝ] Y) (c : X →ₗ[ℝ] (Fin p → ℝ))
    (hp : p = finrank ℝ (range A)) (hc : ker (c ∘ₗ A) = ker A)
    {z : Fin m → Ω → Z} {z₀ : Ω → Z} (hz : ∀ i, Measurable (z i)) (hz₀ : Measurable z₀)
    (hlaw : ∀ i, μ.map (z i) = stdGaussian Z) (hlaw₀ : μ.map z₀ = stdGaussian Z)
    (hind : iIndepFun z μ) (htest : IndepFun (fun ω i => z i ω) z₀ μ) (hmp : p + 2 ≤ m) :
    Integrable (fun ω => ‖B (z₀ ω) - olsPredict (rdesign c fun i => A (z i ω))
      (fun i => B (z i ω)) (c (A (z₀ ω)))‖ ^ 2) μ ∧
    ∫ ω, ‖B (z₀ ω) - olsPredict (rdesign c fun i => A (z i ω))
      (fun i => B (z i ω)) (c (A (z₀ ω)))‖ ^ 2 ∂μ =
      floor A B * (((m : ℝ) - 1) / ((m : ℝ) - p - 1)) := by
  obtain ⟨v, hv, hspan⟩ := exists_onb A hp
  exact latent_risk A B hv hspan c hc
    (latentInputs_gauss A hv hz hz₀ hlaw hlaw₀ hind htest (by omega))
    (diagMean_gauss hv hz hlaw hind hmp) hmp

/-- **Proposition `prop:contexts`, Gaussian, divergence.** For `m ∈ {p, p + 1}`, `p ≥ 1` and
`H > 0`, the expected error of least squares is infinite. -/
theorem prop_contexts_gaussian_infinite (A : Z →ₗ[ℝ] X) (B : Z →ₗ[ℝ] Y)
    (c : X →ₗ[ℝ] (Fin p → ℝ)) (hp : p = finrank ℝ (range A)) (hc : ker (c ∘ₗ A) = ker A)
    {z : Fin m → Ω → Z} {z₀ : Ω → Z} (hz : ∀ i, Measurable (z i)) (hz₀ : Measurable z₀)
    (hlaw : ∀ i, μ.map (z i) = stdGaussian Z) (hlaw₀ : μ.map z₀ = stdGaussian Z)
    (hind : iIndepFun z μ) (htest : IndepFun (fun ω i => z i ω) z₀ μ)
    (hp0 : 0 < p) (hm1 : p ≤ m) (hm2 : m ≤ p + 1) (hH : 0 < floor A B) :
    ∫⁻ ω, ENNReal.ofReal (‖B (z₀ ω) - olsPredict (rdesign c fun i => A (z i ω))
      (fun i => B (z i ω)) (c (A (z₀ ω)))‖ ^ 2) ∂μ = ⊤ := by
  obtain ⟨v, hv, hspan⟩ := exists_onb A hp
  exact latent_infinite A B hv hspan c hc
    (latentInputs_gauss A hv hz hz₀ hlaw hlaw₀ hind htest hm1) hH
    (j := ⟨0, hp0⟩) (not_integrable_resid_gauss hv hz hlaw hind hm1 hm2 ⟨0, hp0⟩)

/-- **Corollary `cor:contexts`, Gaussian.** The mean baseline has error `H + V`, and least
squares beats it exactly when `m > 1 + p (1 + H / V)`. -/
theorem cor_contexts_gaussian (A : Z →ₗ[ℝ] X) (B : Z →ₗ[ℝ] Y) (c : X →ₗ[ℝ] (Fin p → ℝ))
    (hp : p = finrank ℝ (range A)) (hc : ker (c ∘ₗ A) = ker A)
    {z : Fin m → Ω → Z} {z₀ : Ω → Z} (hz : ∀ i, Measurable (z i)) (hz₀ : Measurable z₀)
    (hlaw : ∀ i, μ.map (z i) = stdGaussian Z) (hlaw₀ : μ.map z₀ = stdGaussian Z)
    (hind : iIndepFun z μ) (htest : IndepFun (fun ω i => z i ω) z₀ μ) (hmp : p + 2 ≤ m)
    (hV : 0 < visible A B) :
    ∫ ω, ‖B (z₀ ω)‖ ^ 2 ∂μ = floor A B + visible A B ∧
    (∫ ω, ‖B (z₀ ω) - olsPredict (rdesign c fun i => A (z i ω))
      (fun i => B (z i ω)) (c (A (z₀ ω)))‖ ^ 2 ∂μ < ∫ ω, ‖B (z₀ ω)‖ ^ 2 ∂μ ↔
      1 + p * (1 + floor A B / visible A B) < m) := by
  obtain ⟨v, hv, hspan⟩ := exists_onb A hp
  exact cor_contexts A B hv hspan c hc
    (latentInputs_gauss A hv hz hz₀ hlaw hlaw₀ hind htest (by omega))
    (diagMean_gauss hv hz hlaw hind hmp) hmp hV

end PaperAGauss

section AugMeas
set_option linter.unusedSectionVars false
variable {Z X : Type*}

/-- The `L²` product of two spaces carries the product measurable structure. -/
instance measurableSpaceAug [MeasurableSpace Z] [MeasurableSpace X] :
    MeasurableSpace (WithLp 2 (Z × X)) :=
  Prod.instMeasurableSpace

instance borelSpaceAug [NormedAddCommGroup Z] [NormedAddCommGroup X] [MeasurableSpace Z]
    [MeasurableSpace X] [BorelSpace Z] [BorelSpace X] [SecondCountableTopology Z]
    [SecondCountableTopology X] : BorelSpace (WithLp 2 (Z × X)) :=
  inferInstanceAs (BorelSpace (Z × X))

theorem measurable_toLp2 [MeasurableSpace Z] [MeasurableSpace X] :
    Measurable (WithLp.equiv 2 (Z × X)).symm := measurable_id

/-- Independent standard Gaussian vectors `z` and `g` form a standard Gaussian vector `(z, g)`
of the `L²` product. -/
theorem prod_stdGaussian (Z X : Type*) [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    [FiniteDimensional ℝ Z] [MeasurableSpace Z] [BorelSpace Z] [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] :
    ((stdGaussian Z).prod (stdGaussian X)).map (WithLp.equiv 2 (Z × X)).symm =
      stdGaussian (WithLp 2 (Z × X)) := by
  haveI : IsProbabilityMeasure
      (((stdGaussian Z).prod (stdGaussian X)).map (WithLp.equiv 2 (Z × X)).symm) :=
    isProbabilityMeasure_map measurable_toLp2.aemeasurable
  refine eq_stdGaussian_of_charFun fun t => ?_
  rw [charFun_apply, integral_map measurable_toLp2.aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop))]
  have hpt : ∀ q : Z × X, Complex.exp (⟪(WithLp.equiv 2 (Z × X)).symm q, t⟫ * Complex.I) =
      Complex.exp (⟪q.1, t.1⟫ * Complex.I) * Complex.exp (⟪q.2, t.2⟫ * Complex.I) := by
    intro q
    rw [← Complex.exp_add, WithLp.prod_inner_apply, WithLp.equiv_symm_fst,
      WithLp.equiv_symm_snd]
    push_cast
    congr 1
    ring
  simp_rw [hpt]
  rw [integral_prod_mul (fun x : Z => Complex.exp (⟪x, t.1⟫ * Complex.I))
    (fun y : X => Complex.exp (⟪y, t.2⟫ * Complex.I)), ← charFun_apply, ← charFun_apply,
    charFun_stdGaussian, charFun_stdGaussian, ← Complex.exp_add, WithLp.prod_norm_sq_eq_of_L2]
  congr 1
  push_cast
  ring

end AugMeas

section PaperAGaussNoise
set_option linter.unusedSectionVars false
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {Z X Y : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
  [MeasurableSpace Z] [BorelSpace Z]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
variable {m p : ℕ}

/-- Pairs of independent standard Gaussian vectors, independent across contexts, give
independent standard Gaussian augmented states. -/
theorem aug_inputs {z : Fin m → Ω → Z} {g : Fin m → Ω → X} {z₀ : Ω → Z} {g₀ : Ω → X}
    (hz : ∀ i, Measurable (z i)) (hg : ∀ i, Measurable (g i)) (hz₀ : Measurable z₀)
    (hg₀ : Measurable g₀)
    (hlaw : ∀ i, μ.map (fun ω => (z i ω, g i ω)) = (stdGaussian Z).prod (stdGaussian X))
    (hlaw₀ : μ.map (fun ω => (z₀ ω, g₀ ω)) = (stdGaussian Z).prod (stdGaussian X))
    (hind : iIndepFun (fun i ω => (z i ω, g i ω)) μ)
    (htest : IndepFun (fun ω i => (z i ω, g i ω)) (fun ω => (z₀ ω, g₀ ω)) μ) :
    (∀ i, Measurable fun ω => augMk (z i ω) (g i ω)) ∧
    Measurable (fun ω => augMk (z₀ ω) (g₀ ω)) ∧
    (∀ i, μ.map (fun ω => augMk (z i ω) (g i ω)) = stdGaussian (Aug Z X)) ∧
    μ.map (fun ω => augMk (z₀ ω) (g₀ ω)) = stdGaussian (Aug Z X) ∧
    iIndepFun (fun i ω => augMk (z i ω) (g i ω)) μ ∧
    IndepFun (fun ω i => augMk (z i ω) (g i ω)) (fun ω => augMk (z₀ ω) (g₀ ω)) μ := by
  have hpm : ∀ i, Measurable fun ω => (z i ω, g i ω) := fun i => (hz i).prodMk (hg i)
  have hpm₀ : Measurable fun ω => (z₀ ω, g₀ ω) := hz₀.prodMk hg₀
  refine ⟨fun i => measurable_toLp2.comp (hpm i), measurable_toLp2.comp hpm₀, fun i => ?_, ?_,
    hind.comp (fun _ => (WithLp.equiv 2 (Z × X)).symm) (fun _ => measurable_toLp2), ?_⟩
  · rw [← prod_stdGaussian, ← hlaw i, Measure.map_map measurable_toLp2 (hpm i)]
    rfl
  · rw [← prod_stdGaussian, ← hlaw₀, Measure.map_map measurable_toLp2 hpm₀]
    rfl
  · exact htest.comp (measurable_pi_lambda _ fun i => measurable_toLp2.comp (measurable_pi_apply i))
      measurable_toLp2

/-- **Noisy readout, Gaussian.** The readout `x_i = A z_i + √τ R g_i` carries Gaussian noise of
covariance `τ R Rᵀ`, independent of the state. Least squares on the noisy readout restricted to
its range has expected error `R_τ (m - 1) / (m - p_τ - 1)`, where
`R_τ = floor (noisyA A τ R) (augB B)` is the optimal linear error `min_F grisk A B τ R F` of
Theorem `aniso` and `p_τ = rank (A Aᵀ + τ R Rᵀ)`. -/
theorem noisy_contexts_gaussian (A : Z →ₗ[ℝ] X) (B : Z →ₗ[ℝ] Y) {τ : ℝ} (hτ : 0 ≤ τ)
    (R : X →ₗ[ℝ] X) (c : X →ₗ[ℝ] (Fin p → ℝ))
    (hp : p = finrank ℝ (range (A ∘ₗ adjoint A + τ • (R ∘ₗ adjoint R))))
    (hc : ker (c ∘ₗ noisyA A τ R) = ker (noisyA A τ R))
    {z : Fin m → Ω → Z} {g : Fin m → Ω → X} {z₀ : Ω → Z} {g₀ : Ω → X}
    (hz : ∀ i, Measurable (z i)) (hg : ∀ i, Measurable (g i)) (hz₀ : Measurable z₀)
    (hg₀ : Measurable g₀)
    (hlaw : ∀ i, μ.map (fun ω => (z i ω, g i ω)) = (stdGaussian Z).prod (stdGaussian X))
    (hlaw₀ : μ.map (fun ω => (z₀ ω, g₀ ω)) = (stdGaussian Z).prod (stdGaussian X))
    (hind : iIndepFun (fun i ω => (z i ω, g i ω)) μ)
    (htest : IndepFun (fun ω i => (z i ω, g i ω)) (fun ω => (z₀ ω, g₀ ω)) μ)
    (hmp : p + 2 ≤ m) :
    IsLeast (Set.range (Aniso.grisk A B τ R)) (floor (noisyA A τ R) (augB B)) ∧
    Integrable (fun ω => ‖B (z₀ ω) - olsPredict
      (rdesign c fun i => A (z i ω) + Real.sqrt τ • R (g i ω))
      (fun i => B (z i ω)) (c (A (z₀ ω) + Real.sqrt τ • R (g₀ ω)))‖ ^ 2) μ ∧
    ∫ ω, ‖B (z₀ ω) - olsPredict (rdesign c fun i => A (z i ω) + Real.sqrt τ • R (g i ω))
      (fun i => B (z i ω)) (c (A (z₀ ω) + Real.sqrt τ • R (g₀ ω)))‖ ^ 2 ∂μ =
      floor (noisyA A τ R) (augB B) * (((m : ℝ) - 1) / ((m : ℝ) - p - 1)) := by
  obtain ⟨hs, hs₀, hl, hl₀, hi, ht⟩ := aug_inputs hz hg hz₀ hg₀ hlaw hlaw₀ hind htest
  have hp' : p = finrank ℝ (range (noisyA A τ R)) := by rw [rank_noisyA A hτ R]; exact hp
  obtain ⟨v, hv, hspan⟩ := exists_onb (noisyA A τ R) hp'
  have h := noisy_contexts A B hτ R hv hspan c hc
    (latentInputs_gauss (noisyA A τ R) hv hs hs₀ hl hl₀ hi ht (by omega))
    (diagMean_gauss hv hs hl hi hmp) hmp
  exact h.2

/-- **Response noise, Gaussian.** Training and test responses `B z + S ζ` carry Gaussian noise
of total variance `ν = hs S = E ‖S ζ₀‖²`, independent of the state. Least squares has expected
error `(H + ν) (m - 1) / (m - p - 1)`. -/
theorem response_noise_contexts_gaussian {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] [MeasurableSpace W] [BorelSpace W]
    (A : Z →ₗ[ℝ] X) (B : Z →ₗ[ℝ] Y) (S : W →ₗ[ℝ] Y) (c : X →ₗ[ℝ] (Fin p → ℝ))
    (hp : p = finrank ℝ (range A)) (hc : ker (c ∘ₗ A) = ker A)
    {z : Fin m → Ω → Z} {ζ : Fin m → Ω → W} {z₀ : Ω → Z} {ζ₀ : Ω → W}
    (hz : ∀ i, Measurable (z i)) (hζ : ∀ i, Measurable (ζ i)) (hz₀ : Measurable z₀)
    (hζ₀ : Measurable ζ₀)
    (hlaw : ∀ i, μ.map (fun ω => (z i ω, ζ i ω)) = (stdGaussian Z).prod (stdGaussian W))
    (hlaw₀ : μ.map (fun ω => (z₀ ω, ζ₀ ω)) = (stdGaussian Z).prod (stdGaussian W))
    (hind : iIndepFun (fun i ω => (z i ω, ζ i ω)) μ)
    (htest : IndepFun (fun ω i => (z i ω, ζ i ω)) (fun ω => (z₀ ω, ζ₀ ω)) μ)
    (hmp : p + 2 ≤ m) :
    ∫ ω, ‖S (ζ₀ ω)‖ ^ 2 ∂μ = hs S ∧
    Integrable (fun ω => ‖(B (z₀ ω) + S (ζ₀ ω)) - olsPredict (rdesign c fun i => A (z i ω))
      (fun i => B (z i ω) + S (ζ i ω)) (c (A (z₀ ω)))‖ ^ 2) μ ∧
    ∫ ω, ‖(B (z₀ ω) + S (ζ₀ ω)) - olsPredict (rdesign c fun i => A (z i ω))
      (fun i => B (z i ω) + S (ζ i ω)) (c (A (z₀ ω)))‖ ^ 2 ∂μ =
      (floor A B + hs S) * (((m : ℝ) - 1) / ((m : ℝ) - p - 1)) := by
  obtain ⟨hs, hs₀, hl, hl₀, hi, ht⟩ := aug_inputs hz hζ hz₀ hζ₀ hlaw hlaw₀ hind htest
  have hp' : p = finrank ℝ (range (respA (W := W) A)) := by rw [range_respA]; exact hp
  obtain ⟨v, hv, hspan⟩ := exists_onb (respA (W := W) A) hp'
  have h := response_noise_contexts A B S hv hspan c hc
    (latentInputs_gauss (respA A) hv hs hs₀ hl hl₀ hi ht (by omega))
    (diagMean_gauss hv hs hl hi hmp) hmp
  exact h.2

end PaperAGaussNoise

end Ceiling.OLS
