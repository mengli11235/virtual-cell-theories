import OLS
import Mathlib.Probability.Integration
import Mathlib.Probability.IdentDistrib
import Mathlib.Topology.Instances.Matrix

/-!
# The mean of the inverse Gram matrix from two Gaussian inputs

For a random design `X : Ω → Matrix (Fin m) (Fin p) ℝ` (matrices carry the entrywise
measurable structure `instMeasurableSpaceMatrix`), we derive `E[(Xᵀ X)⁻¹] = I / (m - p - 1)`
entrywise from three inputs that the Gaussian development supplies:

* `LinIndepAE`: the columns are linearly independent almost surely;
* `FlipInvariant`: the law of `X` is invariant under negating any one column
  (`flipInvariant_of_indep` derives this from independent columns with sign-symmetric laws);
* `DiagMean`: `E[1 / ‖(I - P_{-j}) x_j‖²] = 1 / (m - p - 1)` with integrability, where `P_{-j}`
  is the orthogonal projection onto the span of the other columns.

Main results:

* `inv_gram_diag_ae`: `((Xᵀ X)⁻¹)_{jj} = 1 / ‖(I - P_{-j}) x_j‖²` almost surely;
* `integrable_diag_iff`, `diag_not_integrable`, `lintegral_diag_eq_top`: the diagonal entry is
  integrable exactly when `1 / ‖(I - P_{-j}) x_j‖²` is, and otherwise its expectation is `∞`;
* `integral_off_diag`: by the sign flip, off-diagonal entries have mean zero;
* `inv_gram_mean`: `E[((Xᵀ X)⁻¹)_{jk}] = δ_{jk} / (m - p - 1)` with integrability;
* `trace_mean`: `E[tr (Xᵀ X)⁻¹] = p / (m - p - 1)`.
-/

namespace Ceiling.OLS
open MeasureTheory ProbabilityTheory Matrix

variable {m p : ℕ}

section Measurability

/-- Real matrices carry the product (entrywise) measurable structure. -/
instance instMeasurableSpaceMatrix {ι κ : Type*} : MeasurableSpace (Matrix ι κ ℝ) :=
  MeasurableSpace.pi

instance instBorelSpaceMatrix : BorelSpace (Matrix (Fin m) (Fin p) ℝ) :=
  inferInstanceAs (BorelSpace (Fin m → Fin p → ℝ))

theorem continuous_gram : Continuous fun M : Matrix (Fin m) (Fin p) ℝ => gram M :=
  continuous_id.matrix_transpose.matrix_mul continuous_id

theorem measurable_entry (i : Fin m) (k : Fin p) :
    Measurable fun M : Matrix (Fin m) (Fin p) ℝ => M i k :=
  (continuous_id.matrix_elem i k).measurable

theorem measurable_inv_gram (j k : Fin p) :
    Measurable fun M : Matrix (Fin m) (Fin p) ℝ => (gram M)⁻¹ j k := by
  have e : (fun M : Matrix (Fin m) (Fin p) ℝ => (gram M)⁻¹ j k) =
      fun M => ((gram M).det)⁻¹ * (gram M).adjugate j k := by
    funext M
    rw [inv_def, smul_apply, Ring.inverse_eq_inv', smul_eq_mul]
  rw [e]
  exact (continuous_gram.matrix_det.measurable.inv).mul
    (continuous_gram.matrix_adjugate.matrix_elem j k).measurable

theorem hatK_apply (M : Matrix (Fin m) (Fin p) ℝ) (j : Fin p) (i : Fin m) :
    hatK M j i = ∑ k, (gram M)⁻¹ j k * M i k := by
  rw [hatK, mul_apply]
  rfl

theorem measurable_hatK (j : Fin p) (i : Fin m) :
    Measurable fun M : Matrix (Fin m) (Fin p) ℝ => hatK M j i := by
  simp_rw [hatK_apply]
  exact Finset.measurable_sum _ fun k _ => (measurable_inv_gram j k).mul (measurable_entry i k)

end Measurability

section Mean
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → Matrix (Fin m) (Fin p) ℝ}

/-- Gaussian input: the columns of the design are linearly independent almost surely. -/
def LinIndepAE (μ : Measure Ω) (X : Ω → Matrix (Fin m) (Fin p) ℝ) : Prop :=
  ∀ᵐ ω ∂μ, LinearIndependent ℝ (col (X ω))

/-- Gaussian input: negating any one column does not change the law of the design. -/
def FlipInvariant (μ : Measure Ω) (X : Ω → Matrix (Fin m) (Fin p) ℝ) : Prop :=
  ∀ j, IdentDistrib (fun ω => flipCol (X ω) j) X μ μ

/-- Gaussian input: `E[1 / ‖(I - P_{-j}) x_j‖²] = 1 / (m - p - 1)` with integrability. -/
def DiagMean (μ : Measure Ω) (X : Ω → Matrix (Fin m) (Fin p) ℝ) : Prop :=
  ∀ j, Integrable (fun ω => 1 / ‖resid (X ω) j‖ ^ 2) μ ∧
    ∫ ω, 1 / ‖resid (X ω) j‖ ^ 2 ∂μ = 1 / ((m : ℝ) - p - 1)

theorem isUnit_ae (h : LinIndepAE μ X) : ∀ᵐ ω ∂μ, IsUnit (gram (X ω)).det := by
  filter_upwards [h] with ω hω
  exact (isUnit_gram_iff (X ω)).2 hω

/-- The diagonal of the inverse Gram matrix is `1 / ‖(I - P_{-j}) x_j‖²` almost surely. -/
theorem inv_gram_diag_ae (h : LinIndepAE μ X) (j : Fin p) :
    (fun ω => (gram (X ω))⁻¹ j j) =ᵐ[μ] fun ω => 1 / ‖resid (X ω) j‖ ^ 2 := by
  filter_upwards [h] with ω hω
  exact inv_gram_diag (X ω) hω j

theorem integrable_diag_iff (h : LinIndepAE μ X) (j : Fin p) :
    Integrable (fun ω => (gram (X ω))⁻¹ j j) μ ↔
      Integrable (fun ω => 1 / ‖resid (X ω) j‖ ^ 2) μ :=
  integrable_congr (inv_gram_diag_ae h j)

/-- Divergence: if `E[1 / ‖(I - P_{-j}) x_j‖²]` is not finite, the diagonal entry of the
inverse Gram matrix is not integrable. -/
theorem diag_not_integrable (h : LinIndepAE μ X) (j : Fin p)
    (hn : ¬ Integrable (fun ω => 1 / ‖resid (X ω) j‖ ^ 2) μ) :
    ¬ Integrable (fun ω => (gram (X ω))⁻¹ j j) μ :=
  fun hi => hn ((integrable_diag_iff h j).1 hi)

/-- A nonnegative, non-integrable diagonal entry has infinite expectation. -/
theorem lintegral_diag_eq_top (hX : Measurable X) (j : Fin p)
    (hn : ¬ Integrable (fun ω => (gram (X ω))⁻¹ j j) μ) :
    ∫⁻ ω, ENNReal.ofReal ((gram (X ω))⁻¹ j j) ∂μ = ⊤ := by
  by_contra hne
  apply hn
  refine ⟨((measurable_inv_gram j j).comp hX).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun ω => inv_gram_diag_nonneg (X ω) j)]
  exact lt_top_iff_ne_top.2 hne

theorem integrable_off_diag (hX : Measurable X) {j k : Fin p}
    (hj : Integrable (fun ω => (gram (X ω))⁻¹ j j) μ)
    (hk : Integrable (fun ω => (gram (X ω))⁻¹ k k) μ) :
    Integrable (fun ω => (gram (X ω))⁻¹ j k) μ := by
  refine ((hj.add hk).div_const 2).mono' ((measurable_inv_gram j k).comp hX).aestronglyMeasurable
    (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs]
  exact abs_inv_gram_le (X ω) j k

/-- The sign flip forces off-diagonal entries of `E[(Xᵀ X)⁻¹]` to vanish. -/
theorem integral_off_diag (hflip : IdentDistrib (fun ω => flipCol (X ω) j) X μ μ) {k : Fin p}
    (hk : k ≠ j) : ∫ ω, (gram (X ω))⁻¹ j k ∂μ = 0 := by
  have h1 := (hflip.comp (measurable_inv_gram (m := m) j k)).integral_eq
  simp only [Function.comp_def, inv_gram_flip_off _ hk, integral_neg] at h1
  linarith

/-- Entrywise mean of the inverse Gram matrix: `E[(Xᵀ X)⁻¹] = I / (m - p - 1)`. -/
theorem inv_gram_mean (hX : Measurable X) (hli : LinIndepAE μ X) (hflip : FlipInvariant μ X)
    (hdiag : DiagMean μ X) (j k : Fin p) :
    Integrable (fun ω => (gram (X ω))⁻¹ j k) μ ∧
      ∫ ω, (gram (X ω))⁻¹ j k ∂μ = if j = k then 1 / ((m : ℝ) - p - 1) else 0 := by
  have hint : ∀ l, Integrable (fun ω => (gram (X ω))⁻¹ l l) μ :=
    fun l => (integrable_diag_iff hli l).2 (hdiag l).1
  refine ⟨integrable_off_diag hX (hint j) (hint k), ?_⟩
  split_ifs with hjk
  · subst hjk
    rw [integral_congr_ae (inv_gram_diag_ae hli j)]
    exact (hdiag j).2
  · exact integral_off_diag (hflip j) (Ne.symm hjk)

/-- `E[tr (Xᵀ X)⁻¹] = p / (m - p - 1)`. -/
theorem trace_mean (hli : LinIndepAE μ X) (hdiag : DiagMean μ X) :
    ∑ j, ∫ ω, (gram (X ω))⁻¹ j j ∂μ = (p : ℝ) / ((m : ℝ) - p - 1) := by
  have h : ∀ j, ∫ ω, (gram (X ω))⁻¹ j j ∂μ = 1 / ((m : ℝ) - p - 1) := fun j => by
    rw [integral_congr_ae (inv_gram_diag_ae hli j)]
    exact (hdiag j).2
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end Mean

section FlipFromColumns
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → Matrix (Fin m) (Fin p) ℝ}

/-- The columns of a matrix, as a family of vectors of `ℝ^m`. -/
def cols (M : Matrix (Fin m) (Fin p) ℝ) : Fin p → Fin m → ℝ := fun k i => M i k

/-- The inverse of `cols`. -/
def ofCols (c : Fin p → Fin m → ℝ) : Matrix (Fin m) (Fin p) ℝ := fun i k => c k i

theorem measurable_cols : Measurable (cols : Matrix (Fin m) (Fin p) ℝ → Fin p → Fin m → ℝ) :=
  measurable_pi_lambda _ fun k => measurable_pi_lambda _ fun i => measurable_entry i k

theorem measurable_ofCols : Measurable (ofCols : (Fin p → Fin m → ℝ) → Matrix (Fin m) (Fin p) ℝ) :=
  measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun k =>
    (measurable_pi_apply i).comp (measurable_pi_apply k)

theorem flipCol_eq_ofCols (M : Matrix (Fin m) (Fin p) ℝ) (j : Fin p) :
    flipCol M j = ofCols fun k => if k = j then -cols M k else cols M k := by
  ext i k
  rw [flipCol_apply]
  simp only [ofCols, cols]
  split_ifs <;> rfl

/-- Independent columns whose laws are invariant under `v ↦ -v` give a design whose law is
invariant under negating any one column. -/
theorem flipInvariant_of_indep (hX : Measurable X)
    (hind : iIndepFun (fun k ω => cols (X ω) k) μ)
    (hsym : ∀ k, IdentDistrib (fun ω => -cols (X ω) k) (fun ω => cols (X ω) k) μ μ) :
    FlipInvariant μ X := by
  intro j
  have hc : ∀ k, Measurable fun ω => cols (X ω) k := fun k =>
    (measurable_pi_apply k).comp (measurable_cols.comp hX)
  let f : Fin p → (Fin m → ℝ) → (Fin m → ℝ) := fun k v => if k = j then -v else v
  have hf : ∀ k, Measurable (f k) := fun k => by
    by_cases hk : k = j
    · simp only [f, hk, if_true]; exact measurable_neg
    · simp only [f, hk, if_false]; exact measurable_id
  have hind' : iIndepFun (fun k ω => f k (cols (X ω) k)) μ := hind.comp f hf
  have hlaw : ∀ k, μ.map (fun ω => f k (cols (X ω) k)) = μ.map (fun ω => cols (X ω) k) := by
    intro k
    by_cases hk : k = j
    · simp only [f, hk, if_true]
      exact (hsym j).map_eq
    · simp only [f, hk, if_false]
  have hmap : μ.map (fun ω k => f k (cols (X ω) k)) = μ.map (fun ω k => cols (X ω) k) := by
    rw [(iIndepFun_iff_map_fun_eq_pi_map (f := fun k ω => f k (cols (X ω) k))
        fun k => ((hf k).comp (hc k)).aemeasurable).1 hind',
      (iIndepFun_iff_map_fun_eq_pi_map (f := fun k ω => cols (X ω) k)
        fun k => (hc k).aemeasurable).1 hind]
    simp only [hlaw]
  have hmeas' : Measurable fun ω k => f k (cols (X ω) k) :=
    measurable_pi_lambda _ fun k => (hf k).comp (hc k)
  have hmeas : Measurable fun ω k => cols (X ω) k := measurable_pi_lambda _ hc
  have e1 : (fun ω => flipCol (X ω) j) = ofCols ∘ fun ω k => f k (cols (X ω) k) := by
    funext ω
    rw [flipCol_eq_ofCols]
    rfl
  have e2 : X = ofCols ∘ fun ω k => cols (X ω) k := by
    funext ω
    ext i k
    rfl
  have hid : IdentDistrib (fun ω k => f k (cols (X ω) k)) (fun ω k => cols (X ω) k) μ μ :=
    ⟨hmeas'.aemeasurable, hmeas.aemeasurable, hmap⟩
  have h2 := hid.comp measurable_ofCols
  rw [e1]
  convert h2 using 1

end FlipFromColumns

end Ceiling.OLS
