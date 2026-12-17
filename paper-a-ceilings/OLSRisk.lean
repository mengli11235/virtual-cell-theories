import OLSWishart

/-!
# Prediction risk of ordinary least squares

Training data: a random design `X : Ω → Matrix (Fin m) (Fin p) ℝ` and residuals
`e : Ω → Fin m → ℝ`, with responses `y = X β + e`. Test data: a regressor `x₀ : Ω → Fin p → ℝ`
and residual `e₀ : Ω → ℝ`, with response `y₀ = ⟪x₀, β⟫ + e₀`. The OLS prediction is
`⟪x₀, β̂⟫` and its error is `predErr β X e x₀ e₀ = ⟪x₀, β̂⟫ - y₀`.

The second-moment hypotheses are collected in `Model`:

* the design is a.s. of full column rank;
* `WhiteGiven`: the residuals are white given the design, `E[e eᵀ | X] = σ² I`, in the
  test-function form `E[g(X) e_i e_k] = σ² δ_{ik} E[g(X)]` for every measurable `g` with `g(X)`
  integrable (`whiteGiven_of_indep`: residuals independent of the design with
  `E[e_i e_k] = σ² δ_{ik}` satisfy it);
* the test pair `(x₀, e₀)` is independent of the training pair `(X, e)`;
* `E[x₀ x₀ᵀ] = I`, `E[x₀ e₀] = 0`, `E[e₀²] = σ²`.

Main results:

* `risk_weighted`: for a weight `0 ≤ w(X) ≤ 1`,
  `E[w(X) (ŷ₀ - y₀)²] = σ² (E w(X) + Σ_j E[w(X) ((Xᵀ X)⁻¹)_{jj}])`;
* `risk_eq`: `E (ŷ₀ - y₀)² = σ² (1 + tr E[(Xᵀ X)⁻¹])` when the diagonal is integrable;
* `risk_top`: if some `((Xᵀ X)⁻¹)_{jj}` is not integrable and `σ² > 0`, then
  `E (ŷ₀ - y₀)² = ∞`;
* `risk_formula`, `risk_formula_bf`: with the Gaussian inputs of `OLSWishart`, the risk is
  `σ² (m - 1) / (m - p - 1) = σ² (1 + p / (m - p - 1))` for `m ≥ p + 2`
  (Breiman and Freedman 1983, Theorem 1.1);
* `risk_infinite`: if `E[1 / ‖(I - P_{-j}) x_j‖²] = ∞` for some `j` and `σ² > 0`, the risk is
  infinite;
* `risk_sum`: for a response with several coordinates, the errors add up to
  `(Σ_c σ_c²) (m - 1) / (m - p - 1)`.
-/

namespace Ceiling.OLS
open MeasureTheory ProbabilityTheory Matrix

variable {m p : ℕ}

section Defs

/-- The estimation error `β̂ - β = K e` of the coefficients. -/
noncomputable def dlt (M : Matrix (Fin m) (Fin p) ℝ) (v : Fin m → ℝ) : Fin p → ℝ := hatK M *ᵥ v

theorem dlt_apply (M : Matrix (Fin m) (Fin p) ℝ) (v : Fin m → ℝ) (j : Fin p) :
    dlt M v j = ∑ i, hatK M j i * v i := rfl

theorem measurable_dlt (j : Fin p) :
    Measurable fun q : Matrix (Fin m) (Fin p) ℝ × (Fin m → ℝ) => dlt q.1 q.2 j := by
  simp_rw [dlt_apply]
  exact Finset.measurable_sum _ fun i _ =>
    ((measurable_hatK j i).comp measurable_fst).mul ((measurable_pi_apply i).comp measurable_snd)

/-- Error of the OLS prediction at the test regressor `x` when the training responses are
`M β + v` and the test response is `⟪x, β⟫ + c`. -/
noncomputable def predErr (β : Fin p → ℝ) (M : Matrix (Fin m) (Fin p) ℝ) (v : Fin m → ℝ)
    (x : Fin p → ℝ) (c : ℝ) : ℝ :=
  x ⬝ᵥ coef M (M *ᵥ β + v) - (x ⬝ᵥ β + c)

theorem predErr_eq {M : Matrix (Fin m) (Fin p) ℝ} (h : IsUnit (gram M).det) (β : Fin p → ℝ)
    (v : Fin m → ℝ) (x : Fin p → ℝ) (c : ℝ) :
    predErr β M v x c = x ⬝ᵥ dlt M v - c := by
  have hs := coef_sub M h β v
  unfold predErr dlt
  rw [← hs, dotProduct_sub]
  ring

theorem expand_sq (w c : ℝ) (a d : Fin p → ℝ) :
    w * (a ⬝ᵥ d - c) ^ 2 =
      ∑ j, ∑ l, w * (d j * d l) * (a j * a l) - 2 * ∑ j, w * d j * (a j * c) + w * c ^ 2 := by
  have h1 : (a ⬝ᵥ d) ^ 2 = ∑ j, ∑ l, d j * d l * (a j * a l) := by
    rw [sq, dotProduct, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
  have h2 : (a ⬝ᵥ d) * c = ∑ j, d j * (a j * c) := by
    rw [dotProduct, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h3 : w * (a ⬝ᵥ d - c) ^ 2 = w * (a ⬝ᵥ d) ^ 2 - 2 * (w * ((a ⬝ᵥ d) * c)) + w * c ^ 2 := by
    ring
  have e1 : ∑ j, w * ∑ l, d j * d l * (a j * a l) = ∑ j, ∑ l, w * (d j * d l) * (a j * a l) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by ring
  have e2 : ∑ j, w * (d j * (a j * c)) = ∑ j, w * d j * (a j * c) :=
    Finset.sum_congr rfl fun j _ => by ring
  rw [h3, h1, h2, Finset.mul_sum, Finset.mul_sum, e1, e2]

end Defs

section Hyp
variable {Ω : Type*} [MeasurableSpace Ω]

/-- Residuals white given the design, `E[e eᵀ | X] = σ² I`, in test-function form. -/
def WhiteGiven (μ : Measure Ω) (X : Ω → Matrix (Fin m) (Fin p) ℝ) (e : Ω → Fin m → ℝ)
    (σ2 : ℝ) : Prop :=
  ∀ g : Matrix (Fin m) (Fin p) ℝ → ℝ, Measurable g → Integrable (fun ω => g (X ω)) μ →
    ∀ i k, Integrable (fun ω => g (X ω) * (e ω i * e ω k)) μ ∧
      ∫ ω, g (X ω) * (e ω i * e ω k) ∂μ = (if i = k then σ2 else 0) * ∫ ω, g (X ω) ∂μ

/-- Residuals independent of the design, with `E[e_i e_k] = σ² δ_{ik}`, are white given it. -/
theorem whiteGiven_of_indep {μ : Measure Ω} {X : Ω → Matrix (Fin m) (Fin p) ℝ}
    {e : Ω → Fin m → ℝ} {σ2 : ℝ} (hind : IndepFun X e μ)
    (he : ∀ i k, Integrable (fun ω => e ω i * e ω k) μ ∧
      ∫ ω, e ω i * e ω k ∂μ = if i = k then σ2 else 0) :
    WhiteGiven μ X e σ2 := by
  intro g hg hgi i k
  have h := hind.comp hg ((measurable_pi_apply i).mul (measurable_pi_apply k))
  refine ⟨h.integrable_mul hgi (he i k).1, ?_⟩
  have h2 : ∫ ω, g (X ω) * (e ω i * e ω k) ∂μ =
      (∫ ω, g (X ω) ∂μ) * ∫ ω, e ω i * e ω k ∂μ :=
    h.integral_mul_of_integrable hgi (he i k).1
  rw [h2, (he i k).2, mul_comm]

/-- The second-moment hypotheses of the regression model for one response coordinate. -/
structure Model (μ : Measure Ω) (X : Ω → Matrix (Fin m) (Fin p) ℝ) (e : Ω → Fin m → ℝ)
    (x₀ : Ω → Fin p → ℝ) (e₀ : Ω → ℝ) (σ2 : ℝ) : Prop where
  measX : Measurable X
  meas_e : Measurable e
  meas_x₀ : Measurable x₀
  meas_e₀ : Measurable e₀
  /-- The design has full column rank almost surely. -/
  full : ∀ᵐ ω ∂μ, IsUnit (gram (X ω)).det
  /-- `E[e eᵀ | X] = σ² I`. -/
  white : WhiteGiven μ X e σ2
  /-- The test pair is independent of the training pair. -/
  indep : IndepFun (fun ω => (X ω, e ω)) (fun ω => (x₀ ω, e₀ ω)) μ
  /-- `E[x₀ x₀ᵀ] = I`. -/
  cov₀ : ∀ j l, Integrable (fun ω => x₀ ω j * x₀ ω l) μ ∧
    ∫ ω, x₀ ω j * x₀ ω l ∂μ = if j = l then 1 else 0
  /-- `E[x₀ e₀] = 0`. -/
  cross₀ : ∀ j, Integrable (fun ω => x₀ ω j * e₀ ω) μ ∧ ∫ ω, x₀ ω j * e₀ ω ∂μ = 0
  /-- `E[e₀²] = σ²`. -/
  var₀ : Integrable (fun ω => e₀ ω ^ 2) μ ∧ ∫ ω, e₀ ω ^ 2 ∂μ = σ2

end Hyp

section Risk
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → Matrix (Fin m) (Fin p) ℝ} {e : Ω → Fin m → ℝ} {x₀ : Ω → Fin p → ℝ} {e₀ : Ω → ℝ}
  {σ2 : ℝ}

omit [IsProbabilityMeasure μ] in
theorem indep_mul {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {T : Ω → α}
    {S : Ω → β} (h : IndepFun T S μ) {φ : α → ℝ} {ψ : β → ℝ} (hφ : Measurable φ)
    (hψ : Measurable ψ) (i1 : Integrable (fun ω => φ (T ω)) μ)
    (i2 : Integrable (fun ω => ψ (S ω)) μ) :
    Integrable (fun ω => φ (T ω) * ψ (S ω)) μ ∧
      ∫ ω, φ (T ω) * ψ (S ω) ∂μ = (∫ ω, φ (T ω) ∂μ) * ∫ ω, ψ (S ω) ∂μ :=
  ⟨(h.comp hφ hψ).integrable_mul i1 i2, (h.comp hφ hψ).integral_mul_of_integrable i1 i2⟩

omit [IsProbabilityMeasure μ] in
/-- `E[w(X) δ_j²] = σ² E[w(X) ((Xᵀ X)⁻¹)_{jj}]` for the coefficient error `δ = K e`. -/
theorem white_dlt_sq (hX : Measurable X) (hw : WhiteGiven μ X e σ2)
    {w : Matrix (Fin m) (Fin p) ℝ → ℝ} (hwm : Measurable w) (hw0 : ∀ M, 0 ≤ w M) (j : Fin p)
    (hwi : Integrable (fun ω => w (X ω) * (gram (X ω))⁻¹ j j) μ) :
    Integrable (fun ω => w (X ω) * dlt (X ω) (e ω) j ^ 2) μ ∧
      ∫ ω, w (X ω) * dlt (X ω) (e ω) j ^ 2 ∂μ =
        σ2 * ∫ ω, w (X ω) * (gram (X ω))⁻¹ j j ∂μ := by
  let g : Fin m → Fin m → Matrix (Fin m) (Fin p) ℝ → ℝ := fun i k M =>
    w M * (hatK M j i * hatK M j k)
  have hgm : ∀ i k, Measurable (g i k) := fun i k =>
    hwm.mul ((measurable_hatK j i).mul (measurable_hatK j k))
  have hgi : ∀ i k, Integrable (fun ω => g i k (X ω)) μ := fun i k =>
    hwi.mono' ((hgm i k).comp hX).aestronglyMeasurable (ae_of_all _ fun ω => by
      simp only [g]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 _)]
      exact mul_le_mul_of_nonneg_left (abs_hatK_mul_le _ j i k) (hw0 _))
  have hint : ∀ i k, Integrable (fun ω => g i k (X ω) * (e ω i * e ω k)) μ := fun i k =>
    (hw _ (hgm i k) (hgi i k) i k).1
  have hval : ∀ i k, ∫ ω, g i k (X ω) * (e ω i * e ω k) ∂μ =
      (if i = k then σ2 else 0) * ∫ ω, g i k (X ω) ∂μ := fun i k =>
    (hw _ (hgm i k) (hgi i k) i k).2
  have hfun : (fun ω => w (X ω) * dlt (X ω) (e ω) j ^ 2) =
      fun ω => ∑ i, ∑ k, g i k (X ω) * (e ω i * e ω k) := by
    funext ω
    rw [dlt_apply, sq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by simp only [g]; ring
  rw [hfun]
  refine ⟨integrable_finset_sum _ fun i _ => integrable_finset_sum _ fun k _ => hint i k, ?_⟩
  rw [integral_finset_sum _ fun i _ => integrable_finset_sum _ fun k _ => hint i k]
  have hsum : ∀ i, ∫ ω, ∑ k, g i k (X ω) * (e ω i * e ω k) ∂μ =
      σ2 * ∫ ω, g i i (X ω) ∂μ := by
    intro i
    rw [integral_finset_sum _ fun k _ => hint i k]
    simp only [hval, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have hdiag : (fun ω => w (X ω) * (gram (X ω))⁻¹ j j) = fun ω => ∑ i, g i i (X ω) := by
    funext ω
    simp only [g]
    rw [inv_gram_eq_sum, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun i _ => hsum i, ← Finset.mul_sum, hdiag,
    integral_finset_sum _ fun i _ => hgi i i]

/-- The weighted risk identity behind both the finite and the infinite case. -/
theorem risk_weighted (hM : Model μ X e x₀ e₀ σ2) {w : Matrix (Fin m) (Fin p) ℝ → ℝ}
    (hwm : Measurable w) (hw0 : ∀ M, 0 ≤ w M) (hw1 : ∀ M, w M ≤ 1)
    (hwi : ∀ j, Integrable (fun ω => w (X ω) * (gram (X ω))⁻¹ j j) μ) :
    Integrable (fun ω => w (X ω) * (x₀ ω ⬝ᵥ dlt (X ω) (e ω) - e₀ ω) ^ 2) μ ∧
      ∫ ω, w (X ω) * (x₀ ω ⬝ᵥ dlt (X ω) (e ω) - e₀ ω) ^ 2 ∂μ =
        σ2 * (∫ ω, w (X ω) ∂μ + ∑ j, ∫ ω, w (X ω) * (gram (X ω))⁻¹ j j ∂μ) := by
  have hsq := fun j => white_dlt_sq (e := e) hM.measX hM.white hwm hw0 j (hwi j)
  have hind := hM.indep
  -- measurability of the training-side and test-side factors
  have mw : Measurable fun q : Matrix (Fin m) (Fin p) ℝ × (Fin m → ℝ) => w q.1 :=
    hwm.comp measurable_fst
  have m2 : ∀ j l, Measurable fun q : Matrix (Fin m) (Fin p) ℝ × (Fin m → ℝ) =>
      w q.1 * (dlt q.1 q.2 j * dlt q.1 q.2 l) := fun j l =>
    mw.mul ((measurable_dlt j).mul (measurable_dlt l))
  have m1 : ∀ j, Measurable fun q : Matrix (Fin m) (Fin p) ℝ × (Fin m → ℝ) =>
      w q.1 * dlt q.1 q.2 j := fun j => mw.mul (measurable_dlt j)
  have n2 : ∀ j l, Measurable fun s : (Fin p → ℝ) × ℝ => s.1 j * s.1 l := fun j l =>
    ((measurable_pi_apply j).comp measurable_fst).mul ((measurable_pi_apply l).comp measurable_fst)
  have n1 : ∀ j, Measurable fun s : (Fin p → ℝ) × ℝ => s.1 j * s.2 := fun j =>
    ((measurable_pi_apply j).comp measurable_fst).mul measurable_snd
  have n0 : Measurable fun s : (Fin p → ℝ) × ℝ => s.2 ^ 2 := measurable_snd.pow_const 2
  have hTm : Measurable fun ω => (X ω, e ω) := hM.measX.prodMk hM.meas_e
  -- integrability of the training-side factors
  have i2 : ∀ j l, Integrable
      (fun ω => w (X ω) * (dlt (X ω) (e ω) j * dlt (X ω) (e ω) l)) μ := fun j l =>
    (((hsq j).1.add (hsq l).1).div_const 2).mono' ((m2 j l).comp hTm).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        have h0 := hw0 (X ω)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0, abs_mul]
        simp only [Pi.add_apply]
        nlinarith [sq_abs (dlt (X ω) (e ω) j), sq_abs (dlt (X ω) (e ω) l),
          sq_nonneg (|dlt (X ω) (e ω) j| - |dlt (X ω) (e ω) l|),
          mul_nonneg h0 (sq_nonneg (|dlt (X ω) (e ω) j| - |dlt (X ω) (e ω) l|))])
  have i1 : ∀ j, Integrable (fun ω => w (X ω) * dlt (X ω) (e ω) j) μ := fun j =>
    (((integrable_const (1 : ℝ)).add (hsq j).1).div_const 2).mono'
      ((m1 j).comp hTm).aestronglyMeasurable (ae_of_all _ fun ω => by
        have h0 := hw0 (X ω)
        have h1 := hw1 (X ω)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
        simp only [Pi.add_apply]
        nlinarith [sq_abs (dlt (X ω) (e ω) j), sq_nonneg (|dlt (X ω) (e ω) j| - 1),
          mul_nonneg h0 (sq_nonneg (|dlt (X ω) (e ω) j| - 1))])
  have i0 : Integrable (fun ω => w (X ω)) μ :=
    (integrable_const (1 : ℝ)).mono' (hwm.comp hM.measX).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hw0 _)]
        exact hw1 _)
  -- products with the test-side factors
  have p2 := fun j l => indep_mul hind (m2 j l) (n2 j l) (i2 j l) (hM.cov₀ j l).1
  have p1 := fun j => indep_mul hind (m1 j) (n1 j) (i1 j) (hM.cross₀ j).1
  have p0 := indep_mul hind mw n0 i0 hM.var₀.1
  simp only at p2 p1 p0
  have hfun : (fun ω => w (X ω) * (x₀ ω ⬝ᵥ dlt (X ω) (e ω) - e₀ ω) ^ 2) = fun ω =>
      ∑ j, ∑ l, w (X ω) * (dlt (X ω) (e ω) j * dlt (X ω) (e ω) l) * (x₀ ω j * x₀ ω l) -
        2 * ∑ j, w (X ω) * dlt (X ω) (e ω) j * (x₀ ω j * e₀ ω) + w (X ω) * e₀ ω ^ 2 := by
    funext ω
    exact expand_sq _ _ _ _
  have I2 : Integrable (fun ω => ∑ j, ∑ l, w (X ω) * (dlt (X ω) (e ω) j * dlt (X ω) (e ω) l) *
      (x₀ ω j * x₀ ω l)) μ :=
    integrable_finset_sum _ fun j _ => integrable_finset_sum _ fun l _ => (p2 j l).1
  have I1 : Integrable (fun ω => 2 * ∑ j, w (X ω) * dlt (X ω) (e ω) j * (x₀ ω j * e₀ ω)) μ :=
    (integrable_finset_sum _ fun j _ => (p1 j).1).const_mul 2
  have I21 : Integrable (fun ω => ∑ j, ∑ l, w (X ω) * (dlt (X ω) (e ω) j *
      dlt (X ω) (e ω) l) * (x₀ ω j * x₀ ω l) -
        2 * ∑ j, w (X ω) * dlt (X ω) (e ω) j * (x₀ ω j * e₀ ω)) μ := I2.sub I1
  rw [hfun]
  refine ⟨I21.add p0.1, ?_⟩
  rw [integral_add I21 p0.1, integral_sub I2 I1, integral_const_mul,
    integral_finset_sum _ fun j _ => integrable_finset_sum _ fun l _ => (p2 j l).1,
    integral_finset_sum _ fun j _ => (p1 j).1, p0.2, hM.var₀.2]
  have hA : ∀ j, ∫ ω, ∑ l, w (X ω) * (dlt (X ω) (e ω) j * dlt (X ω) (e ω) l) *
      (x₀ ω j * x₀ ω l) ∂μ = σ2 * ∫ ω, w (X ω) * (gram (X ω))⁻¹ j j ∂μ := by
    intro j
    rw [integral_finset_sum _ fun l _ => (p2 j l).1]
    simp only [(p2 j _).2, (hM.cov₀ j _).2, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
    rw [← (hsq j).2]
    congr 1
    funext ω
    ring
  have hB : ∀ j, ∫ ω, w (X ω) * dlt (X ω) (e ω) j * (x₀ ω j * e₀ ω) ∂μ = 0 := by
    intro j
    rw [(p1 j).2, (hM.cross₀ j).2, mul_zero]
  simp only [hA, hB, Finset.sum_const_zero, mul_zero, sub_zero, ← Finset.mul_sum]
  ring

/-- Prediction risk of OLS: `E (ŷ₀ - y₀)² = σ² (1 + tr E[(Xᵀ X)⁻¹])`. -/
theorem risk_eq (hM : Model μ X e x₀ e₀ σ2) (β : Fin p → ℝ)
    (hint : ∀ j, Integrable (fun ω => (gram (X ω))⁻¹ j j) μ) :
    Integrable (fun ω => predErr β (X ω) (e ω) (x₀ ω) (e₀ ω) ^ 2) μ ∧
      ∫ ω, predErr β (X ω) (e ω) (x₀ ω) (e₀ ω) ^ 2 ∂μ =
        σ2 * (1 + ∑ j, ∫ ω, (gram (X ω))⁻¹ j j ∂μ) := by
  have h := risk_weighted hM (w := fun _ => 1) measurable_const (fun _ => zero_le_one)
    (fun _ => le_rfl) (fun j => by simpa using hint j)
  simp only [one_mul, integral_const, measureReal_univ_eq_one, smul_eq_mul, mul_one] at h
  have hae : (fun ω => predErr β (X ω) (e ω) (x₀ ω) (e₀ ω) ^ 2) =ᵐ[μ]
      fun ω => (x₀ ω ⬝ᵥ dlt (X ω) (e ω) - e₀ ω) ^ 2 := by
    filter_upwards [hM.full] with ω hω
    rw [predErr_eq hω]
  exact ⟨h.1.congr hae.symm, by rw [integral_congr_ae hae, h.2]⟩

/-- If some diagonal entry of `(Xᵀ X)⁻¹` is not integrable and `σ² > 0`, the prediction risk
of OLS is infinite. -/
theorem risk_top (hM : Model μ X e x₀ e₀ σ2) (β : Fin p → ℝ) (hσ : 0 < σ2) {j₀ : Fin p}
    (hn : ¬ Integrable (fun ω => (gram (X ω))⁻¹ j₀ j₀) μ) :
    ∫⁻ ω, ENNReal.ofReal (predErr β (X ω) (e ω) (x₀ ω) (e₀ ω) ^ 2) ∂μ = ⊤ := by
  have hX := hM.measX
  let S : ℕ → Set (Matrix (Fin m) (Fin p) ℝ) := fun n => {M | ∀ j, (gram M)⁻¹ j j ≤ n}
  have hS : ∀ n, MeasurableSet (S n) := fun n => by
    simp only [S, Set.setOf_forall]
    exact MeasurableSet.iInter fun j => measurableSet_le (measurable_inv_gram j j)
      measurable_const
  let w : ℕ → Matrix (Fin m) (Fin p) ℝ → ℝ := fun n => (S n).indicator fun _ => 1
  have hwm : ∀ n, Measurable (w n) := fun n => measurable_const.indicator (hS n)
  have hw0 : ∀ n M, 0 ≤ w n M := fun n M => by
    simp only [w]
    by_cases h : M ∈ S n <;> simp [h]
  have hw1 : ∀ n M, w n M ≤ 1 := fun n M => by
    simp only [w]
    by_cases h : M ∈ S n <;> simp [h]
  have hgm : ∀ n, Measurable fun ω => w n (X ω) * (gram (X ω))⁻¹ j₀ j₀ := fun n =>
    ((hwm n).comp hX).mul ((measurable_inv_gram j₀ j₀).comp hX)
  have hwi : ∀ n j, Integrable (fun ω => w n (X ω) * (gram (X ω))⁻¹ j j) μ := fun n j =>
    (integrable_const (n : ℝ)).mono'
      (((hwm n).comp hX).mul ((measurable_inv_gram j j).comp hX)).aestronglyMeasurable
      (ae_of_all _ fun ω => by
        have hd := inv_gram_diag_nonneg (X ω) j
        simp only [w]
        by_cases h : X ω ∈ S n
        · simp only [Set.indicator_of_mem h, one_mul, Real.norm_eq_abs, abs_of_nonneg hd]
          exact h j
        · simp [Set.indicator_of_not_mem h])
  have key : ∀ n, ENNReal.ofReal σ2 *
      ∫⁻ ω, ENNReal.ofReal (w n (X ω) * (gram (X ω))⁻¹ j₀ j₀) ∂μ ≤
      ∫⁻ ω, ENNReal.ofReal (predErr β (X ω) (e ω) (x₀ ω) (e₀ ω) ^ 2) ∂μ := by
    intro n
    have h := risk_weighted hM (hwm n) (hw0 n) (hw1 n) (hwi n)
    have hnn : ∀ j, 0 ≤ ∫ ω, w n (X ω) * (gram (X ω))⁻¹ j j ∂μ := fun j =>
      integral_nonneg fun ω => mul_nonneg (hw0 n _) (inv_gram_diag_nonneg _ j)
    have hle : ∫ ω, w n (X ω) * (gram (X ω))⁻¹ j₀ j₀ ∂μ ≤
        ∫ ω, w n (X ω) ∂μ + ∑ j, ∫ ω, w n (X ω) * (gram (X ω))⁻¹ j j ∂μ := by
      have h1 := Finset.single_le_sum (f := fun j => ∫ ω, w n (X ω) * (gram (X ω))⁻¹ j j ∂μ)
        (fun j _ => hnn j) (Finset.mem_univ j₀)
      have h2 : 0 ≤ ∫ ω, w n (X ω) ∂μ := integral_nonneg fun ω => hw0 n _
      linarith
    calc ENNReal.ofReal σ2 * ∫⁻ ω, ENNReal.ofReal (w n (X ω) * (gram (X ω))⁻¹ j₀ j₀) ∂μ
        = ENNReal.ofReal σ2 * ENNReal.ofReal (∫ ω, w n (X ω) * (gram (X ω))⁻¹ j₀ j₀ ∂μ) := by
          rw [ofReal_integral_eq_lintegral_ofReal (hwi n j₀)
            (ae_of_all _ fun ω => mul_nonneg (hw0 n _) (inv_gram_diag_nonneg _ j₀))]
      _ = ENNReal.ofReal (σ2 * ∫ ω, w n (X ω) * (gram (X ω))⁻¹ j₀ j₀ ∂μ) :=
          (ENNReal.ofReal_mul hσ.le).symm
      _ ≤ ENNReal.ofReal (σ2 * (∫ ω, w n (X ω) ∂μ +
            ∑ j, ∫ ω, w n (X ω) * (gram (X ω))⁻¹ j j ∂μ)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hle hσ.le)
      _ = ENNReal.ofReal (∫ ω, w n (X ω) * (x₀ ω ⬝ᵥ dlt (X ω) (e ω) - e₀ ω) ^ 2 ∂μ) := by
          rw [h.2]
      _ = ∫⁻ ω, ENNReal.ofReal (w n (X ω) * (x₀ ω ⬝ᵥ dlt (X ω) (e ω) - e₀ ω) ^ 2) ∂μ :=
          ofReal_integral_eq_lintegral_ofReal h.1
            (ae_of_all _ fun ω => mul_nonneg (hw0 n _) (sq_nonneg _))
      _ ≤ ∫⁻ ω, ENNReal.ofReal (predErr β (X ω) (e ω) (x₀ ω) (e₀ ω) ^ 2) ∂μ := by
          refine lintegral_mono_ae ?_
          filter_upwards [hM.full] with ω hω
          rw [predErr_eq hω]
          exact ENNReal.ofReal_le_ofReal
            (mul_le_of_le_one_left (sq_nonneg _) (hw1 n _))
  have hmono : Monotone fun n ω => ENNReal.ofReal (w n (X ω) * (gram (X ω))⁻¹ j₀ j₀) := by
    intro n n' hnn' ω
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ (inv_gram_diag_nonneg _ j₀))
    have hsub : S n ⊆ S n' := fun M hM j =>
      (hM j).trans (Nat.cast_le.2 hnn')
    exact Set.indicator_le_indicator_of_subset hsub (fun _ => zero_le_one) _
  have hsup : ∀ ω, ⨆ n, ENNReal.ofReal (w n (X ω) * (gram (X ω))⁻¹ j₀ j₀) =
      ENNReal.ofReal ((gram (X ω))⁻¹ j₀ j₀) := by
    intro ω
    have hd := inv_gram_diag_nonneg (X ω) j₀
    refine le_antisymm (iSup_le fun n => ENNReal.ofReal_le_ofReal
      (mul_le_of_le_one_left hd (hw1 n _))) ?_
    let N := ⌈∑ j, (gram (X ω))⁻¹ j j⌉₊
    have hN : X ω ∈ S N := fun j => by
      have h1 := Finset.single_le_sum (f := fun j => (gram (X ω))⁻¹ j j)
        (fun j _ => inv_gram_diag_nonneg (X ω) j) (Finset.mem_univ j)
      exact h1.trans (Nat.le_ceil _)
    refine le_iSup_of_le N ?_
    simp only [w, Set.indicator_of_mem hN, one_mul, le_refl]
  have htop := lintegral_diag_eq_top hX j₀ hn
  have hlim : ⨆ n, ∫⁻ ω, ENNReal.ofReal (w n (X ω) * (gram (X ω))⁻¹ j₀ j₀) ∂μ = ⊤ := by
    rw [← lintegral_iSup (f := fun n ω => ENNReal.ofReal (w n (X ω) * (gram (X ω))⁻¹ j₀ j₀))
      (fun n => ENNReal.measurable_ofReal.comp (hgm n)) hmono]
    simp_rw [hsup]
    exact htop
  have hσ' : ENNReal.ofReal σ2 ≠ 0 := by
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    exact hσ
  rw [eq_top_iff]
  calc (⊤ : ENNReal) = ENNReal.ofReal σ2 * ⊤ := (ENNReal.mul_top hσ').symm
    _ = ENNReal.ofReal σ2 * ⨆ n, ∫⁻ ω, ENNReal.ofReal (w n (X ω) * (gram (X ω))⁻¹ j₀ j₀) ∂μ := by
        rw [hlim]
    _ = ⨆ n, ENNReal.ofReal σ2 *
          ∫⁻ ω, ENNReal.ofReal (w n (X ω) * (gram (X ω))⁻¹ j₀ j₀) ∂μ := ENNReal.mul_iSup _ _
    _ ≤ _ := iSup_le key

theorem one_add_div_eq {m p : ℝ} (h : m - p - 1 ≠ 0) :
    1 + p / (m - p - 1) = (m - 1) / (m - p - 1) := by
  field_simp
  ring

/-- Breiman–Freedman: with the Gaussian inputs of `OLSWishart` and `m ≥ p + 2`, the
prediction risk of OLS is `σ² (m - 1) / (m - p - 1)`. -/
theorem risk_formula (hM : Model μ X e x₀ e₀ σ2) (β : Fin p → ℝ) (hli : LinIndepAE μ X)
    (hdiag : DiagMean μ X) (hmp : p + 2 ≤ m) :
    Integrable (fun ω => predErr β (X ω) (e ω) (x₀ ω) (e₀ ω) ^ 2) μ ∧
      ∫ ω, predErr β (X ω) (e ω) (x₀ ω) (e₀ ω) ^ 2 ∂μ =
        σ2 * (((m : ℝ) - 1) / ((m : ℝ) - p - 1)) := by
  have h := risk_eq hM β fun j => (integrable_diag_iff hli j).2 (hdiag j).1
  have hd : (m : ℝ) - p - 1 ≠ 0 := by
    have : ((p + 2 : ℕ) : ℝ) ≤ m := Nat.cast_le.2 hmp
    push_cast at this
    linarith
  refine ⟨h.1, ?_⟩
  rw [h.2, trace_mean hli hdiag, one_add_div_eq hd]

/-- The same risk in the form `σ² (1 + p / (m - p - 1))` of Breiman and Freedman. -/
theorem risk_formula_bf (hM : Model μ X e x₀ e₀ σ2) (β : Fin p → ℝ) (hli : LinIndepAE μ X)
    (hdiag : DiagMean μ X) :
    ∫ ω, predErr β (X ω) (e ω) (x₀ ω) (e₀ ω) ^ 2 ∂μ =
      σ2 * (1 + (p : ℝ) / ((m : ℝ) - p - 1)) := by
  rw [(risk_eq hM β fun j => (integrable_diag_iff hli j).2 (hdiag j).1).2,
    trace_mean hli hdiag]

/-- If `E[1 / ‖(I - P_{-j}) x_j‖²] = ∞` for some column (the case `m ∈ {p, p + 1}` for
Gaussian designs) and `σ² > 0`, the prediction risk of OLS is infinite. -/
theorem risk_infinite (hM : Model μ X e x₀ e₀ σ2) (β : Fin p → ℝ) (hli : LinIndepAE μ X)
    (hσ : 0 < σ2) {j : Fin p} (hn : ¬ Integrable (fun ω => 1 / ‖resid (X ω) j‖ ^ 2) μ) :
    ∫⁻ ω, ENNReal.ofReal (predErr β (X ω) (e ω) (x₀ ω) (e₀ ω) ^ 2) ∂μ = ⊤ :=
  risk_top hM β hσ (diag_not_integrable hli j hn)

/-- A response with several coordinates `c`, each with its own residuals of variance `σ_c²`:
the summed prediction risk is `(Σ_c σ_c²) (m - 1) / (m - p - 1)`. -/
theorem risk_sum {ι : Type*} [Fintype ι] {e : ι → Ω → Fin m → ℝ} {e₀ : ι → Ω → ℝ}
    {σ2 : ι → ℝ} (β : ι → Fin p → ℝ) (hM : ∀ c, Model μ X (e c) x₀ (e₀ c) (σ2 c))
    (hli : LinIndepAE μ X) (hdiag : DiagMean μ X) (hmp : p + 2 ≤ m) :
    Integrable (fun ω => ∑ c, predErr (β c) (X ω) (e c ω) (x₀ ω) (e₀ c ω) ^ 2) μ ∧
      ∫ ω, ∑ c, predErr (β c) (X ω) (e c ω) (x₀ ω) (e₀ c ω) ^ 2 ∂μ =
        (∑ c, σ2 c) * (((m : ℝ) - 1) / ((m : ℝ) - p - 1)) := by
  have h := fun c => risk_formula (hM c) (β c) hli hdiag hmp
  refine ⟨integrable_finset_sum _ fun c _ => (h c).1, ?_⟩
  rw [integral_finset_sum _ fun c _ => (h c).1, Finset.sum_mul]
  exact Finset.sum_congr rfl fun c _ => (h c).2

end Risk

end Ceiling.OLS
