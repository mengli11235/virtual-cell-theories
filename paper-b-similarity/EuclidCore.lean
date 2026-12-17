import Mathlib

/-!
# Kirszbraun's theorem for finite data and the minimax error of Euclidean responses

Labels `y : I → F` in a real inner product space, radii `R : I → ℝ`.
The objective of Lemma `lem:normal` is `aᵀλ + λᵀGλ` with `G` the Gram matrix of the labels and
`aᵢ = Rᵢ² - Gᵢᵢ`. Its minimizer over the probability simplex gives

* the one point Kirszbraun extension for finite data (`kirszbraun_point`),
* the global `L`-Lipschitz extension of finite data (`extend`),
* the identification of the minimax squared error with the squared Chebyshev radius of the ball
  intersection `⋂ₐ closedBall (yₐ) (L ‖xₐ - q‖)` (`values_eq`, `guarantees_iff`),
* Lemma `lem:normal` (`normal_upper`, `normal_least`).
-/

namespace VCC.Euclid
noncomputable section
open Finset Set Metric Matrix
open scoped RealInnerProductSpace
set_option linter.unusedSectionVars false

section Simplex
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {I : Type*} [Fintype I]

/-- The weighted combination `∑ λᵢ yᵢ`. -/
def bary (y : I → V) (w : I → ℝ) : V := ∑ i, w i • y i

/-- Gram matrix of a family of vectors. -/
def gram (y : I → V) : Matrix I I ℝ := fun i j => ⟪y i, y j⟫

/-- The vector `aᵢ = Rᵢ² - Gᵢᵢ` of Lemma `lem:normal`. -/
def offset (y : I → V) (R : I → ℝ) : I → ℝ := fun i => R i ^ 2 - gram y i i

/-- The objective `aᵀλ + λᵀGλ` of Lemma `lem:normal`. -/
def quad (y : I → V) (R : I → ℝ) (w : I → ℝ) : ℝ :=
  offset y R ⬝ᵥ w + w ⬝ᵥ (gram y *ᵥ w)

/-- The same objective written with vectors. -/
def obj (y : I → V) (R : I → ℝ) (w : I → ℝ) : ℝ :=
  ∑ i, w i * (R i ^ 2 - ‖y i‖ ^ 2) + ‖bary y w‖ ^ 2

/-- The weighted variance `∑ λᵢ ‖yᵢ‖² - ‖∑ λᵢ yᵢ‖²`. -/
def var (y : I → V) (w : I → ℝ) : ℝ := ∑ i, w i * ‖y i‖ ^ 2 - ‖bary y w‖ ^ 2

theorem inner_bary (y : I → V) (w : I → ℝ) (u : V) :
    ⟪u, bary y w⟫ = ∑ i, w i * ⟪u, y i⟫ := by
  simp only [bary, inner_sum, inner_smul_right]

theorem bary_inner (y : I → V) (w : I → ℝ) (u : V) :
    ⟪bary y w, u⟫ = ∑ i, w i * ⟪y i, u⟫ := by
  simp only [bary, sum_inner, inner_smul_left, conj_trivial]

theorem norm_bary_sq (y : I → V) (w : I → ℝ) :
    ‖bary y w‖ ^ 2 = ∑ i, ∑ j, w i * w j * ⟪y i, y j⟫ := by
  rw [← real_inner_self_eq_norm_sq, bary_inner]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_bary, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  ring

theorem quad_eq (y : I → V) (R : I → ℝ) (w : I → ℝ) : quad y R w = obj y R w := by
  unfold quad obj
  rw [norm_bary_sq]
  simp only [dotProduct, mulVec, offset, gram, real_inner_self_eq_norm_sq, mul_sum]
  congr 1
  · exact sum_congr rfl fun i _ => by ring
  · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem obj_eq_var (y : I → V) (R : I → ℝ) (w : I → ℝ) :
    obj y R w = ∑ i, w i * R i ^ 2 - var y w := by
  unfold obj var
  simp only [mul_sub, sum_sub_distrib]
  ring

theorem bary_add_smul (y : I → V) (w d : I → ℝ) (t : ℝ) :
    bary y (w + t • d) = bary y w + t • bary y d := by
  simp only [bary, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, MulAction.mul_smul, sum_add_distrib,
    smul_sum]

theorem bary_sub (y : I → V) (w d : I → ℝ) : bary y (w - d) = bary y w - bary y d := by
  simp only [bary, Pi.sub_apply, sub_smul, sum_sub_distrib]

theorem bary_single [DecidableEq I] (y : I → V) (i : I) : bary y (Pi.single i 1) = y i := by
  simp only [bary, Pi.single_apply, ite_smul, one_smul, zero_smul, sum_ite_eq', Finset.mem_univ,
    if_true]

theorem obj_line (y : I → V) (R : I → ℝ) (w d : I → ℝ) (t : ℝ) :
    obj y R (w + t • d) = obj y R w +
      t * (∑ i, d i * (R i ^ 2 - ‖y i‖ ^ 2) + 2 * ⟪bary y w, bary y d⟫) +
      t ^ 2 * ‖bary y d‖ ^ 2 := by
  unfold obj
  rw [bary_add_smul, norm_add_sq_real, norm_smul, inner_smul_right, mul_pow, Real.norm_eq_abs,
    sq_abs]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib, mul_assoc,
    ← mul_sum]
  ring

/-- If `t D + t² Q ≥ 0` for all `t ∈ (0, 1]`, then `D ≥ 0`. -/
theorem slope_nonneg {D Q : ℝ} (h : ∀ t : ℝ, 0 < t → t ≤ 1 → 0 ≤ t * D + t ^ 2 * Q) :
    0 ≤ D := by
  by_contra hD
  push_neg at hD
  rcases le_or_lt Q 0 with hQ | hQ
  · have := h 1 one_pos le_rfl
    nlinarith
  · set t := min 1 (-D / (2 * Q))
    have ht : 0 < t := lt_min one_pos (div_pos (by linarith) (by linarith))
    have ht1 : t ≤ 1 := min_le_left _ _
    have ht2 : t ≤ -D / (2 * Q) := min_le_right _ _
    have h2 : t * (2 * Q) ≤ -D := (le_div_iff₀ (by linarith)).mp ht2
    have := h t ht ht1
    nlinarith

theorem segment_mem [DecidableEq I] {w : I → ℝ} (hw : w ∈ stdSimplex ℝ I) (i : I) {t : ℝ}
    (h0 : 0 ≤ t) (h1 : t ≤ 1) : w + t • (Pi.single i 1 - w) ∈ stdSimplex ℝ I := by
  have hc := convex_stdSimplex ℝ I hw (single_mem_stdSimplex ℝ i) (by linarith : 0 ≤ 1 - t) h0
    (by ring)
  convert hc using 1
  ext j
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

theorem sum_simplex {w : I → ℝ} (hw : w ∈ stdSimplex ℝ I) : ∑ i, w i = 1 := hw.2

/-- First order condition at a minimizer over the simplex: the directional derivative towards
each vertex is nonnegative. Written as `Rᵢ² - ‖yᵢ - c‖² ≥ M`. -/
theorem first_order (y : I → V) (R : I → ℝ) {w : I → ℝ} (hw : w ∈ stdSimplex ℝ I)
    (hmin : IsMinOn (obj y R) (stdSimplex ℝ I) w) (i : I) :
    obj y R w ≤ R i ^ 2 - ‖y i - bary y w‖ ^ 2 := by
  classical
  set d : I → ℝ := Pi.single i 1 - w
  set D := ∑ j, d j * (R j ^ 2 - ‖y j‖ ^ 2) + 2 * ⟪bary y w, bary y d⟫
  have hD : 0 ≤ D := by
    apply slope_nonneg (Q := ‖bary y d‖ ^ 2)
    intro t ht0 ht1
    have hm : obj y R w ≤ obj y R (w + t • d) := hmin (segment_mem hw i ht0.le ht1)
    rw [obj_line] at hm
    have hDd : D = ∑ j, d j * (R j ^ 2 - ‖y j‖ ^ 2) + 2 * ⟪bary y w, bary y d⟫ := rfl
    rw [hDd]
    linarith
  have hd : bary y d = y i - bary y w := by
    simp only [d, bary_sub, bary_single]
  have hs : ∑ j, d j * (R j ^ 2 - ‖y j‖ ^ 2) =
      (R i ^ 2 - ‖y i‖ ^ 2) - ∑ j, w j * (R j ^ 2 - ‖y j‖ ^ 2) := by
    simp only [d, Pi.sub_apply, sub_mul, sum_sub_distrib, Pi.single_apply, ite_mul, one_mul,
      zero_mul, sum_ite_eq', Finset.mem_univ, if_true]
  have hD' := hD
  simp only [D, hs, hd, inner_sub_right, real_inner_self_eq_norm_sq] at hD'
  unfold obj
  rw [norm_sub_sq_real, real_inner_comm]
  linarith

/-- Averaging the ball inequalities: every point of the intersection lies within squared
distance `aᵀλ + λᵀGλ` of `∑ λᵢ yᵢ`. -/
theorem dist_bary_sq_le (y : I → V) (R : I → ℝ) {w : I → ℝ} (hw : w ∈ stdSimplex ℝ I) {u : V}
    (hu : ∀ i, dist u (y i) ≤ R i) : dist u (bary y w) ^ 2 ≤ obj y R w := by
  have h1 : ∑ i, w i * ‖u - y i‖ ^ 2 ≤ ∑ i, w i * R i ^ 2 := by
    apply sum_le_sum
    intro i _
    apply mul_le_mul_of_nonneg_left _ (hw.1 i)
    rw [← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg (hu i) 2
  have h2 : ∑ i, w i * ‖u - y i‖ ^ 2 =
      ‖u‖ ^ 2 - 2 * ⟪u, bary y w⟫ + ∑ i, w i * ‖y i‖ ^ 2 := by
    have e1 : ∑ i, w i * ‖u - y i‖ ^ 2 = ∑ i, w i * ‖u‖ ^ 2 - 2 * ∑ i, w i * ⟪u, y i⟫
        + ∑ i, w i * ‖y i‖ ^ 2 := by
      rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [norm_sub_sq_real]
      ring
    rw [e1, ← sum_mul, sum_simplex hw, one_mul, inner_bary]
  rw [dist_eq_norm, norm_sub_sq_real]
  unfold obj
  simp only [mul_sub, sum_sub_distrib]
  linarith

/-- `2 (∑ λᵢ ‖zᵢ‖² - ‖∑ λᵢ zᵢ‖²) = ∑ᵢⱼ λᵢ λⱼ ‖zᵢ - zⱼ‖²` on the simplex. -/
theorem var_pairs (z : I → V) {w : I → ℝ} (hw : ∑ i, w i = 1) :
    2 * var z w = ∑ i, ∑ j, w i * w j * ‖z i - z j‖ ^ 2 := by
  unfold var
  rw [norm_bary_sq]
  simp only [norm_sub_sq_real, mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  have e1 : ∑ i, ∑ j, w i * w j * ‖z i‖ ^ 2 = ∑ i, w i * ‖z i‖ ^ 2 := by
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_mul, ← mul_sum, hw, mul_one]
  have e2 : ∑ i, ∑ j, w i * w j * ‖z j‖ ^ 2 = ∑ j, w j * ‖z j‖ ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_mul, ← sum_mul, hw, one_mul]
  have e3 : ∑ i, ∑ j, w i * w j * (2 * ⟪z i, z j⟫) = 2 * ∑ i, ∑ j, w i * w j * ⟪z i, z j⟫ := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [e1, e2, e3]
  ring

theorem var_nonneg_pairs (z : I → V) {w : I → ℝ} (hw : w ∈ stdSimplex ℝ I) : 0 ≤ var z w := by
  have h := var_pairs z (sum_simplex hw)
  have : 0 ≤ ∑ i, ∑ j, w i * w j * ‖z i - z j‖ ^ 2 :=
    sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (hw.1 i) (hw.1 j)) (sq_nonneg _)
  linarith

theorem var_sub_const (z : I → V) (c : V) {w : I → ℝ} (hw : ∑ i, w i = 1) :
    var (fun i => z i - c) w = var z w := by
  have h1 := var_pairs z hw
  have h2 := var_pairs (fun i => z i - c) hw
  simp only [sub_sub_sub_cancel_right] at h2
  linarith

/-- The weighted mean squared distance to any point dominates the variance. -/
theorem var_le (z : I → V) (q : V) {w : I → ℝ} (hw : w ∈ stdSimplex ℝ I) :
    var z w ≤ ∑ i, w i * ‖z i - q‖ ^ 2 := by
  rw [← var_sub_const z q (sum_simplex hw)]
  unfold var
  linarith [sq_nonneg ‖bary (fun i => z i - q) w‖]

end Simplex

section Kirszbraun
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {I : Type*} [Fintype I]

/-- The objective is nonnegative for data satisfying the Lipschitz bound, with radii
`Rₐ = L ‖xₐ - q‖`. This is the inequality behind Kirszbraun's theorem. -/
theorem obj_nonneg (x : I → E) (y : I → F) {L : ℝ}
    (h : ∀ a b, dist (y a) (y b) ≤ L * dist (x a) (x b)) (q : E) {w : I → ℝ}
    (hw : w ∈ stdSimplex ℝ I) : 0 ≤ obj y (fun a => L * dist (x a) q) w := by
  rw [obj_eq_var]
  have hx := var_le x q hw
  have hpx := var_pairs x (sum_simplex hw)
  have hpy := var_pairs y (sum_simplex hw)
  have hpair : ∑ i, ∑ j, w i * w j * ‖y i - y j‖ ^ 2 ≤
      L ^ 2 * ∑ i, ∑ j, w i * w j * ‖x i - x j‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    have hy : ‖y i - y j‖ ^ 2 ≤ L ^ 2 * ‖x i - x j‖ ^ 2 := by
      rw [← mul_pow, ← dist_eq_norm, ← dist_eq_norm]
      exact pow_le_pow_left₀ dist_nonneg (h i j) 2
    have hww := mul_nonneg (hw.1 i) (hw.1 j)
    nlinarith
  have hR : ∑ i, w i * (L * dist (x i) q) ^ 2 = L ^ 2 * ∑ i, w i * ‖x i - q‖ ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by rw [dist_eq_norm]; ring
  rw [hR]
  have := mul_le_mul_of_nonneg_left hx (sq_nonneg L)
  nlinarith

theorem obj_continuous {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (y : I → V) (R : I → ℝ) : Continuous (obj y R) := by
  unfold obj bary
  fun_prop

theorem exists_minimizer {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Nonempty I]
    (y : I → V) (R : I → ℝ) : ∃ w ∈ stdSimplex ℝ I, IsMinOn (obj y R) (stdSimplex ℝ I) w := by
  classical
  obtain ⟨i⟩ := ‹Nonempty I›
  exact (isCompact_stdSimplex I).exists_isMinOn ⟨_, single_mem_stdSimplex ℝ i⟩
    (obj_continuous y R).continuousOn

/-- **Kirszbraun's theorem for finite data, one point.** If `‖yₐ - y_b‖ ≤ L ‖xₐ - x_b‖` for all
`a, b`, then for every `q` the balls `B̄(yₐ, L ‖xₐ - q‖)` have a common point. No dimension
assumption is needed, and `q` may coincide with some `xₐ`. -/
theorem kirszbraun_point (x : I → E) (y : I → F) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ a b, dist (y a) (y b) ≤ L * dist (x a) (x b)) (q : E) :
    (⋂ a, closedBall (y a) (L * dist (x a) q)).Nonempty := by
  rcases isEmpty_or_nonempty I with hI | hI
  · exact ⟨0, mem_iInter.mpr fun a => hI.elim a⟩
  obtain ⟨w, hw, hmin⟩ := exists_minimizer y (fun a => L * dist (x a) q)
  refine ⟨bary y w, mem_iInter.mpr fun a => ?_⟩
  have h1 := first_order y _ hw hmin a
  have h0 := obj_nonneg x y h q hw
  beta_reduce at h1
  rw [mem_closedBall, dist_comm, dist_eq_norm]
  have hR : 0 ≤ L * dist (x a) q := mul_nonneg hL dist_nonneg
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hR two_ne_zero).mp (by linarith)

/-- Finite stage of the extension: the data extend to any finite set of further points. -/
theorem extend_finset (x : I → E) (y : I → F) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ a b, dist (y a) (y b) ≤ L * dist (x a) (x b)) (T : Finset E) :
    ∃ g : E → F, (∀ a, g (x a) = y a) ∧
      ∀ s s', (s ∈ T ∨ s ∈ range x) → (s' ∈ T ∨ s' ∈ range x) →
        dist (g s) (g s') ≤ L * dist s s' := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    let g : E → F := fun p => if hp : ∃ a, x a = p then y hp.choose else 0
    have hg : ∀ a, g (x a) = y a := by
      intro a
      have hp : ∃ b, x b = x a := ⟨a, rfl⟩
      have e : g (x a) = y hp.choose := dif_pos hp
      rw [e]
      have := h hp.choose a
      rw [hp.choose_spec, dist_self, mul_zero] at this
      exact dist_le_zero.mp this
    refine ⟨g, hg, ?_⟩
    intro s s' hs hs'
    simp only [Finset.not_mem_empty, false_or] at hs hs'
    obtain ⟨a, rfl⟩ := hs
    obtain ⟨b, rfl⟩ := hs'
    rw [hg, hg]
    exact h a b
  | @insert p T _ ih =>
    obtain ⟨g, hg, hgL⟩ := ih
    have hmem : ∀ s, (s ∈ insert p T ∨ s ∈ range x) ↔ s = p ∨ (s ∈ T ∨ s ∈ range x) := by
      intro s
      rw [Finset.mem_insert, or_assoc]
    by_cases hpS : p ∈ T ∨ p ∈ range x
    · have hsub : ∀ s, (s ∈ insert p T ∨ s ∈ range x) → (s ∈ T ∨ s ∈ range x) := by
        intro s hs
        rcases (hmem s).mp hs with rfl | hs
        · exact hpS
        · exact hs
      exact ⟨g, hg, fun s s' hs hs' => hgL s s' (hsub s hs) (hsub s' hs')⟩
    · let S : Finset E := T ∪ univ.image x
      have hS : ∀ s, s ∈ S ↔ (s ∈ T ∨ s ∈ range x) := by
        intro s
        simp [S, Set.mem_range]
      obtain ⟨u, hu⟩ := kirszbraun_point (fun s : S => (s : E))
        (fun s => g s) hL (fun a b => hgL a b ((hS a).mp a.2) ((hS b).mp b.2)) p
      rw [mem_iInter] at hu
      let g' := Function.update g p u
      have hne : ∀ s, (s ∈ T ∨ s ∈ range x) → g' s = g s := fun s hs =>
        Function.update_of_ne (by rintro rfl; exact hpS hs) _ _
      have hxS : ∀ a, x a ∈ T ∨ x a ∈ range x := fun a => Or.inr ⟨a, rfl⟩
      have hup : g' p = u := Function.update_self _ _ _
      refine ⟨g', fun a => (hne _ (hxS a)).trans (hg a), fun s s' hs hs' => ?_⟩
      rcases (hmem s).mp hs with rfl | hs2 <;> rcases (hmem s').mp hs' with rfl | hs2'
      · simp
      · rw [hup, hne s' hs2', dist_comm s]
        exact mem_closedBall.mp (hu ⟨s', (hS s').mpr hs2'⟩)
      · rw [hup, hne s hs2, dist_comm (g s)]
        exact mem_closedBall.mp (hu ⟨s, (hS s).mpr hs2⟩)
      · rw [hne s hs2, hne s' hs2']
        exact hgL s s' hs2 hs2'

/-- **Global extension.** Finite `L`-Lipschitz data from a real inner product space into a
finite-dimensional real inner product space extend to an `L`-Lipschitz map on the whole space.
The proof combines the finite stage with compactness of a product of closed balls. -/
theorem extend [FiniteDimensional ℝ F] (x : I → E) (y : I → F) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ a b, dist (y a) (y b) ≤ L * dist (x a) (x b)) :
    ∃ f : E → F, (∀ u v, dist (f u) (f v) ≤ L * dist u v) ∧ ∀ a, f (x a) = y a := by
  classical
  rcases isEmpty_or_nonempty I with hI | ⟨⟨a0⟩⟩
  · exact ⟨fun _ => 0, fun u v => by simpa using mul_nonneg hL dist_nonneg,
      fun a => hI.elim a⟩
  let s : Set (E → F) := Set.pi univ (fun p => closedBall (y a0) (L * dist p (x a0)))
  have hs : IsCompact s := isCompact_univ_pi (fun p => isCompact_closedBall _ _)
  let t : (E × E) ⊕ I → Set (E → F) := fun k => match k with
    | Sum.inl uv => {f | dist (f uv.1) (f uv.2) ≤ L * dist uv.1 uv.2}
    | Sum.inr a => {f | f (x a) = y a}
  have ht : ∀ k, IsClosed (t k) := by
    rintro (uv | a)
    · exact isClosed_le ((continuous_apply uv.1).dist (continuous_apply uv.2)) continuous_const
    · exact isClosed_eq (continuous_apply _) continuous_const
  suffices key : ∀ U : Finset ((E × E) ⊕ I), (s ∩ ⋂ k ∈ U, t k).Nonempty by
    obtain ⟨f, -, hf⟩ := hs.inter_iInter_nonempty t ht key
    rw [mem_iInter] at hf
    exact ⟨f, fun u v => hf (Sum.inl (u, v)), fun a => hf (Sum.inr a)⟩
  intro U
  let pts : (E × E) ⊕ I → Finset E := fun k => match k with
    | Sum.inl uv => {uv.1, uv.2}
    | Sum.inr _ => ∅
  let T : Finset E := U.biUnion pts
  obtain ⟨g, hg, hgL⟩ := extend_finset x y hL h T
  let P : E → Prop := fun p => p ∈ T ∨ p ∈ range x
  have hxS : ∀ a, P (x a) := fun a => Or.inr ⟨a, rfl⟩
  refine ⟨fun p => if P p then g p else y a0, ?_, ?_⟩
  · intro p _
    simp only [mem_closedBall]
    split_ifs with hp
    · rw [← hg a0]
      exact hgL p (x a0) hp (hxS a0)
    · rw [dist_self]
      exact mul_nonneg hL dist_nonneg
  · simp only [mem_iInter]
    intro k hk
    rcases k with uv | a
    · have hu : P uv.1 := Or.inl (mem_biUnion.mpr ⟨_, hk, by simp [pts]⟩)
      have hv : P uv.2 := Or.inl (mem_biUnion.mpr ⟨_, hk, by simp [pts]⟩)
      show dist (if P uv.1 then g uv.1 else y a0) (if P uv.2 then g uv.2 else y a0) ≤
        L * dist uv.1 uv.2
      rw [if_pos hu, if_pos hv]
      exact hgL _ _ hu hv
    · show (if P (x a) then g (x a) else y a0) = y a
      rw [if_pos (hxS a)]
      exact hg a

end Kirszbraun

section Minimax
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {I : Type*} [Fintype I]

/-- `f` is `L`-Lipschitz on the whole input space and reproduces the labels. -/
def Admissible (x : I → E) (y : I → F) (L : ℝ) (f : E → F) : Prop :=
  (∀ u v, dist (f u) (f v) ≤ L * dist u v) ∧ ∀ a, f (x a) = y a

/-- The pointwise set `K_q = ⋂ₐ B̄(yₐ, L d(xₐ, q))`. -/
def feasible (x : I → E) (y : I → F) (L : ℝ) (q : E) : Set F :=
  ⋂ a, closedBall (y a) (L * dist (x a) q)

/-- One center `z` is within squared distance `B` of every point of `K`. -/
def Covers (K : Set F) (B : ℝ) : Prop := ∃ z : F, ∀ u ∈ K, dist u z ^ 2 ≤ B

/-- Squared Chebyshev radius `min_z max_{u ∈ K} ‖u - z‖²`. -/
def chebSq (K : Set F) : ℝ := sInf {B | Covers K B}

/-- One prediction `z` at `q` has squared error at most `B` against every admissible map. -/
def Guarantees (x : I → E) (y : I → F) (L : ℝ) (q : E) (B : ℝ) : Prop :=
  ∃ z : F, ∀ f, Admissible x y L f → dist (f q) z ^ 2 ≤ B

/-- The squared minimax error `B_L(q) = inf_z sup_f ‖f(q) - z‖²` over admissible maps `f`. -/
def minimaxSq (x : I → E) (y : I → F) (L : ℝ) (q : E) : ℝ := sInf {B | Guarantees x y L q B}

/-- Every admissible value at `q` lies in `K_q`. -/
theorem value_mem {x : I → E} {y : I → F} {L : ℝ} {f : E → F} (hf : Admissible x y L f)
    (q : E) : f q ∈ feasible x y L q := by
  refine mem_iInter.mpr fun a => ?_
  rw [mem_closedBall, ← hf.2 a]
  exact hf.1 q (x a) |>.trans (by rw [dist_comm])

/-- **Kirszbraun identifies the pointwise feasible set.** For compatible data, the values at `q`
of `L`-Lipschitz maps on the whole space reproducing the labels are exactly `K_q`. -/
theorem values_eq [FiniteDimensional ℝ F] (x : I → E) (y : I → F) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ a b, dist (y a) (y b) ≤ L * dist (x a) (x b)) (q : E) :
    {u | ∃ f, Admissible x y L f ∧ f q = u} = feasible x y L q := by
  ext u
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact value_mem hf q
  · intro hu
    rw [feasible, mem_iInter] at hu
    let x' : Option I → E := fun k => k.elim q x
    let y' : Option I → F := fun k => k.elim u y
    have h' : ∀ a b, dist (y' a) (y' b) ≤ L * dist (x' a) (x' b) := by
      rintro (_ | a) (_ | b)
      · simp [x', y']
      · show dist u (y b) ≤ L * dist q (x b)
        rw [dist_comm q]
        exact mem_closedBall.mp (hu b)
      · show dist (y a) u ≤ L * dist (x a) q
        rw [dist_comm]
        exact mem_closedBall.mp (hu a)
      · exact h a b
    obtain ⟨f, hfL, hfx⟩ := extend x' y' hL h'
    exact ⟨f, ⟨hfL, fun a => hfx (some a)⟩, hfx none⟩

theorem guarantees_iff [FiniteDimensional ℝ F] (x : I → E) (y : I → F) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ a b, dist (y a) (y b) ≤ L * dist (x a) (x b)) (q : E) (B : ℝ) :
    Guarantees x y L q B ↔ Covers (feasible x y L q) B := by
  rw [← values_eq x y hL h q]
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z, by rintro _ ⟨f, hf, rfl⟩; exact hz f hf⟩
  · rintro ⟨z, hz⟩
    exact ⟨z, fun f hf => hz _ ⟨f, hf, rfl⟩⟩

/-- The guarantees at `q` are the coverings of the ball intersection `K_q`. -/
theorem guarantees_eq [FiniteDimensional ℝ F] (x : I → E) (y : I → F) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ a b, dist (y a) (y b) ≤ L * dist (x a) (x b)) (q : E) :
    {B | Guarantees x y L q B} = {B | Covers (feasible x y L q) B} := by
  ext B
  exact guarantees_iff x y hL h q B

/-- The squared minimax error over `L`-Lipschitz maps equals the squared Chebyshev radius of
`K_q`. -/
theorem minimaxSq_eq [FiniteDimensional ℝ F] (x : I → E) (y : I → F) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ a b, dist (y a) (y b) ≤ L * dist (x a) (x b)) (q : E) :
    minimaxSq x y L q = chebSq (feasible x y L q) := by
  unfold minimaxSq chebSq
  rw [guarantees_eq x y hL h q]

theorem feasible_nonempty (x : I → E) (y : I → F) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ a b, dist (y a) (y b) ≤ L * dist (x a) (x b)) (q : E) :
    (feasible x y L q).Nonempty := kirszbraun_point x y hL h q

end Minimax

section Normal
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {I : Type*} [Fintype I]

/-- The intersection `⋂ᵢ B̄(yᵢ, Rᵢ)`. -/
def balls (y : I → F) (R : I → ℝ) : Set F := ⋂ i, closedBall (y i) (R i)

theorem feasible_eq_balls {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : I → E) (y : I → F) (L : ℝ) (q : E) :
    feasible x y L q = balls y (fun a => L * dist (x a) q) := rfl

theorem quad_eq_fun (y : I → F) (R : I → ℝ) : quad y R = obj y R := funext (quad_eq y R)

/-- The minimum `M` of Lemma `lem:normal` exists. -/
theorem normal_exists [Nonempty I] (y : I → F) (R : I → ℝ) :
    ∃ M, IsLeast (quad y R '' stdSimplex ℝ I) M := by
  obtain ⟨w, hw, hmin⟩ := exists_minimizer y R
  refine ⟨quad y R w, ⟨w, hw, rfl⟩, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  rw [quad_eq_fun]
  exact hmin hv

/-- A minimizing weight vector and its first order conditions. -/
theorem normal_witness {y : I → F} {R : I → ℝ} {M : ℝ}
    (hM : IsLeast (quad y R '' stdSimplex ℝ I) M) :
    ∃ w ∈ stdSimplex ℝ I, obj y R w = M ∧ ∀ i, M ≤ R i ^ 2 - ‖y i - bary y w‖ ^ 2 := by
  obtain ⟨w, hw, hwM⟩ := hM.1
  rw [quad_eq_fun] at hwM
  have hmin : IsMinOn (obj y R) (stdSimplex ℝ I) w := by
    intro v hv
    rw [hwM, ← quad_eq_fun]
    exact hM.2 ⟨v, hv, rfl⟩
  exact ⟨w, hw, hwM, fun i => hwM ▸ first_order y R hw hmin i⟩

/-- **Lemma `lem:normal`, first part: `B ≤ M`.** The center `∑ λᵢ yᵢ` at a minimizer covers
the ball intersection with squared radius `M`. -/
theorem normal_upper {y : I → F} {R : I → ℝ} {M : ℝ}
    (hM : IsLeast (quad y R '' stdSimplex ℝ I) M) : Covers (balls y R) M := by
  obtain ⟨w, hw, hwM, -⟩ := normal_witness hM
  refine ⟨bary y w, fun u hu => ?_⟩
  rw [balls, mem_iInter] at hu
  rw [← hwM]
  exact dist_bary_sq_le y R hw fun i => mem_closedBall.mp (hu i)

/-- `M ≥ 0` whenever the balls meet. -/
theorem normal_nonneg {y : I → F} {R : I → ℝ} {M : ℝ}
    (hM : IsLeast (quad y R '' stdSimplex ℝ I) M) (hK : (balls y R).Nonempty) : 0 ≤ M := by
  obtain ⟨z, hz⟩ := normal_upper hM
  obtain ⟨u, hu⟩ := hK
  exact (sq_nonneg _).trans (hz u hu)

/-- A unit vector orthogonal to a subspace of smaller dimension. -/
theorem exists_unit_orthogonal [FiniteDimensional ℝ F] (K : Submodule ℝ F)
    (h : Module.finrank ℝ K < Module.finrank ℝ F) :
    ∃ v : F, ‖v‖ = 1 ∧ ∀ u ∈ K, ⟪u, v⟫ = 0 := by
  have hsum := Submodule.finrank_add_finrank_orthogonal K
  have hne : Kᗮ ≠ ⊥ := by
    intro hb
    rw [hb, finrank_bot] at hsum
    omega
  obtain ⟨b, hb, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  refine ⟨‖b‖⁻¹ • b, ?_, fun u hu => ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hb0)]
  · rw [inner_smul_right, Submodule.inner_right_of_mem_orthogonal hu hb, mul_zero]

/-- Two antipodal points about `c` force squared radius at least `h²`. -/
theorem antipodal_le {c v z : F} (hv : ‖v‖ = 1) (h B : ℝ) (h1 : dist (c + h • v) z ^ 2 ≤ B)
    (h2 : dist (c - h • v) z ^ 2 ≤ B) : h ^ 2 ≤ B := by
  rw [dist_eq_norm] at h1 h2
  rw [show c + h • v - z = (c - z) + h • v by abel] at h1
  rw [show c - h • v - z = (c - z) - h • v by abel] at h2
  rw [norm_add_sq_real] at h1
  rw [norm_sub_sq_real] at h2
  rw [norm_smul, Real.norm_eq_abs, hv, mul_one, sq_abs] at h1 h2
  nlinarith [sq_nonneg ‖c - z‖]

/-- Moving orthogonally to `c - y` by `h • v` adds `h²` to the squared distance. -/
theorem dist_orth_sq {c y v : F} (hv : ‖v‖ = 1) (ho : ⟪c - y, v⟫ = 0) (h : ℝ) :
    dist (c + h • v) y ^ 2 = ‖c - y‖ ^ 2 + h ^ 2 := by
  rw [dist_eq_norm, show c + h • v - y = (c - y) + h • v by abel, norm_add_sq_real,
    inner_smul_right, ho, norm_smul, Real.norm_eq_abs, hv]
  simp [sq_abs]

theorem bary_sub_mem_vectorSpan (y : I → F) {w : I → ℝ} (hw : ∑ i, w i = 1) (i : I) :
    bary y w - y i ∈ vectorSpan ℝ (range y) := by
  have e : bary y w - y i = ∑ j, w j • (y j - y i) := by
    simp only [bary, smul_sub, sum_sub_distrib, ← sum_smul, hw, one_smul]
  rw [e]
  exact Submodule.sum_mem _ fun j _ =>
    Submodule.smul_mem _ _ (vsub_mem_vectorSpan ℝ (mem_range_self j) (mem_range_self i))

/-- **Lemma `lem:normal`, equality.** If the affine span of the labels has dimension smaller
than that of the response space and the balls meet, then `M` is the least squared covering
radius, so `B = M`. -/
theorem normal_least [FiniteDimensional ℝ F] {y : I → F} {R : I → ℝ} {M : ℝ}
    (hM : IsLeast (quad y R '' stdSimplex ℝ I) M)
    (hdim : Module.finrank ℝ (vectorSpan ℝ (range y)) < Module.finrank ℝ F)
    (hK : (balls y R).Nonempty) : IsLeast {B | Covers (balls y R) B} M := by
  refine ⟨normal_upper hM, ?_⟩
  rintro B ⟨z, hz⟩
  obtain ⟨w, hw, -, hfo⟩ := normal_witness hM
  obtain ⟨v, hv, hvo⟩ := exists_unit_orthogonal _ hdim
  have h0 := normal_nonneg hM hK
  obtain ⟨u0, hu0⟩ := hK
  rw [balls, mem_iInter] at hu0
  have hR : ∀ i, 0 ≤ R i := fun i => dist_nonneg.trans (mem_closedBall.mp (hu0 i))
  have hmem : ∀ t : ℝ, t ^ 2 = M → bary y w + t • v ∈ balls y R := by
    intro t ht
    rw [balls, mem_iInter]
    intro i
    rw [mem_closedBall]
    have ho := hvo _ (bary_sub_mem_vectorSpan y (sum_simplex hw) i)
    have hd := dist_orth_sq hv ho t
    have hf := hfo i
    rw [← norm_neg, neg_sub] at hf
    exact (pow_le_pow_iff_left₀ dist_nonneg (hR i) two_ne_zero).mp (by linarith)
  have hs := Real.sq_sqrt h0
  have hp := hz _ (hmem (Real.sqrt M) hs)
  have hm := hz _ (hmem (-Real.sqrt M) (by rw [neg_sq]; exact hs))
  rw [neg_smul, ← sub_eq_add_neg] at hm
  have := antipodal_le hv (Real.sqrt M) B hp hm
  rwa [hs] at this

/-- `chebSq` of the ball intersection is at most `M` (Lemma `lem:normal`, `B ≤ M`). -/
theorem chebSq_le {y : I → F} {R : I → ℝ} {M : ℝ}
    (hM : IsLeast (quad y R '' stdSimplex ℝ I) M) (hK : (balls y R).Nonempty) :
    chebSq (balls y R) ≤ M := by
  refine csInf_le ⟨0, ?_⟩ (normal_upper hM)
  rintro B ⟨z, hz⟩
  obtain ⟨u, hu⟩ := hK
  exact (sq_nonneg _).trans (hz u hu)

theorem chebSq_eq [FiniteDimensional ℝ F] {y : I → F} {R : I → ℝ} {M : ℝ}
    (hM : IsLeast (quad y R '' stdSimplex ℝ I) M)
    (hdim : Module.finrank ℝ (vectorSpan ℝ (range y)) < Module.finrank ℝ F)
    (hK : (balls y R).Nonempty) : chebSq (balls y R) = M :=
  (normal_least hM hdim hK).csInf_eq

end Normal

end
end VCC.Euclid
