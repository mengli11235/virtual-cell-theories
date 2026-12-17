import EuclidCore

/-!
# The vector best case (Proposition `prop:hull`) and the finite inverse criterion
(Proposition `prop:gram`)

The squared minimax error `minimaxSq` is over all `L`-Lipschitz maps from the input inner
product space into a finite-dimensional response space `F`. A table has queries `q g`, slopes
`L j` with least slope `Lmin`, labels of diameter at most `2H`, and one offset `b j` per column.
-/

namespace VCC.Euclid
noncomputable section
open Finset Set Metric Matrix
open scoped RealInnerProductSpace
set_option linter.unusedSectionVars false

section Embed
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- A linear isometry from any inner product space of no larger finite dimension into `F`. -/
theorem exists_linearIsometry {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] (h : Module.finrank ℝ W ≤ Module.finrank ℝ F) :
    Nonempty (W →ₗᵢ[ℝ] F) := by
  let bW := stdOrthonormalBasis ℝ W
  let bF := stdOrthonormalBasis ℝ F
  let e : Fin (Module.finrank ℝ W) → F := fun m => bF (Fin.castLE h m)
  have he : Orthonormal ℝ e := bF.orthonormal.comp _ (Fin.castLE_injective h)
  let f : W →ₗ[ℝ] F :=
    { toFun := fun w => ∑ m, ⟪bW m, w⟫ • e m
      map_add' := fun u v => by simp only [inner_add_right, add_smul, sum_add_distrib]
      map_smul' := fun c u => by
        simp only [inner_smul_right, MulAction.mul_smul, smul_sum, RingHom.id_apply] }
  refine ⟨f.isometryOfInner fun u v => ?_⟩
  show ⟪∑ m, ⟪bW m, u⟫ • e m, ∑ m, ⟪bW m, v⟫ • e m⟫ = ⟪u, v⟫
  rw [he.inner_sum, ← bW.sum_inner_mul_inner u v]
  refine sum_congr rfl fun m _ => ?_
  rw [conj_trivial, real_inner_comm u]

/-- A finite family of vectors in any real inner product space has a copy in `F` with the same
inner products, as soon as its span is not larger than `F`. The copy spans no more. -/
theorem exists_copy {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {I : Type*}
    [Fintype I] (v : I → V)
    (h : Module.finrank ℝ (Submodule.span ℝ (range v)) ≤ Module.finrank ℝ F) :
    ∃ y : I → F, (∀ i j, ⟪y i, y j⟫ = ⟪v i, v j⟫) ∧
      Module.finrank ℝ (Submodule.span ℝ (range y)) ≤
        Module.finrank ℝ (Submodule.span ℝ (range v)) := by
  haveI : FiniteDimensional ℝ (Submodule.span ℝ (range v)) :=
    FiniteDimensional.span_of_finite ℝ (finite_range v)
  obtain ⟨φ⟩ := exists_linearIsometry (F := F) h
  let v' : I → Submodule.span ℝ (range v) := fun i =>
    ⟨v i, Submodule.subset_span (mem_range_self i)⟩
  refine ⟨fun i => φ (v' i), fun i j => ?_, ?_⟩
  · rw [φ.inner_map_map]
    rfl
  · have hle : Submodule.span ℝ (range fun i => φ (v' i)) ≤ LinearMap.range φ.toLinearMap := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨v' i, rfl⟩
    exact (Submodule.finrank_mono hle).trans (LinearMap.finrank_range_le _)

theorem dist_eq_of_inner {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {I : Type*}
    {y : I → F} {v : I → V} (h : ∀ i j, ⟪y i, y j⟫ = ⟪v i, v j⟫) (i j : I) :
    dist (y i) (y j) = dist (v i) (v j) := by
  refine (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).mp ?_
  rw [dist_eq_norm, dist_eq_norm, norm_sub_sq_real, norm_sub_sq_real,
    ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, h, h, h]

end Embed

section Bridge
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable {I : Type*} [Fintype I]

/-- **Kirszbraun plus Lemma `lem:normal`.** For compatible data whose affine span is smaller
than the response space, the squared minimax error over `L`-Lipschitz maps is attained and equals
the minimum `M` of `aᵀλ + λᵀGλ` over the simplex, with `Rₐ = L d(xₐ, q)`. -/
theorem minimax_isLeast (x : I → E) (y : I → F) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ a b, dist (y a) (y b) ≤ L * dist (x a) (x b)) (q : E)
    (hdim : Module.finrank ℝ (vectorSpan ℝ (range y)) < Module.finrank ℝ F) {M : ℝ}
    (hM : IsLeast (quad y (fun a => L * dist (x a) q) '' stdSimplex ℝ I) M) :
    IsLeast {B | Guarantees x y L q B} M := by
  rw [guarantees_eq x y hL h q, feasible_eq_balls]
  exact normal_least hM hdim (kirszbraun_point x y hL h q)

theorem minimax_eq (x : I → E) (y : I → F) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ a b, dist (y a) (y b) ≤ L * dist (x a) (x b)) (q : E)
    (hdim : Module.finrank ℝ (vectorSpan ℝ (range y)) < Module.finrank ℝ F) {M : ℝ}
    (hM : IsLeast (quad y (fun a => L * dist (x a) q) '' stdSimplex ℝ I) M) :
    minimaxSq x y L q = M :=
  (minimax_isLeast x y hL h q hdim hM).csInf_eq

/-- **Kirszbraun plus Lemma `lem:normal`, `B ≤ M`.** In any dimension, the squared minimax
error over `L`-Lipschitz maps is at most `M`. -/
theorem minimax_le (x : I → E) (y : I → F) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ a b, dist (y a) (y b) ≤ L * dist (x a) (x b)) (q : E) {M : ℝ}
    (hM : IsLeast (quad y (fun a => L * dist (x a) q) '' stdSimplex ℝ I) M) :
    minimaxSq x y L q ≤ M := by
  rw [minimaxSq_eq x y hL h q, feasible_eq_balls]
  exact chebSq_le hM (kirszbraun_point x y hL h q)

/-- With `N ≤ p` labels, the affine span is smaller than the response space. -/
theorem dim_of_card [Nonempty I] (hN : Fintype.card I ≤ Module.finrank ℝ F) (y : I → F) :
    Module.finrank ℝ (vectorSpan ℝ (range y)) < Module.finrank ℝ F := by
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card I = n + 1 :=
    Nat.exists_eq_succ_of_ne_zero Fintype.card_ne_zero
  have := finrank_vectorSpan_range_le ℝ y hn
  omega

/-- Larger pairwise distances lower the objective at every weight vector. -/
theorem quad_anti {V V' : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [NormedAddCommGroup V'] [InnerProductSpace ℝ V'] {y : I → V'} {y' : I → V} (h : ∀ i j, dist (y i) (y j) ≤ dist (y' i) (y' j)) (R : I → ℝ) {w : I → ℝ}
    (hw : w ∈ stdSimplex ℝ I) : quad y' R w ≤ quad y R w := by
  rw [quad_eq, quad_eq, obj_eq_var, obj_eq_var]
  have h1 := var_pairs y (sum_simplex hw)
  have h2 := var_pairs y' (sum_simplex hw)
  have : ∑ i, ∑ j, w i * w j * ‖y i - y j‖ ^ 2 ≤ ∑ i, ∑ j, w i * w j * ‖y' i - y' j‖ ^ 2 := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hw.1 i) (hw.1 j))
    rw [← dist_eq_norm, ← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg (h i j) 2
  linarith

end Bridge

section Hull
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable {I G J : Type*} [Fintype I]

/-- Label placements allowed in the table: diameter at most `2H` and compatibility with every
slope of the grid. -/
def Placed (x : I → E) (L : J → ℝ) (H : ℝ) (y : I → F) : Prop :=
  (∀ i h, dist (y i) (y h) ≤ 2 * H) ∧ ∀ j i h, dist (y i) (y h) ≤ L j * dist (x i) (x h)

theorem placed_min {x : I → E} {L : J → ℝ} {H Lmin : ℝ} (hmin : IsLeast (range L) Lmin)
    {y : I → F} (hy : Placed x L H y) (i h : I) :
    dist (y i) (y h) ≤ min (2 * H) (Lmin * dist (x i) (x h)) := by
  obtain ⟨j, hj⟩ := hmin.1
  exact le_min (hy.1 i h) (hj ▸ hy.2 j i h)

theorem placed_of_le {x : I → E} {L : J → ℝ} {H Lmin : ℝ} (hmin : IsLeast (range L) Lmin)
    {y : I → F} (hy : ∀ i h, dist (y i) (y h) ≤ min (2 * H) (Lmin * dist (x i) (x h))) :
    Placed x L H y := by
  refine ⟨fun i h => (hy i h).trans (min_le_left _ _), fun j i h => ?_⟩
  refine ((hy i h).trans (min_le_right _ _)).trans ?_
  exact mul_le_mul_of_nonneg_right (hmin.2 ⟨j, rfl⟩) dist_nonneg

theorem minimaxSq_of_isEmpty [IsEmpty I] (x : I → E) (y y' : I → F) (L : ℝ) (q : E) :
    minimaxSq x y L q = minimaxSq x y' L q := by
  have : ∀ f, Admissible x y L f ↔ Admissible x y' L f := by
    intro f
    simp only [Admissible, IsEmpty.forall_iff, and_true]
  unfold minimaxSq Guarantees
  simp_rw [this]

/-- **Proposition `prop:hull`, first part.** With `N ≤ p` labels, if the capped distances
`min {2H, Lmin d(xᵢ, xₕ)}` are Euclidean (realized by points `z` of some real inner product
space), one placement of the labels in `F` minimizes every squared minimax error of the table
simultaneously. -/
theorem hull_simultaneous (hN : Fintype.card I ≤ Module.finrank ℝ F) (x : I → E) (q : G → E)
    (L : J → ℝ) {Lmin H : ℝ} (hmin : IsLeast (range L) Lmin) (hL0 : 0 ≤ Lmin)
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (z : I → V)
    (hz : ∀ i h, dist (z i) (z h) = min (2 * H) (Lmin * dist (x i) (x h))) :
    ∃ ys : I → F, Placed x L H ys ∧
      (∀ i h, dist (ys i) (ys h) = min (2 * H) (Lmin * dist (x i) (x h))) ∧
      ∀ y : I → F, Placed x L H y → ∀ g j,
        minimaxSq x ys (L j) (q g) ≤ minimaxSq x y (L j) (q g) := by
  obtain ⟨ys, hys, -⟩ := exists_copy (F := F) z ((finrank_range_le_card z).trans hN)
  have hd : ∀ i h, dist (ys i) (ys h) = min (2 * H) (Lmin * dist (x i) (x h)) := fun i h =>
    (dist_eq_of_inner hys i h).trans (hz i h)
  have hP : Placed x L H ys := placed_of_le hmin fun i h => (hd i h).le
  refine ⟨ys, hP, hd, fun y hy g j => ?_⟩
  rcases isEmpty_or_nonempty I with hI | hI
  · exact (minimaxSq_of_isEmpty x ys y _ _).le
  have hLj : 0 ≤ L j := hL0.trans (hmin.2 ⟨j, rfl⟩)
  set R : I → ℝ := fun a => L j * dist (x a) (q g)
  obtain ⟨M, hM⟩ := normal_exists y R
  obtain ⟨Ms, hMs⟩ := normal_exists ys R
  rw [minimax_eq x y hLj (hy.2 j) (q g) (dim_of_card hN y) hM,
    minimax_eq x ys hLj (hP.2 j) (q g) (dim_of_card hN ys) hMs]
  obtain ⟨w, hw, rfl⟩ := hM.1
  exact (hMs.2 ⟨w, hw, rfl⟩).trans
    (quad_anti (fun i h => (placed_min hmin hy i h).trans (hd i h).ge) R hw)

/-- The convex hull of finitely many points is the image of the simplex. -/
theorem convexHull_eq_image (x : I → E) : convexHull ℝ (range x) = bary x '' stdSimplex ℝ I := by
  classical
  apply Set.Subset.antisymm
  · refine convexHull_min ?_ ?_
    · rintro _ ⟨i, rfl⟩
      exact ⟨Pi.single i 1, single_mem_stdSimplex ℝ i, bary_single x i⟩
    · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ a b ha hb hab
      refine ⟨a • u + b • v, convex_stdSimplex ℝ I hu hv ha hb hab, ?_⟩
      simp only [bary, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_smul, MulAction.mul_smul,
        sum_add_distrib, smul_sum]
  · rintro _ ⟨w, hw, rfl⟩
    exact (convex_convexHull ℝ _).sum_mem (fun i _ => hw.1 i) hw.2
      (fun i _ => subset_convexHull ℝ _ (mem_range_self i))

/-- `∑ λᵢ ‖xᵢ - q‖² - var x λ = ‖∑ λᵢ xᵢ - q‖²` on the simplex. -/
theorem sum_sub_var (x : I → E) (q : E) {w : I → ℝ} (hw : w ∈ stdSimplex ℝ I) :
    ∑ i, w i * ‖x i - q‖ ^ 2 - var x w = ‖bary x w - q‖ ^ 2 := by
  rw [← var_sub_const x q (sum_simplex hw)]
  have : bary (fun i => x i - q) w = bary x w - q := by
    simp only [bary, smul_sub, sum_sub_distrib, ← sum_smul, sum_simplex hw, one_smul]
  unfold var
  rw [this]
  ring

/-- **Proposition `prop:hull`, second part.** With `N ≤ p` labels and inactive cap
(`Lmin d(xᵢ, xₕ) ≤ 2H`), the least squared minimax error at slope `Lmin` over all allowed
placements is attained and equals `Lmin² d(q, conv {xᵢ})²`. -/
theorem hull_value [Nonempty I] (hN : Fintype.card I ≤ Module.finrank ℝ F) (x : I → E)
    (L : J → ℝ) {Lmin H : ℝ} (hmin : IsLeast (range L) Lmin) (hL0 : 0 ≤ Lmin)
    (hcap : ∀ i h, Lmin * dist (x i) (x h) ≤ 2 * H) (q : E) :
    IsLeast ((fun y => minimaxSq x y Lmin q) '' {y : I → F | Placed x L H y})
      (Lmin ^ 2 * infDist q (convexHull ℝ (range x)) ^ 2) := by
  set R : I → ℝ := fun a => Lmin * dist (x a) q
  set d := infDist q (convexHull ℝ (range x))
  -- for the scaled sites the objective is `Lmin² ‖∑ λᵢ xᵢ - q‖²`
  have hscaled : ∀ w ∈ stdSimplex ℝ I,
      quad (fun i => Lmin • x i) R w = Lmin ^ 2 * ‖bary x w - q‖ ^ 2 := by
    intro w hw
    rw [quad_eq, obj_eq_var, ← sum_sub_var x q hw]
    have hv : var (fun i => Lmin • x i) w = Lmin ^ 2 * var x w := by
      have h1 := var_pairs (fun i => Lmin • x i) (sum_simplex hw)
      have h2 := var_pairs x (sum_simplex hw)
      have : ∑ i, ∑ j, w i * w j * ‖Lmin • x i - Lmin • x j‖ ^ 2 =
          Lmin ^ 2 * ∑ i, ∑ j, w i * w j * ‖x i - x j‖ ^ 2 := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun j _ => ?_
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      simp only at h1
      rw [this, ← h2] at h1
      linarith
    rw [hv, mul_sub, mul_sum]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    simp only [R, dist_eq_norm]
    ring
  have hsc : ∀ i h, dist (Lmin • x i) (Lmin • x h) = Lmin * dist (x i) (x h) := by
    intro i h
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_nonneg hL0]
  -- the objective dominates `Lmin² ‖∑ λᵢ xᵢ - q‖²`
  have key : ∀ y : I → F, (∀ i h, dist (y i) (y h) ≤ Lmin * dist (x i) (x h)) →
      ∀ w ∈ stdSimplex ℝ I, Lmin ^ 2 * ‖bary x w - q‖ ^ 2 ≤ quad y R w := by
    intro y hy w hw
    rw [← hscaled w hw]
    exact quad_anti (fun i h => (hy i h).trans (hsc i h).ge) R hw
  have hlow : ∀ y : I → F, Placed x L H y → Lmin ^ 2 * d ^ 2 ≤ minimaxSq x y Lmin q := by
    intro y hy
    have hy' : ∀ i h, dist (y i) (y h) ≤ Lmin * dist (x i) (x h) := fun i h =>
      (placed_min hmin hy i h).trans (min_le_right _ _)
    obtain ⟨M, hM⟩ := normal_exists y R
    rw [minimax_eq x y hL0 hy' q (dim_of_card hN y) hM]
    obtain ⟨w, hw, rfl⟩ := hM.1
    refine le_trans ?_ (key y hy' w hw)
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have hmem : bary x w ∈ convexHull ℝ (range x) := by
      rw [convexHull_eq_image]
      exact ⟨w, hw, rfl⟩
    have := infDist_le_dist_of_mem (x := q) hmem
    rw [dist_comm, dist_eq_norm] at this
    exact pow_le_pow_left₀ infDist_nonneg this 2
  -- the scaled sites, copied into `F`, realize the bound
  obtain ⟨ys, hPs, hds, -⟩ := hull_simultaneous hN x (fun _ : Unit => q) L hmin hL0
    (fun i => Lmin • x i) (fun i h => by rw [hsc i h, min_eq_right (hcap i h)])
  have hd' : ∀ i h, dist (ys i) (ys h) = dist (Lmin • x i) (Lmin • x h) := by
    intro i h
    rw [hds i h, hsc i h, min_eq_right (hcap i h)]
  refine ⟨⟨ys, hPs, le_antisymm ?_ (hlow ys hPs)⟩, ?_⟩
  · have hys : ∀ i h, dist (ys i) (ys h) ≤ Lmin * dist (x i) (x h) := fun i h =>
      (hds i h).le.trans (min_le_right _ _)
    obtain ⟨M, hM⟩ := normal_exists ys R
    show minimaxSq x ys Lmin q ≤ _
    rw [minimax_eq x ys hL0 hys q (dim_of_card hN ys) hM]
    have hcomp : IsCompact (convexHull ℝ (range x)) := by
      rw [convexHull_eq_image]
      exact (isCompact_stdSimplex I).image (by unfold bary; fun_prop)
    have hne : (convexHull ℝ (range x)).Nonempty :=
      (range_nonempty x).mono (subset_convexHull ℝ _)
    obtain ⟨p, hp, hpd⟩ := hcomp.exists_infDist_eq_dist hne q
    rw [convexHull_eq_image] at hp
    obtain ⟨w, hw, rfl⟩ := hp
    refine (hM.2 ⟨w, hw, rfl⟩).trans (le_of_eq ?_)
    have e1 := quad_anti (fun i h => (hd' i h).le) R hw
    have e2 := quad_anti (fun i h => (hd' i h).ge) R hw
    rw [hscaled w hw] at e1 e2
    show quad ys R w = Lmin ^ 2 * d ^ 2
    rw [show d = dist q (bary x w) from hpd, dist_comm, dist_eq_norm]
    linarith
  · rintro _ ⟨y, hy, rfl⟩
    exact hlow y hy

end Hull

section GramAlgebra
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {I : Type*} [Fintype I]

theorem mulVec_gram (y : I → V) (w : I → ℝ) (i : I) : (gram y *ᵥ w) i = ⟪y i, bary y w⟫ := by
  rw [inner_bary]
  simp only [mulVec, dotProduct, gram]
  exact sum_congr rfl fun h _ => mul_comm _ _

theorem dot_gram (y : I → V) (w : I → ℝ) : w ⬝ᵥ (gram y *ᵥ w) = ‖bary y w‖ ^ 2 := by
  rw [norm_bary_sq]
  simp only [dotProduct, mulVec, gram, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem offset_dot (y : I → V) (R : I → ℝ) (w : I → ℝ) :
    offset y R ⬝ᵥ w = ∑ i, w i * (R i ^ 2 - ‖y i‖ ^ 2) := by
  simp only [dotProduct, offset, gram, real_inner_self_eq_norm_sq]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem offset_apply (y : I → V) (R : I → ℝ) (i : I) :
    offset y R i = R i ^ 2 - ‖y i‖ ^ 2 := by
  simp only [offset, gram, real_inner_self_eq_norm_sq]

theorem gram_posSemidef (y : I → V) : (gram y).PosSemidef := by
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    simp only [conjTranspose_apply, gram, star_trivial]
    exact real_inner_comm _ _
  · rw [star_trivial, dot_gram]
    positivity

theorem dist_sq_gram (y : I → V) (i h : I) :
    dist (y i) (y h) ^ 2 = gram y i i + gram y h h - 2 * gram y i h := by
  rw [dist_eq_norm, norm_sub_sq_real]
  simp only [gram, real_inner_self_eq_norm_sq]
  ring

/-- The first order conditions at a minimizer, in the matrix form of `eq:KKT`. -/
theorem kkt_of_min (y : I → V) (R : I → ℝ) {w : I → ℝ} (hw : w ∈ stdSimplex ℝ I)
    (hmin : IsMinOn (obj y R) (stdSimplex ℝ I) w) (i : I) :
    offset y R ⬝ᵥ w + 2 * (w ⬝ᵥ (gram y *ᵥ w)) ≤ offset y R i + 2 * (gram y *ᵥ w) i := by
  have h := first_order y R hw hmin i
  rw [offset_dot, dot_gram, offset_apply, mulVec_gram]
  unfold obj at h
  rw [norm_sub_sq_real] at h
  linarith

/-- Convexity: the conditions `eq:KKT` at a point of the simplex make it a minimizer. -/
theorem kkt_isMinOn (y : I → V) (R : I → ℝ) {w : I → ℝ}
    (hk : ∀ i, offset y R ⬝ᵥ w + 2 * (w ⬝ᵥ (gram y *ᵥ w)) ≤ offset y R i + 2 * (gram y *ᵥ w) i) :
    IsMinOn (quad y R) (stdSimplex ℝ I) w := by
  intro μ hμ
  simp only [mem_setOf_eq]
  rw [quad_eq, quad_eq]
  set c := bary y w
  have hl := obj_line y R w (μ - w) 1
  have e : w + (1 : ℝ) • (μ - w) = μ := by
    ext i
    simp
  rw [e, bary_sub] at hl
  have hk' : ∀ i, ∑ j, w j * (R j ^ 2 - ‖y j‖ ^ 2) + 2 * ‖c‖ ^ 2 ≤
      (R i ^ 2 - ‖y i‖ ^ 2) + 2 * ⟪y i, c⟫ := by
    intro i
    have := hk i
    rwa [offset_dot, dot_gram, offset_apply, mulVec_gram] at this
  have hsum : ∑ i, μ i * (∑ j, w j * (R j ^ 2 - ‖y j‖ ^ 2) + 2 * ‖c‖ ^ 2) ≤
      ∑ i, μ i * ((R i ^ 2 - ‖y i‖ ^ 2) + 2 * ⟪y i, c⟫) :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hk' i) (hμ.1 i)
  rw [← sum_mul, sum_simplex hμ, one_mul] at hsum
  have h1 : ∑ i, (μ - w) i * (R i ^ 2 - ‖y i‖ ^ 2) =
      ∑ i, μ i * (R i ^ 2 - ‖y i‖ ^ 2) - ∑ i, w i * (R i ^ 2 - ‖y i‖ ^ 2) := by
    simp only [Pi.sub_apply, sub_mul, sum_sub_distrib]
  have h2 : ⟪c, bary y μ - c⟫ = ∑ i, μ i * ⟪y i, c⟫ - ‖c‖ ^ 2 := by
    rw [inner_sub_right, inner_bary, real_inner_self_eq_norm_sq]
    simp only [real_inner_comm c]
  have h3 : ∑ i, μ i * ((R i ^ 2 - ‖y i‖ ^ 2) + 2 * ⟪y i, c⟫) =
      ∑ i, μ i * (R i ^ 2 - ‖y i‖ ^ 2) + 2 * ∑ i, μ i * ⟪y i, c⟫ := by
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h1, h2] at hl
  nlinarith [sq_nonneg ‖bary y μ - c‖]

end GramAlgebra

section Rank
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable {I : Type*} [Fintype I]

/-- The rank of the Gram matrix is the dimension of the span of the vectors. -/
theorem rank_gram (v : I → V) :
    (gram v).rank = Module.finrank ℝ (Submodule.span ℝ (range v)) := by
  let b := stdOrthonormalBasis ℝ V
  let A : Matrix (Fin (Module.finrank ℝ V)) I ℝ := fun k i => ⟪b k, v i⟫
  have hG : gram v = Aᵀ * A := by
    ext i h
    simp only [gram, Matrix.mul_apply, Matrix.transpose_apply, A]
    rw [← b.sum_inner_mul_inner (v i) (v h)]
    exact sum_congr rfl fun k _ => by rw [real_inner_comm (b k) (v i)]
  let T : V ≃ₗ[ℝ] (Fin (Module.finrank ℝ V) → ℝ) :=
    b.repr.toLinearEquiv.trans (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ V) → ℝ))
  have hcol : range A.col = (T : V →ₗ[ℝ] (Fin (Module.finrank ℝ V) → ℝ)) '' range v := by
    rw [← Set.range_comp]
    have : A.col = (T : V →ₗ[ℝ] (Fin (Module.finrank ℝ V) → ℝ)) ∘ v := by
      funext i k
      simp [Matrix.col, A, T, b.repr_apply_apply]
    rw [this]
  rw [hG, Matrix.rank_transpose_mul_self, Matrix.rank_eq_finrank_span_cols, hcol,
    Submodule.span_image, LinearEquiv.finrank_map_eq]

end Rank

theorem vectorSpan_le_span {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (s : Set F) :
    vectorSpan ℝ s ≤ Submodule.span ℝ s := by
  rw [vectorSpan, Submodule.span_le]
  rintro _ ⟨a, ha, b, hb, rfl⟩
  show a -ᵥ b ∈ _
  rw [vsub_eq_sub]
  exact sub_mem (Submodule.subset_span ha) (Submodule.subset_span hb)

section Gram
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
variable {I G J : Type*} [Fintype I]

/-- The labels `y` with offsets `b` realize the relative squared error table `w`: labels of
diameter at most `2H`, data of an `L j`-Lipschitz map for every slope, and
`B_{L j}(q g) = w g j - b j` in every cell. -/
def Realizes (x : I → E) (q : G → E) (L : J → ℝ) (H : ℝ) (w : G → J → ℝ) (y : I → F)
    (b : J → ℝ) : Prop :=
  (∀ i h, dist (y i) (y h) ≤ 2 * H) ∧ (∀ j, ∃ f, Admissible x y (L j) f) ∧
    ∀ g j, minimaxSq x y (L j) (q g) = w g j - b j

/-- `a^{gj}_i = L_j² d(x_i, q_g)² - G_ii`. -/
def coef (x : I → E) (q : G → E) (L : J → ℝ) (Gm : Matrix I I ℝ) (g : G) (j : J) : I → ℝ :=
  fun i => L j ^ 2 * dist (x i) (q g) ^ 2 - Gm i i

/-- The constraints `eq:gram`, `eq:KKT` and `eq:val` of Proposition `prop:gram`. -/
def Criterion (x : I → E) (q : G → E) (L : J → ℝ) (H Lmin : ℝ) (w : G → J → ℝ)
    (Gm : Matrix I I ℝ) (b : J → ℝ) (lam : G → J → I → ℝ) : Prop :=
  Gm.PosSemidef ∧ Gm *ᵥ (fun _ => (1 : ℝ)) = 0 ∧
  (∀ i h, Gm i i + Gm h h - 2 * Gm i h ≤ min (4 * H ^ 2) (Lmin ^ 2 * dist (x i) (x h) ^ 2)) ∧
  (∀ g j, lam g j ∈ stdSimplex ℝ I) ∧
  (∀ g j i, coef x q L Gm g j ⬝ᵥ lam g j + 2 * (lam g j ⬝ᵥ (Gm *ᵥ lam g j)) ≤
      coef x q L Gm g j i + 2 * (Gm *ᵥ lam g j) i) ∧
  ∀ g j, w g j - b j = coef x q L Gm g j ⬝ᵥ lam g j + lam g j ⬝ᵥ (Gm *ᵥ lam g j)

theorem coef_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (x : I → E)
    (q : G → E) (L : J → ℝ) (y : I → V) (g : G) (j : J) :
    coef x q L (gram y) g j = offset y (fun a => L j * dist (x a) (q g)) := by
  funext i
  simp only [coef, offset, mul_pow]

/-- Criterion to realization, for labels with the prescribed Gram matrix. -/
theorem realizes_of_gram (x : I → E) (q : G → E) (L : J → ℝ) {H Lmin : ℝ} (hH : 0 ≤ H)
    (hmin : IsLeast (range L) Lmin) (hL0 : 0 ≤ Lmin) (w : G → J → ℝ) {y : I → F}
    (hdim : Module.finrank ℝ (vectorSpan ℝ (range y)) < Module.finrank ℝ F) {b : J → ℝ}
    {lam : G → J → I → ℝ} (hc : Criterion x q L H Lmin w (gram y) b lam) :
    Realizes x q L H w y b := by
  obtain ⟨-, -, hpair, hlam, hkkt, hval⟩ := hc
  have hd : ∀ i h, dist (y i) (y h) ≤ min (2 * H) (Lmin * dist (x i) (x h)) := by
    intro i h
    have hp := hpair i h
    rw [← dist_sq_gram] at hp
    refine le_min ?_ ?_
    · refine (pow_le_pow_iff_left₀ dist_nonneg (by linarith) two_ne_zero).mp ?_
      linarith [min_le_left (4 * H ^ 2) (Lmin ^ 2 * dist (x i) (x h) ^ 2)]
    · refine (pow_le_pow_iff_left₀ dist_nonneg (mul_nonneg hL0 dist_nonneg) two_ne_zero).mp ?_
      rw [mul_pow]
      linarith [min_le_right (4 * H ^ 2) (Lmin ^ 2 * dist (x i) (x h) ^ 2)]
  have hP := placed_of_le hmin hd
  have hLj : ∀ j, 0 ≤ L j := fun j => hL0.trans (hmin.2 ⟨j, rfl⟩)
  refine ⟨hP.1, fun j => ?_, fun g j => ?_⟩
  · obtain ⟨f, hf, hfx⟩ := extend x y (hLj j) (hP.2 j)
    exact ⟨f, hf, hfx⟩
  · set R : I → ℝ := fun a => L j * dist (x a) (q g)
    have hk := hkkt g j
    rw [coef_eq] at hk
    have hmin' := kkt_isMinOn y R hk
    have hM : IsLeast (quad y R '' stdSimplex ℝ I) (quad y R (lam g j)) :=
      ⟨⟨lam g j, hlam g j, rfl⟩, by rintro _ ⟨μ, hμ, rfl⟩; exact hmin' hμ⟩
    rw [minimax_eq x y (hLj j) (hP.2 j) (q g) hdim hM, hval g j, coef_eq]
    rfl

/-- Realization to criterion: centering the labels gives the Gram matrix. -/
theorem criterion_of_realizes [Nonempty I] (x : I → E) (q : G → E) (L : J → ℝ) {H Lmin : ℝ}
    (hmin : IsLeast (range L) Lmin) (hL0 : 0 ≤ Lmin) (w : G → J → ℝ) {y : I → F} {b : J → ℝ}
    (hr : Realizes x q L H w y b)
    (hdim : Module.finrank ℝ (vectorSpan ℝ (range y)) < Module.finrank ℝ F) :
    ∃ y' : I → F, Submodule.span ℝ (range y') ≤ vectorSpan ℝ (range y) ∧
      ∃ lam, Criterion x q L H Lmin w (gram y') b lam := by
  obtain ⟨hdiam, hadm, hval⟩ := hr
  have hLj : ∀ j, 0 ≤ L j := fun j => hL0.trans (hmin.2 ⟨j, rfl⟩)
  have hcompat : ∀ j a c, dist (y a) (y c) ≤ L j * dist (x a) (x c) := by
    intro j a c
    obtain ⟨f, hf, hfx⟩ := hadm j
    rw [← hfx a, ← hfx c]
    exact hf (x a) (x c)
  have hN0 : (Fintype.card I : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let u : I → ℝ := fun _ => (Fintype.card I : ℝ)⁻¹
  have hu : u ∈ stdSimplex ℝ I := by
    refine ⟨fun _ => inv_nonneg.mpr (Nat.cast_nonneg _), ?_⟩
    simp only [u, sum_const, card_univ, nsmul_eq_mul]
    exact mul_inv_cancel₀ hN0
  let ybar := bary y u
  let y' : I → F := fun i => y i - ybar
  have hspan : Submodule.span ℝ (range y') ≤ vectorSpan ℝ (range y) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hm := bary_sub_mem_vectorSpan y (sum_simplex hu) i
    have h' : y' i = -(ybar - y i) := by simp only [y', neg_sub]
    rw [SetLike.mem_coe, h']
    exact neg_mem hm
  have hsum0 : ∑ i, y' i = 0 := by
    have hb : ybar = (Fintype.card I : ℝ)⁻¹ • ∑ i, y i := by
      simp only [ybar, bary, u, smul_sum]
    simp only [y', sum_sub_distrib, sum_const, card_univ]
    rw [hb, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hN0, one_smul, sub_self]
  have hdist : ∀ i h, dist (y' i) (y' h) = dist (y i) (y h) := fun i h => dist_sub_right _ _ _
  have hex : ∀ g j, ∃ v ∈ stdSimplex ℝ I,
      IsMinOn (obj y' (fun a => L j * dist (x a) (q g))) (stdSimplex ℝ I) v :=
    fun g j => exists_minimizer y' _
  choose lam hlam hlmin using hex
  refine ⟨y', hspan, lam, gram_posSemidef y', ?_, ?_, hlam, ?_, ?_⟩
  · funext i
    simp only [mulVec, dotProduct, gram, mul_one, Pi.zero_apply]
    rw [← inner_sum, hsum0, inner_zero_right]
  · intro i h
    rw [← dist_sq_gram, hdist]
    obtain ⟨j0, hj0⟩ := hmin.1
    refine le_min ?_ ?_
    · have := pow_le_pow_left₀ dist_nonneg (hdiam i h) 2
      linarith [show (2 * H) ^ 2 = 4 * H ^ 2 by ring]
    · have := pow_le_pow_left₀ dist_nonneg (hcompat j0 i h) 2
      rwa [hj0, mul_pow] at this
  · intro g j i
    rw [coef_eq]
    exact kkt_of_min y' _ (hlam g j) (hlmin g j) i
  · intro g j
    set R : I → ℝ := fun a => L j * dist (x a) (q g)
    have hq : ∀ μ ∈ stdSimplex ℝ I, quad y R μ = quad y' R μ := by
      intro μ hμ
      rw [quad_eq, quad_eq, obj_eq_var, obj_eq_var]
      congr 1
      exact (var_sub_const y ybar (sum_simplex hμ)).symm
    have hM : IsLeast (quad y R '' stdSimplex ℝ I) (quad y' R (lam g j)) := by
      refine ⟨⟨lam g j, hlam g j, hq _ (hlam g j)⟩, ?_⟩
      rintro _ ⟨μ, hμ, rfl⟩
      rw [hq μ hμ, quad_eq_fun]
      exact hlmin g j hμ
    rw [← hval g j, minimax_eq x y (hLj j) (hcompat j) (q g) hdim hM, coef_eq]
    rfl

/-- A positive semidefinite matrix is the Gram matrix of the columns of a square factor. -/
theorem gram_columns {Gm : Matrix I I ℝ} (h : Gm.PosSemidef) :
    ∃ v : I → EuclideanSpace ℝ I, gram v = Gm := by
  classical
  obtain ⟨B, hB⟩ := Matrix.posSemidef_iff_eq_transpose_mul_self.mp h
  refine ⟨fun i => (WithLp.equiv 2 (I → ℝ)).symm (fun k => B k i), ?_⟩
  rw [hB]
  ext i h
  simp only [gram, Matrix.mul_apply, PiLp.inner_apply, Matrix.conjTranspose_apply, star_trivial,
    WithLp.equiv_symm_pi_apply, RCLike.inner_apply, conj_trivial]
  exact sum_congr rfl fun k _ => mul_comm _ _

/-- **Proposition `prop:gram`.** For `N ≤ p` (and `N ≥ 1`), the relative squared error table is
realizable exactly when there are a positive semidefinite Gram matrix `G`, offsets `b` and
simplex vectors `λ` satisfying `eq:gram`, `eq:KKT` and `eq:val`. -/
theorem gram_iff [Nonempty I] (hN : Fintype.card I ≤ Module.finrank ℝ F) (x : I → E)
    (q : G → E) (L : J → ℝ) {H Lmin : ℝ} (hH : 0 ≤ H) (hmin : IsLeast (range L) Lmin)
    (hL0 : 0 ≤ Lmin) (w : G → J → ℝ) :
    (∃ (y : I → F) (b : J → ℝ), Realizes x q L H w y b) ↔
      ∃ (Gm : Matrix I I ℝ) (b : J → ℝ) (lam : G → J → I → ℝ),
        Criterion x q L H Lmin w Gm b lam := by
  constructor
  · rintro ⟨y, b, hr⟩
    obtain ⟨y', -, lam, hc⟩ := criterion_of_realizes x q L hmin hL0 w hr (dim_of_card hN y)
    exact ⟨_, b, lam, hc⟩
  · rintro ⟨Gm, b, lam, hc⟩
    obtain ⟨v, hv⟩ := gram_columns hc.1
    obtain ⟨y, hy, -⟩ := exists_copy (F := F) v ((finrank_range_le_card v).trans hN)
    have hgy : gram y = gram v := by
      ext i h
      exact hy i h
    rw [← hv, ← hgy] at hc
    exact ⟨y, b, realizes_of_gram x q L hH hmin hL0 w (dim_of_card hN y) hc⟩

/-- **Proposition `prop:gram`, arbitrary `p`.** Adding `rank G < p` characterizes realizations
whose labels lie in a proper affine subspace. -/
theorem gram_iff_rank [Nonempty I] (x : I → E) (q : G → E) (L : J → ℝ) {H Lmin : ℝ}
    (hH : 0 ≤ H) (hmin : IsLeast (range L) Lmin) (hL0 : 0 ≤ Lmin) (w : G → J → ℝ) :
    (∃ (y : I → F) (b : J → ℝ), Realizes x q L H w y b ∧ affineSpan ℝ (range y) ≠ ⊤) ↔
      ∃ (Gm : Matrix I I ℝ) (b : J → ℝ) (lam : G → J → I → ℝ),
        Criterion x q L H Lmin w Gm b lam ∧ Gm.rank < Module.finrank ℝ F := by
  constructor
  · rintro ⟨y, b, hr, hne⟩
    have hvs : vectorSpan ℝ (range y) ≠ ⊤ := fun htop =>
      hne ((AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ F F
        (range_nonempty y)).mpr htop)
    have hdim := Submodule.finrank_lt hvs
    obtain ⟨y', hsp, lam, hc⟩ := criterion_of_realizes x q L hmin hL0 w hr hdim
    refine ⟨_, b, lam, hc, ?_⟩
    rw [rank_gram]
    exact (Submodule.finrank_mono hsp).trans_lt hdim
  · rintro ⟨Gm, b, lam, hc, hrank⟩
    obtain ⟨v, hv⟩ := gram_columns hc.1
    rw [← hv, rank_gram] at hrank
    obtain ⟨y, hy, hspan⟩ := exists_copy (F := F) v hrank.le
    have hgy : gram y = gram v := by
      ext i h
      exact hy i h
    rw [← hv, ← hgy] at hc
    have hdim : Module.finrank ℝ (vectorSpan ℝ (range y)) < Module.finrank ℝ F :=
      ((Submodule.finrank_mono (vectorSpan_le_span _)).trans hspan).trans_lt hrank
    refine ⟨y, b, realizes_of_gram x q L hH hmin hL0 w hdim hc, fun htop => ?_⟩
    have := AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ F F htop
    rw [this, finrank_top] at hdim
    exact lt_irrefl _ hdim

end Gram

end
end VCC.Euclid
