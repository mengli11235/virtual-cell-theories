import EuclidCore
import PlaneTransfer
import Coordinates

/-!
# Euclidean response transfer (Theorem `thm:plane`) and the planar gap (Corollary `cor:planar`)

The minimax squared error `minimaxSq` is taken over all `L`-Lipschitz maps from the input inner
product space to a finite-dimensional response space of dimension at least two.
-/

namespace VCC.Euclid
noncomputable section
open Finset Set Metric
open scoped RealInnerProductSpace
set_option linter.unusedSectionVars false

section Lens
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem half_sum_sq (p r : F) :
    ‖(1 / 2 : ℝ) • (p + r)‖ ^ 2 = (‖p‖ ^ 2 + ‖r‖ ^ 2) / 2 - ‖r - p‖ ^ 2 / 4 := by
  rw [norm_smul, mul_pow, norm_add_sq_real, norm_sub_sq_real, real_inner_comm r p]
  norm_num
  ring

/-- The parallelogram identity around the midpoint. -/
theorem dist_mid_sq (u v z : F) :
    dist z ((1 / 2 : ℝ) • (u + v)) ^ 2 = (dist z u ^ 2 + dist z v ^ 2) / 2 - dist u v ^ 2 / 4 := by
  have e1 : z - (1 / 2 : ℝ) • (u + v) = (1 / 2 : ℝ) • ((z - u) + (z - v)) := by
    rw [smul_add, smul_add, smul_sub, smul_sub]
    module
  have e2 : (z - v) - (z - u) = u - v := by abel
  simp only [dist_eq_norm]
  rw [e1, half_sum_sq, e2]

/-- Squared Chebyshev radius of the lens of two balls of equal radius `R`, in dimension at least
two: `R² - ‖u - v‖² / 4`. -/
theorem lens_least [FiniteDimensional ℝ F] (hF : 2 ≤ Module.finrank ℝ F) (u v : F) {R : ℝ}
    (h : dist u v ≤ 2 * R) :
    IsLeast {B | Covers (closedBall u R ∩ closedBall v R) B} (R ^ 2 - dist u v ^ 2 / 4) := by
  have hR : 0 ≤ R := by linarith [dist_nonneg (x := u) (y := v)]
  set c : F := (1 / 2 : ℝ) • (u + v)
  constructor
  · refine ⟨c, fun z hz => ?_⟩
    rw [dist_mid_sq]
    have h1 := pow_le_pow_left₀ dist_nonneg (mem_closedBall.mp hz.1) 2
    have h2 := pow_le_pow_left₀ dist_nonneg (mem_closedBall.mp hz.2) 2
    linarith
  · rintro B ⟨z, hz⟩
    have hK : Module.finrank ℝ (ℝ ∙ (u - v)) < Module.finrank ℝ F := by
      have := finrank_span_le_card (R := ℝ) ({u - v} : Set F)
      simp only [Set.toFinset_singleton, Finset.card_singleton] at this
      omega
    obtain ⟨e, he, heo⟩ := exists_unit_orthogonal _ hK
    have hcu : ⟪c - u, e⟫ = 0 := by
      have : c - u = (-(1 / 2 : ℝ)) • (u - v) := by simp only [c]; module
      rw [this, inner_smul_left, heo _ (Submodule.mem_span_singleton_self _), mul_zero]
    have hcv : ⟪c - v, e⟫ = 0 := by
      have : c - v = (1 / 2 : ℝ) • (u - v) := by simp only [c]; module
      rw [this, inner_smul_left, heo _ (Submodule.mem_span_singleton_self _), mul_zero]
    have hcu2 : ‖c - u‖ ^ 2 = dist u v ^ 2 / 4 := by
      have : c - u = (-(1 / 2 : ℝ)) • (u - v) := by simp only [c]; module
      rw [this, norm_smul, mul_pow, ← dist_eq_norm]
      norm_num
      ring
    have hcv2 : ‖c - v‖ ^ 2 = dist u v ^ 2 / 4 := by
      have : c - v = (1 / 2 : ℝ) • (u - v) := by simp only [c]; module
      rw [this, norm_smul, mul_pow, ← dist_eq_norm]
      norm_num
      ring
    have h0 : 0 ≤ R ^ 2 - dist u v ^ 2 / 4 := by
      have := pow_le_pow_left₀ dist_nonneg h 2
      nlinarith
    have hmem : ∀ t : ℝ, t ^ 2 = R ^ 2 - dist u v ^ 2 / 4 →
        c + t • e ∈ closedBall u R ∩ closedBall v R := by
      intro t ht
      constructor
      · rw [mem_closedBall]
        refine (pow_le_pow_iff_left₀ dist_nonneg hR two_ne_zero).mp ?_
        rw [dist_orth_sq he hcu]
        linarith
      · rw [mem_closedBall]
        refine (pow_le_pow_iff_left₀ dist_nonneg hR two_ne_zero).mp ?_
        rw [dist_orth_sq he hcv]
        linarith
    have hs := Real.sq_sqrt h0
    have hp := hz _ (hmem _ hs)
    have hm := hz _ (hmem (-Real.sqrt (R ^ 2 - dist u v ^ 2 / 4)) (by rw [neg_sq]; exact hs))
    rw [neg_smul, ← sub_eq_add_neg] at hm
    have := antipodal_le he _ B hp hm
    rwa [hs] at this

end Lens

section Layout
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {I G : Type*} [Fintype I] [DecidableEq I]
open DesignRisk

/-- Labels of diameter at most two are `L`-compatible on a layout for `L ≥ 1`. -/
theorem layout_compatible (D : Layout E I G) {y : I → F} (hy : ∀ i j, dist (y i) (y j) ≤ 2)
    {L : ℝ} (hL : 1 ≤ L) : ∀ a b, dist (y a) (y b) ≤ L * dist (D.x a) (D.x b) := by
  intro a b
  by_cases hab : a = b
  · subst b
    simp
  · nlinarith [hy a b, D.apart a b hab]

/-- At an edge query only the two active balls matter. -/
theorem layout_feasible (D : Layout E I G) {g : G} {a b : I} (he : D.e g = {a, b}) {y : I → F}
    (hy : ∀ i j, dist (y i) (y j) ≤ 2) {L : ℝ} (hL : 1 ≤ L) :
    feasible D.x y L (D.q g) = closedBall (y a) (11 * L) ∩ closedBall (y b) (11 * L) := by
  have ha : dist (D.x a) (D.q g) = 11 := D.inside g a (by simp [he])
  have hb : dist (D.x b) (D.q g) = 11 := D.inside g b (by simp [he])
  ext z
  simp only [feasible, mem_iInter, mem_inter_iff, mem_closedBall]
  constructor
  · intro h
    have h1 := h a
    have h2 := h b
    rw [ha] at h1
    rw [hb] at h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩ i
    by_cases hi : i ∈ D.e g
    · rw [D.inside g i hi]
      rw [he, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> linarith
    · have ho := D.outside g i hi
      have := dist_triangle z (y a) (y i)
      nlinarith [hy a i]

/-- **Theorem `thm:plane`, equation `eq:lens`.** For `L ≥ 1`, labels of diameter at most two and
responses of dimension at least two, the squared minimax error over `L`-Lipschitz maps at a query
with active pair `{a, b}` is attained and equals `121 L² - ‖y_a - y_b‖² / 4`. With `a = b` this
is the singleton reference value `121 L²`. -/
theorem lens_minimax [FiniteDimensional ℝ F] (hF : 2 ≤ Module.finrank ℝ F) (D : Layout E I G)
    {g : G} {a b : I} (he : D.e g = {a, b}) {y : I → F} (hy : ∀ i j, dist (y i) (y j) ≤ 2)
    {L : ℝ} (hL : 1 ≤ L) :
    IsLeast {B | Guarantees D.x y L (D.q g) B} (121 * L ^ 2 - dist (y a) (y b) ^ 2 / 4) := by
  rw [guarantees_eq D.x y (by linarith) (layout_compatible D hy hL), layout_feasible D he hy hL]
  have := lens_least hF (y a) (y b) (R := 11 * L) (by linarith [hy a b])
  rwa [show (11 * L) ^ 2 = 121 * L ^ 2 by ring] at this

theorem lens_eq [FiniteDimensional ℝ F] (hF : 2 ≤ Module.finrank ℝ F) (D : Layout E I G)
    {g : G} {a b : I} (he : D.e g = {a, b}) {y : I → F} (hy : ∀ i j, dist (y i) (y j) ≤ 2)
    {L : ℝ} (hL : 1 ≤ L) :
    minimaxSq D.x y L (D.q g) = 121 * L ^ 2 - dist (y a) (y b) ^ 2 / 4 :=
  (lens_minimax hF D he hy hL).csInf_eq

/-- The singleton reference: `B_L(q_*) = 121 L²`. -/
theorem reference_eq [FiniteDimensional ℝ F] (hF : 2 ≤ Module.finrank ℝ F) (D : Layout E I G)
    {g : G} {i : I} (he : D.e g = {i}) {y : I → F} (hy : ∀ i j, dist (y i) (y j) ≤ 2)
    {L : ℝ} (hL : 1 ≤ L) : minimaxSq D.x y L (D.q g) = 121 * L ^ 2 := by
  have he' : D.e g = {i, i} := by rw [he, Finset.pair_eq_singleton]
  rw [lens_eq hF D he' hy hL, dist_self]
  ring

/-- The threshold form used in the proof: the bound `121 L² - s² / 4` holds at an edge query
exactly when the two labels are at least `s` apart. -/
theorem threshold [FiniteDimensional ℝ F] (hF : 2 ≤ Module.finrank ℝ F) (D : Layout E I G)
    {g : G} {a b : I} (he : D.e g = {a, b}) {y : I → F} (hy : ∀ i j, dist (y i) (y j) ≤ 2)
    {L : ℝ} (hL : 1 ≤ L) {s : ℝ} (hs : 0 ≤ s) :
    minimaxSq D.x y L (D.q g) ≤ 121 * L ^ 2 - s ^ 2 / 4 ↔ s ≤ dist (y a) (y b) := by
  rw [lens_eq hF D he hy hL]
  constructor
  · intro h
    nlinarith [dist_nonneg (x := y a) (y := y b)]
  · intro h
    have := pow_le_pow_left₀ hs h 2
    linarith

end Layout

section Width
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {I G : Type*} [Fintype I]

/-- A placement of diameter at most `w` in `F` with adjacent vertices at least one apart. -/
def Placement (F : Type*) [NormedAddCommGroup F] (a b : G → I) (w : ℝ) : Prop :=
  ∃ z : I → F, (∀ i j, dist (z i) (z j) ≤ w) ∧ ∀ g, 1 ≤ dist (z (a g)) (z (b g))

/-- `w_p(G)`: the least diameter of such a placement. -/
def width (F : Type*) [NormedAddCommGroup F] (a b : G → I) : ℝ := sInf {w | Placement F a b w}

theorem placement_translate {a b : G → I} {w : ℝ} {z : I → F}
    (hz : (∀ i j, dist (z i) (z j) ≤ w) ∧ ∀ g, 1 ≤ dist (z (a g)) (z (b g))) (c : F) :
    (∀ i j, dist (z i - c) (z j - c) ≤ w) ∧ ∀ g, 1 ≤ dist (z (a g) - c) (z (b g) - c) := by
  simp only [dist_sub_right]
  exact hz

/-- The least diameter exists: pin one vertex at zero and use compactness. -/
theorem width_least [FiniteDimensional ℝ F] (hF : 1 ≤ Module.finrank ℝ F) [Nonempty G]
    {a b : G → I} (hab : ∀ g, a g ≠ b g) : IsLeast {w | Placement F a b w} (width F a b) := by
  classical
  obtain ⟨g0⟩ := ‹Nonempty G›
  set i0 := a g0
  -- a first placement on a line
  obtain ⟨e, he, -⟩ := exists_unit_orthogonal (⊥ : Submodule ℝ F) (by rw [finrank_bot]; omega)
  let n : I → ℕ := fun i => (Fintype.equivFin I i).val
  have hn : Function.Injective n := fun i j h => (Fintype.equivFin I).injective (Fin.ext h)
  let z0 : I → F := fun i => (n i : ℝ) • e
  have hz0 : ∀ i j, i ≠ j → 1 ≤ dist (z0 i) (z0 j) := by
    intro i j hij
    rw [dist_eq_norm, ← sub_smul, norm_smul, he, mul_one, Real.norm_eq_abs]
    have hne : n i ≠ n j := fun h => hij (hn h)
    rcases lt_or_gt_of_ne hne with h | h
    · have : (n i : ℝ) + 1 ≤ n j := by exact_mod_cast h
      rw [abs_of_neg (by linarith)]
      linarith
    · have : (n j : ℝ) + 1 ≤ n i := by exact_mod_cast h
      rw [abs_of_pos (by linarith)]
      linarith
  set w0 : ℝ := ∑ i, ∑ j, dist (z0 i) (z0 j)
  have hw0 : ∀ i j, dist (z0 i) (z0 j) ≤ w0 := by
    intro i j
    have h1 : dist (z0 i) (z0 j) ≤ ∑ j', dist (z0 i) (z0 j') :=
      Finset.single_le_sum (f := fun j' => dist (z0 i) (z0 j')) (fun _ _ => dist_nonneg)
        (Finset.mem_univ j)
    have h2 : ∑ j', dist (z0 i) (z0 j') ≤ w0 :=
      Finset.single_le_sum (f := fun i' => ∑ j', dist (z0 i') (z0 j'))
        (fun _ _ => Finset.sum_nonneg fun _ _ => dist_nonneg) (Finset.mem_univ i)
    linarith
  -- the compact set of pinned placements
  let C : Set ((I → F) × ℝ) := {p | p.1 i0 = 0 ∧ p.2 ≤ w0 ∧
    (∀ i j, dist (p.1 i) (p.1 j) ≤ p.2) ∧ ∀ g, 1 ≤ dist (p.1 (a g)) (p.1 (b g))}
  have hC : IsClosed C := by
    have h1 : IsClosed {p : (I → F) × ℝ | p.1 i0 = 0} := isClosed_eq (by fun_prop) continuous_const
    have h2 : IsClosed {p : (I → F) × ℝ | p.2 ≤ w0} := isClosed_le continuous_snd continuous_const
    have h3 : IsClosed {p : (I → F) × ℝ | ∀ i j, dist (p.1 i) (p.1 j) ≤ p.2} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_le (by fun_prop) continuous_snd
    have h4 : IsClosed {p : (I → F) × ℝ | ∀ g, 1 ≤ dist (p.1 (a g)) (p.1 (b g))} := by
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun g => isClosed_le continuous_const (by fun_prop)
    exact h1.inter (h2.inter (h3.inter h4))
  have hsub : C ⊆ (Set.pi univ fun _ => closedBall (0 : F) w0) ×ˢ Icc 0 w0 := by
    rintro ⟨z, w⟩ ⟨h0, hw, hd, -⟩
    refine ⟨fun i _ => ?_, ?_, hw⟩
    · rw [mem_closedBall, ← h0]
      exact (hd i i0).trans hw
    · have := hd i0 i0
      rwa [dist_self] at this
  have hCc : IsCompact C :=
    ((isCompact_univ_pi fun _ => isCompact_closedBall _ _).prod isCompact_Icc).of_isClosed_subset
      hC hsub
  have hz0C : (fun i => z0 i - z0 i0, w0) ∈ C := by
    have ht := placement_translate (a := a) (b := b) ⟨hw0, fun g => hz0 _ _ (hab g)⟩ (z0 i0)
    exact ⟨sub_self _, le_rfl, ht.1, ht.2⟩
  obtain ⟨_, ⟨⟨zs, ws⟩, hpC, rfl⟩, hleast⟩ :=
    (hCc.image continuous_snd).exists_isLeast ⟨_, mem_image_of_mem _ hz0C⟩
  have key : IsLeast {w | Placement F a b w} ws := by
    refine ⟨⟨zs, hpC.2.2.1, hpC.2.2.2⟩, ?_⟩
    rintro w ⟨z, hz⟩
    by_cases hw : w ≤ w0
    · have ht := placement_translate hz (z i0)
      exact hleast ⟨(fun i => z i - z i0, w), ⟨sub_self _, hw, ht.1, ht.2⟩, rfl⟩
    · exact (hleast ⟨_, hz0C, rfl⟩).trans (le_of_not_le hw)
  rw [width, key.csInf_eq]
  exact key

theorem one_le_width [FiniteDimensional ℝ F] (hF : 1 ≤ Module.finrank ℝ F) [Nonempty G]
    {a b : G → I} (hab : ∀ g, a g ≠ b g) : 1 ≤ width F a b := by
  obtain ⟨z, hz, hg⟩ := (width_least hF hab).1
  obtain ⟨g0⟩ := ‹Nonempty G›
  exact (hg g0).trans (hz _ _)

end Width

section Transfer
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {I G : Type*} [Fintype I] [DecidableEq I] [Fintype G]
open DesignRisk

/-- The largest squared minimax error over the edge queries. -/
def edgeMax [Nonempty G] (D : Layout E I G) (y : I → F) (L : ℝ) : ℝ :=
  univ.sup' univ_nonempty fun g => minimaxSq D.x y L (D.q g)

theorem dist_smul_eq (c : ℝ) (hc : 0 ≤ c) (u v : F) : dist (c • u) (c • v) = c * dist u v := by
  rw [dist_smul₀, Real.norm_eq_abs, abs_of_nonneg hc]

/-- Every admissible placement of diameter at most two has an edge with squared minimax error
at least `121 L² - 1 / w_p(G)²`. -/
theorem transfer_lower [FiniteDimensional ℝ F] (hF : 2 ≤ Module.finrank ℝ F) [Nonempty G]
    (D : Layout E I G) (a b : G → I) (he : ∀ g, D.e g = {a g, b g}) (hab : ∀ g, a g ≠ b g)
    {L : ℝ} (hL : 1 ≤ L) {y : I → F} (hy : ∀ i j, dist (y i) (y j) ≤ 2) :
    121 * L ^ 2 - 1 / width F a b ^ 2 ≤ edgeMax D y L := by
  have hW := width_least (by omega : 1 ≤ Module.finrank ℝ F) hab
  have hW1 := one_le_width (by omega : 1 ≤ Module.finrank ℝ F) hab (F := F)
  set W := width F a b
  obtain ⟨g1, -, hg1⟩ := Finset.exists_min_image univ (fun g => dist (y (a g)) (y (b g)))
    univ_nonempty
  set s := dist (y (a g1)) (y (b g1))
  have hs0 : 0 ≤ s := dist_nonneg
  have hsW : s * W ≤ 2 := by
    rcases hs0.lt_or_eq with hs | hs
    · have hp : Placement F a b (2 / s) := by
        refine ⟨fun i => s⁻¹ • y i, fun i j => ?_, fun g => ?_⟩
        · rw [dist_smul_eq _ (inv_nonneg.mpr hs0), inv_mul_eq_div]
          exact div_le_div_of_nonneg_right (hy i j) hs0
        · rw [dist_smul_eq _ (inv_nonneg.mpr hs0), inv_mul_eq_div, le_div_iff₀ hs, one_mul]
          exact hg1 g (Finset.mem_univ g)
      have := hW.2 hp
      rw [le_div_iff₀ hs] at this
      linarith
    · rw [← hs, zero_mul]
      norm_num
  have hWpos : 0 < W := by linarith
  have hs2 : s ^ 2 / 4 ≤ 1 / W ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have h := pow_le_pow_left₀ (mul_nonneg hs0 hWpos.le) hsW 2
    rw [mul_pow] at h
    linarith
  calc 121 * L ^ 2 - 1 / W ^ 2 ≤ 121 * L ^ 2 - s ^ 2 / 4 := by linarith
    _ = minimaxSq D.x y L (D.q g1) := (lens_eq hF D (he g1) hy hL).symm
    _ ≤ edgeMax D y L := Finset.le_sup' (fun g => minimaxSq D.x y L (D.q g)) (Finset.mem_univ g1)

/-- **Theorem `thm:plane`, equation `eq:pw`.** For `L ≥ 1` and responses of dimension at least
two, the minimum over label placements of diameter at most two of the largest squared minimax
error over the edges exists and equals `121 L² - 1 / w_p(G)²`. -/
theorem transfer [FiniteDimensional ℝ F] (hF : 2 ≤ Module.finrank ℝ F) [Nonempty G]
    (D : Layout E I G) (a b : G → I) (he : ∀ g, D.e g = {a g, b g}) (hab : ∀ g, a g ≠ b g)
    {L : ℝ} (hL : 1 ≤ L) :
    IsLeast ((fun y => edgeMax D y L) '' {y : I → F | ∀ i j, dist (y i) (y j) ≤ 2})
      (121 * L ^ 2 - 1 / width F a b ^ 2) := by
  have hW := width_least (by omega : 1 ≤ Module.finrank ℝ F) hab
  have hW1 := one_le_width (by omega : 1 ≤ Module.finrank ℝ F) hab (F := F)
  set W := width F a b
  have hWpos : 0 < W := by linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨z, hz, hzg⟩ := hW.1
    let y : I → F := fun i => (2 / W) • z i
    have hc : 0 ≤ 2 / W := by positivity
    have hy : ∀ i j, dist (y i) (y j) ≤ 2 := by
      intro i j
      rw [dist_smul_eq _ hc]
      calc 2 / W * dist (z i) (z j) ≤ 2 / W * W := mul_le_mul_of_nonneg_left (hz i j) hc
        _ = 2 := by field_simp
    refine ⟨y, hy, le_antisymm ?_ (transfer_lower hF D a b he hab hL hy)⟩
    apply Finset.sup'_le
    intro g _
    rw [lens_eq hF D (he g) hy hL]
    have hd : 2 / W ≤ dist (y (a g)) (y (b g)) := by
      rw [dist_smul_eq _ hc]
      exact le_mul_of_one_le_right hc (hzg g)
    have := pow_le_pow_left₀ hc hd 2
    have e : (2 / W) ^ 2 / 4 = 1 / W ^ 2 := by field_simp; ring
    linarith
  · rintro _ ⟨y, hy, rfl⟩
    exact transfer_lower hF D a b he hab hL hy

end Transfer

section Existing
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {I G : Type*} [Fintype I] [DecidableEq I]
open DesignRisk VCC.Realization

/-- The existing predicate `VectorRisk.possible` is membership in `K_q` at `L = 1`. -/
theorem possible_iff (D : Layout E I G) (y : I → Plane) (g : G) (z : Plane) :
    VectorRisk.possible D y g z ↔ z ∈ feasible D.x y 1 (D.q g) := by
  simp only [VectorRisk.possible, feasible, mem_iInter, mem_closedBall, one_mul]

/-- **Kirszbraun identification for the existing planar transfer.** The existing covering
predicate `VectorRisk.bounded` is exactly the statement that the squared minimax error over
`1`-Lipschitz maps into the plane is at most `B`, with the minimum attained. -/
theorem bounded_iff (D : Layout E I G) {y : I → Plane} (hy : VectorRisk.diam y 2) (g : G)
    (B : ℝ) : VectorRisk.bounded D y g B ↔ Guarantees D.x y 1 (D.q g) B := by
  rw [guarantees_iff D.x y zero_le_one (layout_compatible D hy le_rfl)]
  unfold VectorRisk.bounded Covers
  simp_rw [possible_iff]

/-- The existing `VectorRisk.width_iff`, restated for the squared minimax error over
`1`-Lipschitz maps. -/
theorem width_iff_minimax (D : Layout E I G) (a b : G → I) (he : ∀ g, D.e g = {a g, b g})
    {s : ℝ} (hs : 0 < s) :
    (∃ y : I → Plane, VectorRisk.diam y 2 ∧ ∀ g, Guarantees D.x y 1 (D.q g) (121 - s ^ 2 / 4)) ↔
    (∃ z : I → Plane, VectorRisk.diam z (2 / s) ∧ ∀ g, 1 ≤ dist (z (a g)) (z (b g))) := by
  rw [← VectorRisk.width_iff D a b he hs]
  constructor
  · rintro ⟨y, hy, h⟩
    exact ⟨y, hy, fun g => (bounded_iff D hy g _).mpr (h g)⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨y, hy, fun g => (bounded_iff D hy g _).mp (h g)⟩

/-- The existing planar lens computation `Lens.exact`, read through the identification: at
`L = 1` the guarantees at an edge query are exactly the bounds above `Lens.risk`. -/
theorem existing_lens (D : Layout E I G) {g : G} {a b : I} (he : D.e g = {a, b})
    {y : I → Plane} (hy : VectorRisk.diam y 2) (B : ℝ) :
    Guarantees D.x y 1 (D.q g) B ↔ Lens.risk (y a) (y b) ≤ B := by
  rw [← bounded_iff D hy g B]
  unfold VectorRisk.bounded
  simp_rw [VectorRisk.possible_iff D he hy]
  exact Lens.exact _ _ (hy a b) B

end Existing

section Integer
variable {I G : Type*} [Fintype I] [DecidableEq I]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
open IntegerSites DesignRisk

/-- The integer construction carrying every query `query e` with `1 ≤ |e| ≤ 3`. -/
def allQueries (I : Type*) [Fintype I] [DecidableEq I] :
    Layout (Space I) I {e : Finset I // 1 ≤ e.card ∧ e.card ≤ 3} :=
  model (fun e => e.1) (fun e => e.2)

/-- The integer construction for a graph with edges `{a g, b g}`. -/
def edgeLayout (a b : G → I) (hab : ∀ g, a g ≠ b g) : Layout (Space I) I G :=
  model (fun g => {a g, b g}) (fun g => by rw [Finset.card_pair (hab g)]; norm_num)

/-- Equation `eq:lens` on the integer sites, for the query of an edge `{a, b}`. -/
theorem integer_edge (hF : 2 ≤ Module.finrank ℝ F) {a b : I} (hab : a ≠ b) {y : I → F}
    (hy : ∀ i j, dist (y i) (y j) ≤ 2) {L : ℝ} (hL : 1 ≤ L) :
    minimaxSq site y L (query {a, b}) = 121 * L ^ 2 - dist (y a) (y b) ^ 2 / 4 :=
  lens_eq hF (allQueries I) (g := ⟨{a, b}, by rw [Finset.card_pair hab]; norm_num⟩) rfl hy hL

/-- The singleton reference on the integer sites: `B_L(q_*) = 121 L²`. -/
theorem integer_reference (hF : 2 ≤ Module.finrank ℝ F) (i : I) {y : I → F}
    (hy : ∀ i j, dist (y i) (y j) ≤ 2) {L : ℝ} (hL : 1 ≤ L) :
    minimaxSq site y L (query {i}) = 121 * L ^ 2 :=
  reference_eq hF (allQueries I) (g := ⟨{i}, by simp⟩) rfl hy hL

/-- **Theorem `thm:plane`, equation `eq:pw`, on the integer construction.** -/
theorem integer_transfer (hF : 2 ≤ Module.finrank ℝ F) [Fintype G] [Nonempty G] (a b : G → I)
    (hab : ∀ g, a g ≠ b g) {L : ℝ} (hL : 1 ≤ L) :
    IsLeast ((fun y => univ.sup' univ_nonempty fun g => minimaxSq site y L (query {a g, b g})) ''
      {y : I → F | ∀ i j, dist (y i) (y j) ≤ 2}) (121 * L ^ 2 - 1 / width F a b ^ 2) :=
  transfer hF (edgeLayout a b hab) a b (fun _ => rfl) hab hL

end Integer

section Planar
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {I G : Type*} [Fintype I] [DecidableEq I]
open DesignRisk VCC.Realization

/-- A proper coloring with three colors of the graph with edges `{a g, b g}`. -/
def Colorable3 (a b : G → I) : Prop := ∃ c : I → Fin 3, ∀ g, c (a g) ≠ c (b g)

/-- The vertices of an equilateral triangle of side `s`. -/
def tri (s : ℝ) : Fin 3 → Plane
  | 0 => pt 0 0
  | 1 => pt s 0
  | 2 => pt (s / 2) (s * Real.sqrt 3 / 2)

theorem sqrt_eq_of {x s : ℝ} (hs : 0 ≤ s) (h : x = s ^ 2) : Real.sqrt x = s := by
  rw [h, Real.sqrt_sq hs]

theorem tri_dist {s : ℝ} (hs : 0 ≤ s) {k l : Fin 3} (h : k ≠ l) : dist (tri s k) (tri s l) = s := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases k <;> fin_cases l <;> simp only [ne_eq, not_true_eq_false] at h <;>
    simp only [tri, plane_dist] <;> apply sqrt_eq_of hs <;>
    first | ring1 | linear_combination (s ^ 2 / 4) * h3

theorem tri_le {s : ℝ} (hs : 0 ≤ s) (k l : Fin 3) : dist (tri s k) (tri s l) ≤ s := by
  by_cases h : k = l
  · rw [h, dist_self]
    exact hs
  · exact (tri_dist hs h).le

theorem finrank_plane : Module.finrank ℝ Plane = 2 := finrank_euclideanSpace_fin

/-- Three-colorable graphs have plane-width one. -/
theorem width_colorable [Nonempty G] {a b : G → I} (hab : ∀ g, a g ≠ b g)
    (hc : Colorable3 a b) : width Plane a b = 1 := by
  obtain ⟨c, hc⟩ := hc
  have hW := width_least (F := Plane) (by rw [finrank_plane]; norm_num) hab
  apply le_antisymm
  · exact hW.2 ⟨fun i => tri 1 (c i), fun i j => tri_le zero_le_one _ _,
      fun g => (tri_dist zero_le_one (hc g)).ge⟩
  · exact one_le_width (by rw [finrank_plane]; norm_num) hab

theorem one_lt_two_div_sqrt_three : 1 < 2 / Real.sqrt 3 := by
  have h3 : Real.sqrt 3 < 2 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  rw [lt_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
  linarith

/-- **Corollary `cor:planar`, value part.** For responses in the plane and `L = 1`, the optimum
of Theorem `thm:plane` is `120` for three-colorable graphs. Assuming the plane-width bound
`w₂ > 2 / √3` of Kamiński, Medvedev and Milanič for graphs that are not three-colorable
(hypothesis `hKMM`), the optimum strictly exceeds `120 + 1 / 4` otherwise. -/
theorem planar_gap [Fintype G] [Nonempty G] (D : Layout E I G) (a b : G → I)
    (he : ∀ g, D.e g = {a g, b g}) (hab : ∀ g, a g ≠ b g)
    (hKMM : ¬ Colorable3 a b → 2 / Real.sqrt 3 < width Plane a b) :
    (Colorable3 a b →
      IsLeast ((fun y => edgeMax D y 1) '' {y : I → Plane | ∀ i j, dist (y i) (y j) ≤ 2}) 120) ∧
    (¬ Colorable3 a b → ∃ v,
      IsLeast ((fun y => edgeMax D y 1) '' {y : I → Plane | ∀ i j, dist (y i) (y j) ≤ 2}) v ∧
      120 + 1 / 4 < v) := by
  have hF : 2 ≤ Module.finrank ℝ Plane := by rw [finrank_plane]
  have hT := transfer hF D a b he hab le_rfl
  constructor
  · intro hc
    rw [width_colorable hab hc] at hT
    convert hT using 1
    norm_num
  · intro hn
    refine ⟨_, hT, ?_⟩
    have hw := hKMM hn
    have hpos : 0 < 2 / Real.sqrt 3 := by positivity
    have h3 : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hsq : 4 / 3 < width Plane a b ^ 2 := by
      rw [← h3]
      exact pow_lt_pow_left₀ hw hpos.le two_ne_zero
    have : 1 / width Plane a b ^ 2 < 3 / 4 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      linarith
    linarith

/-- **Corollary `cor:planar`, the decision problem.** On the integer sites with responses in the
plane and `L = 1`, the common squared gap `-1` relative to the singleton reference at `i₀` is
feasible exactly for three-colorable graphs. The direction from feasibility to colorability uses
the plane-width bound of Kamiński, Medvedev and Milanič as hypothesis `hKMM`. -/
theorem gap_iff (a b : G → I) (hab : ∀ g, a g ≠ b g)
    (hKMM : ¬ Colorable3 a b → 2 / Real.sqrt 3 < width Plane a b) (i₀ : I) :
    (∃ y : I → Plane, (∀ i j, dist (y i) (y j) ≤ 2) ∧
      ∀ g, minimaxSq IntegerSites.site y 1 (IntegerSites.query {a g, b g}) -
        minimaxSq IntegerSites.site y 1 (IntegerSites.query {i₀}) = -1) ↔ Colorable3 a b := by
  have hF : 2 ≤ Module.finrank ℝ Plane := by rw [finrank_plane]
  constructor
  · rintro ⟨y, hy, hg⟩
    by_contra hn
    rcases isEmpty_or_nonempty G with hG | hG
    · exact hn ⟨fun _ => 0, fun g => hG.elim g⟩
    have hd : ∀ g, dist (y (a g)) (y (b g)) = 2 := by
      intro g
      have h := hg g
      rw [integer_edge hF (hab g) hy le_rfl, integer_reference hF i₀ hy le_rfl] at h
      have h2 : dist (y (a g)) (y (b g)) ^ 2 = 2 ^ 2 := by linarith
      exact (pow_left_inj₀ dist_nonneg (by norm_num) two_ne_zero).mp h2
    have hW := width_least (F := Plane) (by omega) hab
    have hp : Placement Plane a b 1 := by
      refine ⟨fun i => (1 / 2 : ℝ) • y i, fun i j => ?_, fun g => ?_⟩
      · rw [dist_smul_eq _ (by norm_num)]
        linarith [hy i j]
      · rw [dist_smul_eq _ (by norm_num), hd g]
        norm_num
    have := hW.2 hp
    have := hKMM hn
    linarith [one_lt_two_div_sqrt_three]
  · rintro ⟨c, hc⟩
    refine ⟨fun i => tri 2 (c i), fun i j => tri_le (by norm_num) _ _, fun g => ?_⟩
    have hy : ∀ i j, dist (tri 2 (c i)) (tri 2 (c j)) ≤ 2 := fun i j => tri_le (by norm_num) _ _
    rw [integer_edge hF (hab g) hy le_rfl, integer_reference hF i₀ hy le_rfl,
      tri_dist (by norm_num) (hc g)]
    norm_num

/-- Corollary `cor:planar` on the integer construction. -/
theorem integer_planar_gap [Fintype G] [Nonempty G] (a b : G → I) (hab : ∀ g, a g ≠ b g)
    (hKMM : ¬ Colorable3 a b → 2 / Real.sqrt 3 < width Plane a b) :
    (Colorable3 a b → IsLeast ((fun y => univ.sup' univ_nonempty fun g =>
        minimaxSq IntegerSites.site y 1 (IntegerSites.query {a g, b g})) ''
        {y : I → Plane | ∀ i j, dist (y i) (y j) ≤ 2}) 120) ∧
    (¬ Colorable3 a b → ∃ v, IsLeast ((fun y => univ.sup' univ_nonempty fun g =>
        minimaxSq IntegerSites.site y 1 (IntegerSites.query {a g, b g})) ''
        {y : I → Plane | ∀ i j, dist (y i) (y j) ≤ 2}) v ∧ 120 + 1 / 4 < v) :=
  planar_gap (edgeLayout a b hab) a b (fun _ => rfl) hab hKMM

end Planar

end
end VCC.Euclid
