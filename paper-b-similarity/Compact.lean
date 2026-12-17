import Margin
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Continuous profiles and compact samples

Theorem `thm:compact` of the appendix. Differences `w_g - w_h` prescribed on a whole interval
`I = [a, b] ⊆ (0, 1]` of normalized bounds are realized by an exact compact sample with label
half range at most `H` exactly when the cost of every finite grid in `I` is at most `H`, that is
`Cst_I(w) ≤ H`. A planar compact sample labeled by the first coordinate suffices. For
continuous piecewise affine differences a finite sample suffices and `Cst_I(w)` is the cost on
the knots.

The paper passes to a limit of grid profiles with the Arzelà–Ascoli theorem. Here the common
correction is instead the supremum, over all grids starting at `a`, of the least grid
corrections (`corr`). The least correction on a grid is below every correction that is
feasible on its points (`least_le`), which makes the supremum feasible on all of `I`.

* `CSample`: a nonempty compact set of records with a label function continuous on it, and
  the minimax radius formula `eq:radius` with infimum and supremum over the whole set;
* `compact_lower`: necessity, in any pseudometric space;
* `compact_iff`: the characterization with planar compact samples;
* `affine_finite`, `affine_cost`: the piecewise affine case.
-/
namespace VCC.Free
noncomputable section
open Finset Budget VCC VCC.Realization Set

/-! ### Compact samples -/

/-- An exact compact sample: a nonempty compact set of records with continuous labels. -/
structure CSample (X : Type*) [PseudoMetricSpace X] where
  K : Set X
  compact : IsCompact K
  nonempty : K.Nonempty
  y : X → ℝ
  cont : ContinuousOn y K

namespace CSample
variable {X : Type*} [PseudoMetricSpace X] (S : CSample X)

/-- Upper envelope `inf_{x ∈ K} (y x + L d(x, q))`. -/
def upper (L : ℝ) (q : X) : ℝ := sInf ((fun x => S.y x + L * dist x q) '' S.K)
/-- Lower envelope `sup_{x ∈ K} (y x - L d(x, q))`. -/
def lower (L : ℝ) (q : X) : ℝ := sSup ((fun x => S.y x - L * dist x q) '' S.K)
/-- The minimax radius formula `eq:radius` for the compact sample. -/
def radius (L : ℝ) (q : X) : ℝ := (S.upper L q - S.lower L q) / 2
/-- The normalized profile `t r_{1/t}(q)`. -/
def profile (q : X) (t : ℝ) : ℝ := t * S.radius (1/t) q

theorem cont_plus (L : ℝ) (q : X) : ContinuousOn (fun x => S.y x + L * dist x q) S.K :=
  S.cont.add (continuousOn_const.mul (continuous_id.dist continuous_const).continuousOn)

theorem cont_minus (L : ℝ) (q : X) : ContinuousOn (fun x => S.y x - L * dist x q) S.K :=
  S.cont.sub (continuousOn_const.mul (continuous_id.dist continuous_const).continuousOn)

theorem upper_le (L : ℝ) (q : X) {x : X} (hx : x ∈ S.K) :
    S.upper L q ≤ S.y x + L * dist x q :=
  csInf_le (S.compact.bddBelow_image (S.cont_plus L q)) (mem_image_of_mem _ hx)

theorem lower_ge (L : ℝ) (q : X) {x : X} (hx : x ∈ S.K) :
    S.y x - L * dist x q ≤ S.lower L q :=
  le_csSup (S.compact.bddAbove_image (S.cont_minus L q)) (mem_image_of_mem _ hx)

theorem upper_attained (L : ℝ) (q : X) : ∃ x ∈ S.K, S.upper L q = S.y x + L * dist x q := by
  obtain ⟨v, hv⟩ := (S.compact.image_of_continuousOn (S.cont_plus L q)).exists_isLeast
    (S.nonempty.image _)
  obtain ⟨x, hx, hxv⟩ := hv.1
  exact ⟨x, hx, hv.csInf_eq.trans hxv.symm⟩

theorem lower_attained (L : ℝ) (q : X) : ∃ x ∈ S.K, S.lower L q = S.y x - L * dist x q := by
  obtain ⟨v, hv⟩ := (S.compact.image_of_continuousOn (S.cont_minus L q)).exists_isGreatest
    (S.nonempty.image _)
  obtain ⟨x, hx, hxv⟩ := hv.1
  exact ⟨x, hx, hv.csSup_eq.trans hxv.symm⟩

theorem cpair {t : ℝ} (ht : 0 < t) (q : X) {x₁ x₂ : X} (h₁ : x₁ ∈ S.K) (h₂ : x₂ ∈ S.K) :
    S.profile q t ≤ (dist x₁ q + dist x₂ q) / 2 - ((S.y x₂ - S.y x₁) / 2) * t := by
  have hu := mul_le_mul_of_nonneg_left (S.upper_le (1/t) q h₁) ht.le
  have hl := mul_le_mul_of_nonneg_left (S.lower_ge (1/t) q h₂) ht.le
  have e : t * (1/t) = 1 := by field_simp
  unfold profile radius
  have e1 : t * (S.y x₁ + 1 / t * dist x₁ q) = t * S.y x₁ + dist x₁ q := by
    rw [mul_add, ← mul_assoc, e, one_mul]
  have e2 : t * (S.y x₂ - 1 / t * dist x₂ q) = t * S.y x₂ - dist x₂ q := by
    rw [mul_sub, ← mul_assoc, e, one_mul]
  rw [e1] at hu
  rw [e2] at hl
  nlinarith only [hu, hl]

theorem cactive {t : ℝ} (ht : 0 < t) (q : X) : ∃ x₁ ∈ S.K, ∃ x₂ ∈ S.K,
    S.profile q t = (dist x₁ q + dist x₂ q) / 2 - ((S.y x₂ - S.y x₁) / 2) * t := by
  obtain ⟨x₁, h₁, e₁⟩ := S.upper_attained (1/t) q
  obtain ⟨x₂, h₂, e₂⟩ := S.lower_attained (1/t) q
  refine ⟨x₁, h₁, x₂, h₂, ?_⟩
  unfold profile radius
  rw [e₁, e₂]
  field_simp
  ring

/-- The profile of a compact sample with half range at most `H` is supported by lines with
slopes in `[-H, 0]` on every positive grid. -/
theorem csupported {n : ℕ} {t : ℕ → ℝ} (hp : ∀ j ≤ n+1, 0 < t j) (q : X) {H : ℝ}
    (hy : ∀ x ∈ S.K, ∀ x' ∈ S.K, S.y x' - S.y x ≤ 2 * H) :
    Supported t (fun j => S.profile q (t j)) n H := by
  intro i hi
  obtain ⟨x₁, h₁, x₂, h₂, he⟩ := S.cactive (hp i hi) q
  refine ⟨(S.y x₂ - S.y x₁)/2, ?_, by linarith only [hy x₁ h₁ x₂ h₂], ?_⟩
  · have h : 0 ≤ (S.y x₂ - S.y x₁) * t i := by
      linarith only [he, S.cpair (hp i hi) q h₂ h₁]
    exact div_nonneg (nonneg_of_mul_nonneg_left h (hp i hi)) (by norm_num)
  · intro j hj
    dsimp only
    linarith only [he, S.cpair (hp j hj) q h₁ h₂]

end CSample

namespace CSample
variable {X : Type*} [PseudoMetricSpace X] (S : CSample X)

/-- `f` belongs to `F_L` for the compact sample: `L`-Lipschitz and equal to the labels on `K`. -/
def Fits (L : ℝ) (f : X → ℝ) : Prop :=
  (∀ z z', |f z - f z'| ≤ L * dist z z') ∧ ∀ x ∈ S.K, f x = S.y x

/-- Labels compatible at slope `L`. -/
def Compatible (L : ℝ) : Prop := ∀ x ∈ S.K, ∀ x' ∈ S.K, S.y x ≤ S.y x' + L * dist x x'

theorem lower_fits {L : ℝ} (hL : 0 ≤ L) (hc : S.Compatible L) : S.Fits L (S.lower L) := by
  have hne (z : X) := S.nonempty.image (fun x => S.y x - L * dist x z)
  have half (z z' : X) : S.lower L z ≤ S.lower L z' + L * dist z z' := by
    apply csSup_le (hne z)
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    have h1 := S.lower_ge L z' hx
    have h2 := dist_triangle x z z'
    nlinarith only [h1, h2, hL]
  refine ⟨fun z z' => abs_le.mpr ⟨?_, ?_⟩, fun x hx => le_antisymm ?_ ?_⟩
  · have := half z' z
    rw [dist_comm] at this
    linarith
  · linarith [half z z']
  · apply csSup_le (hne x)
    rintro _ ⟨x', hx', rfl⟩
    dsimp only
    have := hc x' hx' x hx
    linarith
  · have := S.lower_ge L x hx
    rw [dist_self, mul_zero, sub_zero] at this
    exact this

theorem upper_fits {L : ℝ} (hL : 0 ≤ L) (hc : S.Compatible L) : S.Fits L (S.upper L) := by
  have hne (z : X) := S.nonempty.image (fun x => S.y x + L * dist x z)
  have half (z z' : X) : S.upper L z ≤ S.upper L z' + L * dist z z' := by
    rw [← sub_le_iff_le_add]
    apply le_csInf (hne z')
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    have h1 := S.upper_le L z hx
    have h2 := dist_triangle x z' z
    rw [dist_comm z' z] at h2
    nlinarith only [h1, h2, hL]
  refine ⟨fun z z' => abs_le.mpr ⟨?_, ?_⟩, fun x hx => le_antisymm ?_ ?_⟩
  · have := half z' z
    rw [dist_comm] at this
    linarith
  · linarith [half z z']
  · have := S.upper_le L x hx
    rw [dist_self, mul_zero, add_zero] at this
    exact this
  · apply le_csInf (hne x)
    rintro _ ⟨x', hx', rfl⟩
    dsimp only
    have := hc x hx x' hx'
    rw [dist_comm] at this
    linarith

theorem enclosed {L : ℝ} {f : X → ℝ} (hf : S.Fits L f) (q : X) :
    S.lower L q ≤ f q ∧ f q ≤ S.upper L q := by
  constructor
  · apply csSup_le (S.nonempty.image _)
    rintro _ ⟨x, hx, rfl⟩
    have := (abs_le.mp (hf.1 x q)).2
    rw [hf.2 x hx] at this
    dsimp only
    linarith
  · apply le_csInf (S.nonempty.image _)
    rintro _ ⟨x, hx, rfl⟩
    have := (abs_le.mp (hf.1 q x)).2
    rw [hf.2 x hx, dist_comm] at this
    dsimp only
    linarith

/-- For compatible compact samples the radius formula `eq:radius` is the minimax error:
the smallest guaranteed absolute error at `q` over all functions in `F_L`. -/
theorem guarantee_iff {L : ℝ} (hL : 0 ≤ L) (hc : S.Compatible L) (q : X) (r : ℝ) :
    (∃ a : ℝ, ∀ f, S.Fits L f → |a - f q| ≤ r) ↔ S.radius L q ≤ r := by
  constructor
  · rintro ⟨a, ha⟩
    have h1 := abs_le.mp (ha _ (S.lower_fits hL hc))
    have h2 := abs_le.mp (ha _ (S.upper_fits hL hc))
    unfold radius
    linarith [h1.1, h2.2]
  · intro hr
    refine ⟨(S.upper L q + S.lower L q) / 2, fun f hf => ?_⟩
    obtain ⟨h1, h2⟩ := S.enclosed hf q
    unfold radius at hr
    rw [abs_le]
    constructor <;> linarith

end CSample

/-- Necessity in `thm:compact`, on any positive grid and in any pseudometric space. -/
theorem compact_lower {X : Type*} [PseudoMetricSpace X] {G : Type*} [Fintype G] [Nonempty G]
    (S : CSample X) (q : G → X) {H : ℝ} (hy : ∀ x ∈ S.K, ∀ x' ∈ S.K, S.y x' - S.y x ≤ 2 * H)
    {n : ℕ} {t : ℕ → ℝ} (ht : ∀ i ≤ n, t i < t (i+1)) (hp : ∀ j ≤ n+1, 0 < t j)
    (w : G → ℕ → ℝ) (b : ℕ → ℝ) (hb : ∀ g j, j ≤ n+1 → S.profile (q g) (t j) = w g j - b j) :
    cost (slopes t w) n ≤ H := by
  apply necessary ht b
  intro g i hi
  obtain ⟨c, h₁, h₂, h₃⟩ := S.csupported hp (q g) hy i hi
  refine ⟨c, h₁, h₂, fun j hj => ?_⟩
  have hv := h₃ j hj
  dsimp only at hv
  rw [hb g j hj, hb g i hi] at hv
  exact hv

/-! ### Feasible corrections on sets of points -/

section Feasible
variable {G : Type*}

/-- `B` is a feasible common correction on the point set `P`: every corrected row
`u g - B` is nonincreasing, `H`-Lipschitz and concave on `P`. -/
def Feas (u : G → ℝ → ℝ) (H : ℝ) (P : Set ℝ) (B : ℝ → ℝ) : Prop :=
  ∀ g, (∀ x ∈ P, ∀ y ∈ P, x < y →
      (u g y - B y) - (u g x - B x) ≤ 0 ∧ -(H * (y - x)) ≤ (u g y - B y) - (u g x - B x)) ∧
    (∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x < y → y < z →
      ((u g z - B z) - (u g y - B y)) * (y - x) ≤ ((u g y - B y) - (u g x - B x)) * (z - y))

theorem Feas.mono {u : G → ℝ → ℝ} {H : ℝ} {P Q : Set ℝ} {B : ℝ → ℝ} (h : Feas u H P B)
    (hQ : Q ⊆ P) : Feas u H Q B :=
  fun g => ⟨fun x hx y hy hxy => (h g).1 x (hQ hx) y (hQ hy) hxy,
    fun x hx y hy z hz hxy hyz => (h g).2 x (hQ hx) y (hQ hy) z (hQ hz) hxy hyz⟩

/-- Grids in `[a, b]`: strictly increasing points `t 0 < ⋯ < t (n+1)` in `[a, b]`. -/
def GridIn (a b : ℝ) (t : ℕ → ℝ) (n : ℕ) : Prop :=
  (∀ i ≤ n, t i < t (i+1)) ∧ ∀ i ≤ n+1, a ≤ t i ∧ t i ≤ b

/-- The points of a grid. -/
def pts (t : ℕ → ℝ) (n : ℕ) : Set ℝ := {x | ∃ i ≤ n+1, t i = x}

/-- Grid values of the sampled table. -/
def tab (u : G → ℝ → ℝ) (t : ℕ → ℝ) : G → ℕ → ℝ := fun g j => u g (t j)

theorem strict_index {n : ℕ} {t : ℕ → ℝ} (ht : ∀ i ≤ n, t i < t (i+1)) {i j : ℕ}
    (hij : i < j) (hj : j ≤ n+1) : t i < t j := by
  induction j, hij using Nat.le_induction with
  | base => exact ht i (by omega)
  | succ j _ ih => exact (ih (by omega)).trans (ht j (by omega))

theorem index_lt {n : ℕ} {t : ℕ → ℝ} (ht : ∀ i ≤ n, t i < t (i+1)) {i j : ℕ}
    (hi : i ≤ n+1) (hj : j ≤ n+1) (h : t i < t j) : i < j := by
  rcases lt_trichotomy i j with hij | hij | hij
  · exact hij
  · subst hij
    exact absurd h (lt_irrefl _)
  · exact absurd (strict_index ht hij hi) (not_lt.mpr h.le)

variable [Fintype G] [Nonempty G]

omit [Fintype G] [Nonempty G] in
/-- A valid least correction gives a feasible correction on the grid points. -/
theorem feas_of_valid {u : G → ℝ → ℝ} {H : ℝ} {n : ℕ} {t : ℕ → ℝ} {B : ℝ → ℝ}
    (ht : ∀ i ≤ n, t i < t (i+1)) (hv : Valid (slopes t (tab u t)) n H (slope t (B ∘ t))) :
    Feas u H (pts t n) B := by
  intro g
  let V := fun k => u g (t k) - B (t k)
  let σ := fun k => slope t V k
  have hσ (k : ℕ) (hk : k ≤ n) : -H ≤ σ k ∧ σ k ≤ 0 := by
    have h := hv.1 g k hk
    have e : slope t (B ∘ t) k - slopes t (tab u t) g k = -σ k := by
      simp only [σ, V, slopes, slope, tab, Function.comp]
      ring
    rw [e] at h
    constructor <;> linarith only [h.1, h.2]
  have hanti (k l : ℕ) (hkl : k ≤ l) (hl : l ≤ n) : σ l ≤ σ k := by
    induction l, hkl using Nat.le_induction with
    | base => exact le_rfl
    | succ l _ ih =>
      have h := hv.2 g l (by omega)
      have e (k : ℕ) : slope t (B ∘ t) k - slopes t (tab u t) g k = -σ k := by
        simp only [σ, V, slopes, slope, tab, Function.comp]
        ring
      rw [e, e] at h
      linarith only [h, ih (by omega)]
  have hstep (k : ℕ) (hk : k ≤ n) : V (k+1) - V k = σ k * (t (k+1) - t k) :=
    (slope_mul (ht k hk)).symm
  -- pair estimates
  have pairs (i j : ℕ) (hij : i ≤ j) (hj : j ≤ n+1) :
      V j - V i ≤ 0 ∧ -(H * (t j - t i)) ≤ V j - V i := by
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j _ ih =>
      have h := hstep j (by omega)
      have hd := (sub_pos.mpr (ht j (by omega))).le
      obtain ⟨a1, a2⟩ := hσ j (by omega)
      obtain ⟨b1, b2⟩ := ih (by omega)
      constructor
      · nlinarith only [h, hd, a2, b1]
      · nlinarith only [h, hd, a1, b2]
  have below (i j m : ℕ) (hij : i ≤ j) (hjm : j ≤ m+1) (hm : m ≤ n) :
      σ m * (t j - t i) ≤ V j - V i := by
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ j _ ih =>
      have h := hstep j (by omega)
      have hd := (sub_pos.mpr (ht j (by omega))).le
      have ha := hanti j m (by omega) hm
      nlinarith only [h, hd, ha, ih (by omega)]
  have above (j l m : ℕ) (hjl : j ≤ l) (hl : l ≤ n+1) (hmj : m ≤ j) :
      V l - V j ≤ σ m * (t l - t j) := by
    induction l, hjl using Nat.le_induction with
    | base => simp
    | succ l _ ih =>
      have h := hstep l (by omega)
      have hd := (sub_pos.mpr (ht l (by omega))).le
      have ha := hanti m l (by omega) (by omega)
      nlinarith only [h, hd, ha, ih (by omega)]
  constructor
  · rintro x ⟨i, hi, rfl⟩ y ⟨j, hj, rfl⟩ hxy
    exact pairs i j (index_lt ht hi hj hxy).le hj
  · rintro x ⟨i, hi, rfl⟩ y ⟨j, hj, rfl⟩ z ⟨l, hl, rfl⟩ hxy hyz
    have hij := index_lt ht hi hj hxy
    have hjl := index_lt ht hj hl hyz
    have h1 := below i j (j-1) hij.le (by omega) (by omega)
    have h2 := above j l (j-1) hjl.le hl (by omega)
    have d1 := (sub_pos.mpr hxy).le
    have d2 := (sub_pos.mpr hyz).le
    change (V l - V j) * (t j - t i) ≤ (V j - V i) * (t l - t j)
    nlinarith only [h1, h2, d1, d2, mul_le_mul_of_nonneg_right h2 d1,
      mul_le_mul_of_nonneg_right h1 d2]

omit [Fintype G] [Nonempty G] in
/-- A correction feasible on the grid points is valid on the grid. -/
theorem valid_of_feas {u : G → ℝ → ℝ} {H : ℝ} {n : ℕ} {t : ℕ → ℝ} {B : ℝ → ℝ} {P : Set ℝ}
    (ht : ∀ i ≤ n, t i < t (i+1)) (hP : pts t n ⊆ P) (hf : Feas u H P B) :
    Valid (slopes t (tab u t)) n H (slope t (B ∘ t)) := by
  have mem (i : ℕ) (hi : i ≤ n+1) : t i ∈ P := hP ⟨i, hi, rfl⟩
  have e (g : G) (k : ℕ) : slope t (B ∘ t) k - slopes t (tab u t) g k =
      -(((u g (t (k+1)) - B (t (k+1))) - (u g (t k) - B (t k))) / (t (k+1) - t k)) := by
    simp only [slopes, slope, tab, Function.comp]
    ring
  refine ⟨fun g i hi => ?_, fun g i hi => ?_⟩
  · rw [e]
    have hd := sub_pos.mpr (ht i hi)
    obtain ⟨h1, h2⟩ := (hf g).1 _ (mem i (by omega)) _ (mem (i+1) (by omega)) (ht i hi)
    constructor
    · rw [neg_nonneg]
      exact div_nonpos_of_nonpos_of_nonneg h1 hd.le
    · rw [neg_le, le_div_iff₀ hd]
      linarith only [h2]
  · rw [e, e, neg_le_neg_iff]
    have hd1 := sub_pos.mpr (ht i (by omega))
    have hd2 := sub_pos.mpr (ht (i+1) (by omega))
    have h := (hf g).2 _ (mem i (by omega)) _ (mem (i+1) (by omega)) _ (mem (i+2) (by omega))
      (ht i (by omega)) (ht (i+1) (by omega))
    rw [div_le_div_iff₀ hd2 hd1]
    linarith only [h]

/-- The least correction value at grid index `j`. -/
def lcv (u : G → ℝ → ℝ) (t : ℕ → ℝ) (j : ℕ) : ℝ := integral t (shift (slopes t (tab u t))) j

/-- The least correction lies below every correction feasible on the grid points. -/
theorem least_le {u : G → ℝ → ℝ} {H : ℝ} {n : ℕ} {t : ℕ → ℝ} {B : ℝ → ℝ} {P : Set ℝ}
    (ht : ∀ i ≤ n, t i < t (i+1)) (hP : pts t n ⊆ P) (hf : Feas u H P B) {j : ℕ}
    (hj : j ≤ n+1) : lcv u t j ≤ B (t j) - B (t 0) := by
  have hv := valid_of_feas ht hP hf
  unfold lcv integral
  have hsum : ∑ i ∈ range j, slope t (B ∘ t) i * (t (i+1) - t i) = B (t j) - B (t 0) := by
    rw [show B (t j) - B (t 0) = (B ∘ t) j - (B ∘ t) 0 from rfl, ← sum_range_sub (B ∘ t) j]
    apply sum_congr rfl
    intro i hi
    exact slope_mul (ht i (by have := mem_range.mp hi; omega))
  rw [← hsum]
  apply sum_le_sum
  intro i hi
  have hi' : i ≤ n := by have := mem_range.mp hi; omega
  exact mul_le_mul_of_nonneg_right (minimal_shift hv i hi') (sub_pos.mpr (ht i hi')).le

/-- The function on the grid points carrying given values. -/
def gridFun (t : ℕ → ℝ) (n : ℕ) (v : ℕ → ℝ) : ℝ → ℝ := fun x =>
  if h : ∃ i, i ≤ n+1 ∧ t i = x then v (Classical.choose h) else 0

omit [Fintype G] [Nonempty G] in
theorem gridFun_apply {t : ℕ → ℝ} {n : ℕ} (ht : ∀ i ≤ n, t i < t (i+1)) (v : ℕ → ℝ)
    {i : ℕ} (hi : i ≤ n+1) : gridFun t n v (t i) = v i := by
  have h : ∃ k, k ≤ n+1 ∧ t k = t i := ⟨i, hi, rfl⟩
  simp only [gridFun, dif_pos h]
  obtain ⟨hk, he⟩ := Classical.choose_spec h
  congr 1
  rcases lt_trichotomy (Classical.choose h) i with hl | hl | hl
  · exact absurd he (strict_index ht hl hi).ne
  · exact hl
  · exact absurd he (strict_index ht hl hk).ne'

/-- The least correction of a grid of cost at most `H` is feasible on its points. -/
theorem lcv_feas {u : G → ℝ → ℝ} {H : ℝ} {n : ℕ} {t : ℕ → ℝ}
    (ht : ∀ i ≤ n, t i < t (i+1)) (hc : cost (slopes t (tab u t)) n ≤ H) :
    Feas u H (pts t n) (gridFun t n (lcv u t)) := by
  apply feas_of_valid ht
  have e (k : ℕ) (hk : k ≤ n) : slope t (gridFun t n (lcv u t) ∘ t) k =
      shift (slopes t (tab u t)) k := by
    simp only [slope, Function.comp, gridFun_apply ht _ (by omega : k+1 ≤ n+1),
      gridFun_apply ht _ (by omega : k ≤ n+1), lcv, integral, sum_range_succ]
    field_simp [(sub_pos.mpr (ht k hk)).ne']
  refine ⟨fun g i hi => ?_, fun g i hi => ?_⟩
  · rw [e i hi]
    have he := shift_bounds (slopes t (tab u t)) g hi
    exact ⟨he.1, he.2.trans hc⟩
  · rw [e i (by omega), e (i+1) (by omega)]
    exact shift_mono _ g (Nat.le_succ i)

end Feasible

/-! ### The least common correction on the whole interval -/

section Corr
variable {G : Type*} [Fintype G] [Nonempty G]

/-- Any finite set of points of `[a, b]` containing both ends is the point set of a grid. -/
theorem merge {T : Finset ℝ} {a b : ℝ} (hab : a < b) (ha : a ∈ T) (hb : b ∈ T)
    (hT : ∀ x ∈ T, a ≤ x ∧ x ≤ b) :
    ∃ n t, GridIn a b t n ∧ t 0 = a ∧ (∀ x ∈ T, x ∈ pts t n) ∧ ∀ x ∈ pts t n, x ∈ T := by
  set k := T.card with hk
  have h2 : 2 ≤ k := Finset.one_lt_card.mpr ⟨a, ha, b, hb, hab.ne⟩
  let f := T.orderEmbOfFin hk.symm
  let t : ℕ → ℝ := fun i => if h : i < k then f ⟨i, h⟩ else b
  have tf (i : ℕ) (h : i < k) : t i = f ⟨i, h⟩ := dif_pos h
  have tmem (i : ℕ) (h : i < k) : t i ∈ T := by rw [tf i h]; exact T.orderEmbOfFin_mem hk.symm _
  refine ⟨k - 2, t, ⟨fun i hi => ?_, fun i hi => hT _ (tmem i (by omega))⟩, ?_, ?_, ?_⟩
  · rw [tf i (by omega), tf (i+1) (by omega)]
    exact f.strictMono (show (⟨i, _⟩ : Fin k) < ⟨i+1, _⟩ from Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
  · rw [tf 0 (by omega), Finset.orderEmbOfFin_zero hk.symm (by omega)]
    exact le_antisymm (Finset.min'_le T a ha) (Finset.le_min' T _ a fun y hy => (hT y hy).1)
  · intro x hx
    have : x ∈ Set.range f := by rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨⟨i, hi⟩, he⟩ := this
    exact ⟨i, by omega, by rw [tf i hi]; exact he⟩
  · rintro x ⟨i, hi, rfl⟩
    exact tmem i (by omega)

/-- The two-point grid `p < q`. -/
def grid2 (p q : ℝ) : ℕ → ℝ := fun i => if i = 0 then p else q

theorem grid2_in {a b p q : ℝ} (hpq : p < q) (hp : a ≤ p) (hq : q ≤ b) : GridIn a b (grid2 p q) 0 := by
  refine ⟨fun i hi => ?_, fun i hi => ?_⟩
  · obtain rfl : i = 0 := by omega
    simpa [grid2] using hpq
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
    · simp only [grid2, if_true]; exact ⟨hp, by linarith⟩
    · simp only [grid2, one_ne_zero, if_false]; exact ⟨by linarith, hq⟩

variable (u : G → ℝ → ℝ) (a b : ℝ)

/-- Values at `x` of least corrections of grids starting at `a`. -/
def corrSet (x : ℝ) : Set ℝ :=
  {v | ∃ n t j, GridIn a b t n ∧ t 0 = a ∧ j ≤ n+1 ∧ t j = x ∧ v = lcv u t j}

/-- The least common correction on `[a, b]`: the supremum of least grid corrections. -/
def corr (x : ℝ) : ℝ := sSup (corrSet u a b x)

variable {u a b} {H : ℝ}

theorem lcv_zero (t : ℕ → ℝ) : lcv u t 0 = 0 := by simp [lcv, integral]

omit [Fintype G] [Nonempty G] in
theorem cost_nonneg' [Fintype G] [Nonempty G] (s : G → ℕ → ℝ) (n : ℕ) : 0 ≤ cost s n := by
  have h := shift_bounds s (Classical.arbitrary G) (le_refl n)
  exact h.1.trans h.2

theorem le_of_forall_eps {X c : ℝ} (hc : 0 ≤ c) (h : ∀ ε > 0, X ≤ c * ε) : X ≤ 0 := by
  by_contra hX
  push_neg at hX
  have := h (X / (c + 1)) (div_pos hX (by linarith))
  rw [mul_div_assoc', le_div_iff₀ (by linarith)] at this
  nlinarith only [this, hX, hc]

theorem corrSet_nonempty (hab : a < b) {x : ℝ} (hx : x ∈ Icc a b) :
    (corrSet u a b x).Nonempty := by
  rcases eq_or_lt_of_le hx.1 with h | h
  · rw [← h]
    exact ⟨_, 0, grid2 a b, 0, grid2_in hab le_rfl le_rfl, rfl, Nat.zero_le _, rfl, rfl⟩
  · exact ⟨_, 0, grid2 a x, 1, grid2_in h le_rfl hx.2, rfl, le_rfl, rfl, rfl⟩

theorem corr_zero : corr u a b a = 0 := by
  have hall : ∀ v ∈ corrSet u a b a, v = 0 := by
    rintro v ⟨n, t, j, hg, h0, hj, hx, rfl⟩
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0
      exact lcv_zero t
    · exact absurd (h0 ▸ hx) (strict_index hg.1 hj0 hj).ne'
  have hsub : corrSet u a b a ⊆ {0} := fun v hv => hall v hv
  rcases (corrSet u a b a).eq_empty_or_nonempty with he | hne
  · rw [corr, he, Real.sSup_empty]
  · rw [corr, Set.Nonempty.subset_singleton_iff hne |>.mp hsub, csSup_singleton]

variable (hcost : ∀ n t, GridIn a b t n → cost (slopes t (tab u t)) n ≤ H)
include hcost

theorem corrSet_le (g₀ : G) (hu0 : ∀ x, u g₀ x = 0) (hab : a < b) {x v : ℝ}
    (hv : v ∈ corrSet u a b x) : v ≤ H * (b - a) := by
  obtain ⟨n, t, j, hg, h0, hj, hx, rfl⟩ := hv
  have hH : 0 ≤ H := (cost_nonneg' _ _).trans (hcost 0 _ (grid2_in hab le_rfl le_rfl))
  rcases Nat.eq_zero_or_pos j with hj0 | hj0
  · subst hj0
    rw [lcv_zero]
    exact mul_nonneg hH (sub_nonneg.mpr hab.le)
  · have hf := lcv_feas hg.1 (hcost n t hg)
    have hp := ((hf g₀).1 (t 0) ⟨0, by omega, rfl⟩ (t j) ⟨j, hj, rfl⟩
      (strict_index hg.1 hj0 hj)).2
    rw [hu0, hu0, gridFun_apply hg.1 _ hj, gridFun_apply hg.1 _ (by omega), lcv_zero, h0] at hp
    have htj := (hg.2 j hj).2
    nlinarith only [hp, htj, hH]

theorem corrSet_bdd (g₀ : G) (hu0 : ∀ x, u g₀ x = 0) (hab : a < b) (x : ℝ) :
    BddAbove (corrSet u a b x) :=
  ⟨H * (b - a), fun _ hv => corrSet_le hcost g₀ hu0 hab hv⟩

/-- For finitely many points of `[a, b]`, one grid whose least correction is within `ε` of
`corr` at all of them. -/
theorem corr_approx (g₀ : G) (hu0 : ∀ x, u g₀ x = 0) (hab : a < b) (F : Finset ℝ)
    (hF : ∀ p ∈ F, p ∈ Icc a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ n t, GridIn a b t n ∧ t 0 = a ∧ (∀ p ∈ F, p ∈ pts t n) ∧
      ∀ p ∈ F, corr u a b p - ε ≤ gridFun t n (lcv u t) p ∧
        gridFun t n (lcv u t) p ≤ corr u a b p := by
  classical
  have hch : ∀ p, ∃ n t j, p ∈ F → (GridIn a b t n ∧ t 0 = a ∧ j ≤ n+1 ∧ t j = p ∧
      corr u a b p - ε < lcv u t j) := by
    intro p
    by_cases hp : p ∈ F
    · obtain ⟨v, ⟨n, t, j, hg, h0, hj, hx, rfl⟩, hv⟩ := exists_lt_of_lt_csSup
        (corrSet_nonempty hab (hF p hp)) (sub_lt_self (corr u a b p) hε)
      exact ⟨n, t, j, fun _ => ⟨hg, h0, hj, hx, hv⟩⟩
    · exact ⟨0, fun _ => 0, 0, fun h => absurd h hp⟩
  choose N Tg J hNTJ using hch
  let T : Finset ℝ := insert a (insert b (F ∪ F.biUnion fun p => (range (N p + 2)).image (Tg p)))
  have hT : ∀ x ∈ T, a ≤ x ∧ x ≤ b := by
    intro x hx
    simp only [T, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
      Finset.mem_range] at hx
    rcases hx with rfl | rfl | hx | ⟨p, hp, i, hi, rfl⟩
    · exact ⟨le_rfl, hab.le⟩
    · exact ⟨hab.le, le_rfl⟩
    · exact hF x hx
    · exact ((hNTJ p hp).1.2 i (by omega))
  obtain ⟨n, t, hg, h0, hin, hout⟩ := merge hab (by simp [T]) (by simp [T]) hT
  refine ⟨n, t, hg, h0, fun p hp => hin p (by simp [T, hp]), fun p hp => ⟨?_, ?_⟩⟩
  · obtain ⟨hgp, h0p, hjp, hxp, hvp⟩ := hNTJ p hp
    have hsub : pts (Tg p) (N p) ⊆ pts t n := by
      rintro x ⟨i, hi, rfl⟩
      exact hin _ (by
        simp only [T, Finset.mem_insert, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_range]
        exact Or.inr (Or.inr (Or.inr ⟨p, hp, i, by omega, rfl⟩)))
    have hl := least_le hgp.1 hsub (lcv_feas hg.1 (hcost n t hg)) hjp
    rw [hxp, h0p, ← h0, gridFun_apply hg.1 _ (Nat.zero_le _), lcv_zero, sub_zero] at hl
    linarith only [hl, hvp]
  · obtain ⟨i, hi, hti⟩ := hin p (by simp [T, hp])
    rw [← hti, gridFun_apply hg.1 _ hi]
    exact le_csSup (corrSet_bdd hcost g₀ hu0 hab _) ⟨n, t, i, hg, h0, hi, rfl, rfl⟩

/-- The least common correction is feasible on the whole interval. -/
theorem corr_feas (g₀ : G) (hu0 : ∀ x, u g₀ x = 0) (hab : a < b) :
    Feas u H (Icc a b) (corr u a b) := by
  intro g
  constructor
  · intro x hx y hy hxy
    have key (ε : ℝ) (hε : 0 < ε) :
        (u g y - corr u a b y) - (u g x - corr u a b x) ≤ 1 * ε ∧
        -(H * (y - x)) - (u g y - corr u a b y) + (u g x - corr u a b x) ≤ 1 * ε := by
      obtain ⟨n, t, hg, _, hin, hcl⟩ := corr_approx hcost g₀ hu0 hab {x, y}
        (by intro p hp; simp at hp; rcases hp with rfl | rfl <;> assumption) hε
      have hf := lcv_feas hg.1 (hcost n t hg)
      obtain ⟨h1, h2⟩ := (hf g).1 x (hin x (by simp)) y (hin y (by simp)) hxy
      obtain ⟨cx1, cx2⟩ := hcl x (by simp)
      obtain ⟨cy1, cy2⟩ := hcl y (by simp)
      constructor <;> linarith
    constructor
    · have := le_of_forall_eps zero_le_one (fun ε hε =>
        (by linarith [(key ε hε).1] : (u g y - corr u a b y) - (u g x - corr u a b x) ≤ 1 * ε))
      linarith
    · have := le_of_forall_eps zero_le_one (fun ε hε => (key ε hε).2)
      linarith
  · intro x hx y hy z hz hxy hyz
    have key (ε : ℝ) (hε : 0 < ε) :
        ((u g z - corr u a b z) - (u g y - corr u a b y)) * (y - x) -
          ((u g y - corr u a b y) - (u g x - corr u a b x)) * (z - y) ≤ (z - x) * ε := by
      obtain ⟨n, t, hg, _, hin, hcl⟩ := corr_approx hcost g₀ hu0 hab {x, y, z}
        (by intro p hp; simp at hp; rcases hp with rfl | rfl | rfl <;> assumption) hε
      have hf := lcv_feas hg.1 (hcost n t hg)
      have h := (hf g).2 x (hin x (by simp)) y (hin y (by simp)) z (hin z (by simp)) hxy hyz
      obtain ⟨cx1, cx2⟩ := hcl x (by simp)
      obtain ⟨cy1, cy2⟩ := hcl y (by simp)
      obtain ⟨cz1, cz2⟩ := hcl z (by simp)
      have d1 := (sub_pos.mpr hxy).le
      have d2 := (sub_pos.mpr hyz).le
      nlinarith [mul_le_mul_of_nonneg_right cy1 d1, mul_le_mul_of_nonneg_right cz2 d1,
        mul_le_mul_of_nonneg_right cx1 d2, mul_le_mul_of_nonneg_right cy2 d2,
        mul_le_mul_of_nonneg_right (sub_nonneg.mpr cy2) d1]
    have := le_of_forall_eps (by linarith : (0:ℝ) ≤ z - x) key
    linarith

end Corr

/-! ### Supporting lines of a concave profile -/

section Support

/-- `V` is nonincreasing, `H`-Lipschitz and concave on `[a, b]`. -/
def Shape (H a b : ℝ) (V : ℝ → ℝ) : Prop :=
  (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → V y - V x ≤ 0 ∧ -(H * (y - x)) ≤ V y - V x) ∧
  (∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ z ∈ Icc a b, x < y → y < z →
    (V z - V y) * (y - x) ≤ (V y - V x) * (z - y))

variable {H a b : ℝ} {V : ℝ → ℝ}

theorem Shape.cont (hV : Shape H a b V) (hH : 0 ≤ H) : ContinuousOn V (Icc a b) := by
  apply LipschitzOnWith.continuousOn (K := Real.toNNReal H)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.coe_toNNReal H hH, Real.dist_eq, Real.dist_eq]
  rcases lt_trichotomy x y with h | h | h
  · obtain ⟨h1, h2⟩ := hV.1 x hx y hy h
    rw [abs_of_nonneg (by linarith : 0 ≤ V x - V y), abs_of_neg (by linarith : x - y < 0)]
    linarith
  · subst h
    simp
  · obtain ⟨h1, h2⟩ := hV.1 y hy x hx h
    rw [abs_of_nonpos (by linarith : V x - V y ≤ 0), abs_of_pos (by linarith : 0 < x - y)]
    linarith

/-- Every point of `[a, b]` has a supporting line of slope in `[-H, 0]`. -/
theorem Shape.support (hV : Shape H a b V) (hH : 0 ≤ H) {s : ℝ} (hs : s ∈ Icc a b) :
    ∃ c ∈ Icc 0 H, ∀ r ∈ Icc a b, V r ≤ V s - c * (r - s) := by
  let RS : Set ℝ := insert (-H) ((fun r => (V r - V s) / (r - s)) '' {r | r ∈ Icc a b ∧ s < r})
  have hbdd : BddAbove RS := by
    refine ⟨0, ?_⟩
    rintro v (rfl | ⟨r, ⟨hr, hsr⟩, rfl⟩)
    · linarith
    · exact div_nonpos_of_nonpos_of_nonneg (hV.1 s hs r hr hsr).1 (sub_pos.mpr hsr).le
  have hne : RS.Nonempty := ⟨-H, Set.mem_insert _ _⟩
  set σ := sSup RS with hσ
  have hσl : -H ≤ σ := le_csSup hbdd (Set.mem_insert _ _)
  have hσu : σ ≤ 0 := csSup_le hne (by
    rintro v (rfl | ⟨r, ⟨hr, hsr⟩, rfl⟩)
    · linarith
    · exact div_nonpos_of_nonpos_of_nonneg (hV.1 s hs r hr hsr).1 (sub_pos.mpr hsr).le)
  have hleft (l : ℝ) (hl : l ∈ Icc a b) (hls : l < s) : σ ≤ (V s - V l) / (s - l) := by
    have hd := sub_pos.mpr hls
    apply csSup_le hne
    rintro v (rfl | ⟨r, ⟨hr, hsr⟩, rfl⟩)
    · rw [le_div_iff₀ hd]
      linarith [(hV.1 l hl s hs hls).2]
    · have h := hV.2 l hl s hs r hr hls hsr
      rw [div_le_div_iff₀ (sub_pos.mpr hsr) hd]
      linarith
  refine ⟨-σ, ⟨by linarith, by linarith⟩, fun r hr => ?_⟩
  rcases lt_trichotomy s r with h | h | h
  · have : (V r - V s) / (r - s) ≤ σ := le_csSup hbdd (Set.mem_insert_of_mem _ ⟨r, ⟨hr, h⟩, rfl⟩)
    rw [div_le_iff₀ (sub_pos.mpr h)] at this
    linarith
  · subst h
    simp
  · have := hleft r hr h
    rw [le_div_iff₀ (sub_pos.mpr h)] at this
    linarith

/-- The intercept `d(c) = max_{r ∈ [a, b]} (V r + c r)` of the supporting line of slope `-c`. -/
def dsup (a b : ℝ) (V : ℝ → ℝ) (c : ℝ) : ℝ := sSup ((fun r => V r + c * r) '' Icc a b)

theorem dsup_bdd (hV : Shape H a b V) (hH : 0 ≤ H) (c : ℝ) :
    BddAbove ((fun r => V r + c * r) '' Icc a b) :=
  isCompact_Icc.bddAbove_image ((hV.cont hH).add (continuousOn_const.mul continuousOn_id))

theorem le_dsup (hV : Shape H a b V) (hH : 0 ≤ H) (c : ℝ) {r : ℝ} (hr : r ∈ Icc a b) :
    V r + c * r ≤ dsup a b V c :=
  le_csSup (dsup_bdd hV hH c) (mem_image_of_mem _ hr)

theorem dsup_le {c v : ℝ} (hab : a ≤ b) (h : ∀ r ∈ Icc a b, V r + c * r ≤ v) : dsup a b V c ≤ v :=
  csSup_le ((Set.nonempty_Icc.mpr hab).image _) (by rintro _ ⟨r, hr, rfl⟩; exact h r hr)

theorem dsup_lip (hV : Shape H a b V) (hH : 0 ≤ H) (hab : a ≤ b) (ha : 0 ≤ a) (c c' : ℝ) :
    dsup a b V c ≤ dsup a b V c' + b * |c - c'| := by
  apply dsup_le hab
  intro r hr
  have h1 := le_dsup hV hH c' hr
  have h2 : (c - c') * r ≤ b * |c - c'| := by
    calc (c - c') * r ≤ |c - c'| * r :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (ha.trans hr.1)
      _ ≤ |c - c'| * b := mul_le_mul_of_nonneg_left hr.2 (abs_nonneg _)
      _ = b * |c - c'| := mul_comm _ _
  nlinarith only [h1, h2]

theorem dsup_continuous (hV : Shape H a b V) (hH : 0 ≤ H) (hab : a ≤ b) (ha : 0 ≤ a) :
    Continuous (dsup a b V) := by
  have hb : 0 ≤ b := ha.trans hab
  apply (LipschitzWith.of_dist_le_mul (K := Real.toNNReal b) fun c c' => ?_).continuous
  rw [Real.coe_toNNReal b hb, Real.dist_eq, Real.dist_eq, abs_le]
  have h1 := dsup_lip hV hH hab ha c c'
  have h2 := dsup_lip hV hH hab ha c' c
  rw [abs_sub_comm c' c] at h2
  constructor <;> linarith

end Support

/-! ### One planar compact sample for all supporting lines -/

theorem pt_continuous {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun c => pt (f c) (g c)) := by
  show Continuous (fun c => (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![f c, g c])
  apply (PiLp.continuous_equiv_symm 2 _).comp
  refine continuous_pi fun i => ?_
  fin_cases i
  · simpa using hf
  · simpa using hg

theorem fst_continuous : Continuous (fun z : Plane => z 0) :=
  (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).continuous

section Construction
variable {m : ℕ} (V : Fin (m+1) → ℝ → ℝ) (a b H : ℝ)

/-- A bound on the profiles at `a`. -/
def bigM : ℝ := ∑ g, |V g a| + 1
/-- The common upward translation. -/
def kap : ℝ := bigM V a + H + 1
/-- Every local distance is below `bigR`. -/
def bigR : ℝ := 2 * bigM V a + 3 * H + 2
/-- The translated intercepts, i.e. the local distances. -/
def Dl (g : Fin (m+1)) (c : ℝ) : ℝ := dsup a b (V g) c + kap V a H
/-- The queries. -/
def tgt (g : Fin (m+1)) : Plane := pt 0 (3 * bigR V a H * (g.val : ℝ))
/-- The two records of the supporting line of slope `-c` in group `g`. -/
def cs (g : Fin (m+1)) (c : ℝ) (bb : Bool) : Plane :=
  pt (if bb then c else -c) (3 * bigR V a H * (g.val : ℝ) + Real.sqrt (Dl V a b H g c ^ 2 - c ^ 2))
/-- The compact set of records. -/
def cK : Set Plane := ⋃ g, ⋃ bb, (fun c => cs V a b H g c bb) '' Icc 0 H

variable {V a b H}
variable (hV : ∀ g, Shape H a b (V g)) (ha : 0 < a) (hab : a < b) (hb : b ≤ 1) (hH : 0 ≤ H)

include hV hab in
theorem V_le (g : Fin (m+1)) {t : ℝ} (ht : t ∈ Icc a b) : V g t ≤ V g a := by
  rcases eq_or_lt_of_le ht.1 with h | h
  · rw [h]
  · linarith [((hV g).1 a ⟨le_rfl, hab.le⟩ t ht h).1]

theorem M_bound (g : Fin (m+1)) : |V g a| ≤ bigM V a - 1 := by
  have := single_le_sum (f := fun g => |V g a|) (fun g _ => abs_nonneg (V g a)) (mem_univ g)
  simp only [bigM]
  linarith only [this]

theorem M_pos : 1 ≤ bigM V a := by
  have := sum_nonneg (fun g (_ : g ∈ Finset.univ) => abs_nonneg (V g a))
  simp only [bigM]
  linarith only [this]

include hV ha hab hb hH in
theorem D_bounds (g : Fin (m+1)) {c : ℝ} (hc : c ∈ Icc 0 H) :
    c + 1 ≤ Dl V a b H g c ∧ Dl V a b H g c ≤ bigR V a H - 1 := by
  have hM := M_bound (V := V) (a := a) g
  have hlow := le_dsup (hV g) hH c (show a ∈ Icc a b from ⟨le_rfl, hab.le⟩)
  have hup : dsup a b (V g) c ≤ V g a + H := by
    apply dsup_le hab.le
    intro r hr
    have h1 := V_le hV hab g hr
    have h2 : c * r ≤ H := by
      have := mul_le_mul hc.2 (hr.2.trans hb) (ha.le.trans hr.1) hH
      linarith
    linarith
  have hca : 0 ≤ c * a := mul_nonneg hc.1 ha.le
  have hab' := abs_le.mp hM
  simp only [Dl, kap, bigR]
  constructor <;> linarith [hc.2]

include hV ha hab hb hH in
theorem cs_dist (g : Fin (m+1)) {c : ℝ} (hc : c ∈ Icc 0 H) (bb : Bool) :
    dist (cs V a b H g c bb) (tgt V a H g) = Dl V a b H g c := by
  obtain ⟨hd, _⟩ := D_bounds hV ha hab hb hH g hc
  have hc0 := hc.1
  have hsq := sub_nonneg.mpr (pow_le_pow_left₀ hc0 (by linarith : c ≤ Dl V a b H g c) 2)
  cases bb <;> simp only [cs, tgt, plane_dist, Bool.false_eq_true, if_false, if_true,
    sub_zero, add_sub_cancel_left, neg_sq, Real.sq_sqrt hsq, add_sub_cancel,
    Real.sqrt_sq (by linarith : 0 ≤ Dl V a b H g c)]

theorem tgt_sep {g l : Fin (m+1)} (h : g ≠ l) (hR : 0 < bigR V a H) :
    3 * bigR V a H ≤ dist (tgt V a H g) (tgt V a H l) := by
  have hv := PiLp.dist_apply_le (tgt V a H g) (tgt V a H l) 1
  rw [Real.dist_eq] at hv
  change |3 * bigR V a H * (g.val : ℝ) - 3 * bigR V a H * (l.val : ℝ)| ≤ _ at hv
  apply le_trans _ hv
  have hu : g.val ≠ l.val := fun e => h (Fin.ext e)
  rcases lt_or_gt_of_ne hu with he | he
  · have ht : (g.val : ℝ) + 1 ≤ l.val := by exact_mod_cast he
    apply le_trans _ (neg_le_abs _)
    nlinarith only [mul_le_mul_of_nonneg_left ht hR.le]
  · have ht : (l.val : ℝ) + 1 ≤ g.val := by exact_mod_cast he
    apply le_trans _ (le_abs_self _)
    nlinarith only [mul_le_mul_of_nonneg_left ht hR.le]

include hV ha hab hb hH in
theorem cs_remote {g l : Fin (m+1)} (h : g ≠ l) {c : ℝ} (hc : c ∈ Icc 0 H) (bb : Bool) :
    2 * bigR V a H ≤ dist (cs V a b H l c bb) (tgt V a H g) := by
  have hR : 0 < bigR V a H := by
    have := M_pos (V := V) (a := a)
    simp only [bigR]
    linarith
  have he := dist_triangle (tgt V a H l) (cs V a b H l c bb) (tgt V a H g)
  have hd : dist (tgt V a H l) (cs V a b H l c bb) = Dl V a b H l c := by
    rw [dist_comm]
    exact cs_dist hV ha hab hb hH l hc bb
  have hs := tgt_sep (Ne.symm h) hR
  linarith [(D_bounds hV ha hab hb hH l hc).2]

theorem cs_fst (g : Fin (m+1)) (c : ℝ) (bb : Bool) :
    cs V a b H g c bb 0 = if bb then c else -c := rfl

include hV ha hab hH in
theorem cs_continuous (g : Fin (m+1)) (bb : Bool) : Continuous (fun c => cs V a b H g c bb) := by
  have hD : Continuous (Dl V a b H g) :=
    (dsup_continuous (hV g) hH hab.le ha.le).add continuous_const
  apply pt_continuous
  · cases bb
    · simpa using continuous_neg
    · simpa using continuous_id
  · exact continuous_const.add ((hD.pow 2).sub (continuous_id.pow 2)).sqrt

/-- The planar compact sample labeled by the first coordinate. -/
def csample : CSample Plane where
  K := cK V a b H
  compact := isCompact_iUnion fun g => isCompact_iUnion fun bb =>
    isCompact_Icc.image (cs_continuous hV ha hab hH g bb)
  nonempty := ⟨cs V a b H 0 0 true, Set.mem_iUnion.mpr ⟨0, Set.mem_iUnion.mpr ⟨true,
    ⟨0, ⟨le_rfl, hH⟩, rfl⟩⟩⟩⟩
  y := fun z => z 0
  cont := fst_continuous.continuousOn

theorem cK_mem {x : Plane} (hx : x ∈ cK V a b H) :
    ∃ l c bb, c ∈ Icc 0 H ∧ x = cs V a b H l c bb := by
  simp only [cK, Set.mem_iUnion, Set.mem_image] at hx
  obtain ⟨l, bb, c, hc, rfl⟩ := hx
  exact ⟨l, c, bb, hc, rfl⟩

include hV ha hab hb hH in
/-- Every record is at least as far as the local lower envelope requires. -/
theorem cs_key (g : Fin (m+1)) {t : ℝ} (ht : t ∈ Icc a b) {x : Plane} (hx : x ∈ cK V a b H) :
    V g t + kap V a H ≤ t * x 0 + dist x (tgt V a H g) ∧
    V g t + kap V a H ≤ dist x (tgt V a H g) - t * x 0 := by
  obtain ⟨l, c, bb, hc, rfl⟩ := cK_mem hx
  have ht0 : 0 < t := ha.trans_le ht.1
  have ht1 : t ≤ 1 := ht.2.trans hb
  have hx0 : |cs V a b H l c bb 0| ≤ c := by
    rw [cs_fst]
    split <;> simp [abs_of_nonneg hc.1]
  have htx : |t * cs V a b H l c bb 0| ≤ t * c := by
    rw [abs_mul, abs_of_pos ht0]
    exact mul_le_mul_of_nonneg_left hx0 ht0.le
  have htx' := abs_le.mp htx
  by_cases hgl : g = l
  · subst hgl
    rw [cs_dist hV ha hab hb hH g hc]
    have := le_dsup (hV g) hH c ht
    simp only [Dl]
    constructor <;> linarith
  · have hr := cs_remote hV ha hab hb hH hgl hc bb
    have hV' := V_le hV hab g ht
    have hM := abs_le.mp (M_bound (V := V) (a := a) g)
    have htc : t * c ≤ H := by nlinarith [hc.2, hc.1]
    have hM1 := M_pos (V := V) (a := a)
    simp only [kap, bigR] at hr ⊢
    constructor <;> linarith

include hV ha hab hb hH in
/-- The compact sample realizes the translated profiles exactly on `[a, b]`. -/
theorem csample_profile (g : Fin (m+1)) {t : ℝ} (ht : t ∈ Icc a b) :
    (csample hV ha hab hH).profile (tgt V a H g) t = V g t + kap V a H := by
  set S := csample hV ha hab hH
  have ht0 : 0 < t := ha.trans_le ht.1
  set v := V g t + kap V a H with hv
  obtain ⟨c, hc, hsup⟩ := (hV g).support hH ht
  have htouch : dsup a b (V g) c = V g t + c * t := by
    apply le_antisymm
    · apply dsup_le hab.le
      intro r hr
      have := hsup r hr
      nlinarith only [this]
    · exact le_dsup (hV g) hH c ht
  have hmem (bb : Bool) : cs V a b H g c bb ∈ S.K :=
    Set.mem_iUnion.mpr ⟨g, Set.mem_iUnion.mpr ⟨bb, ⟨c, hc, rfl⟩⟩⟩
  have hdist (bb : Bool) : dist (cs V a b H g c bb) (tgt V a H g) = v + c * t := by
    rw [cs_dist hV ha hab hb hH g hc, Dl, htouch, hv]
    ring
  have hup : S.upper (1/t) (tgt V a H g) = v / t := by
    apply IsLeast.csInf_eq
    constructor
    · refine ⟨cs V a b H g c false, hmem false, ?_⟩
      change cs V a b H g c false 0 + 1 / t * dist (cs V a b H g c false) (tgt V a H g) = v / t
      rw [hdist, cs_fst]
      field_simp
    · rintro _ ⟨x, hx, rfl⟩
      have := (cs_key hV ha hab hb hH g ht hx).1
      change v / t ≤ x 0 + 1 / t * dist x (tgt V a H g)
      rw [div_le_iff₀ ht0]
      have e : (x 0 + 1 / t * dist x (tgt V a H g)) * t = t * x 0 + dist x (tgt V a H g) := by
        field_simp
        ring
      rw [e]
      exact this
  have hlo : S.lower (1/t) (tgt V a H g) = -(v / t) := by
    apply IsGreatest.csSup_eq
    constructor
    · refine ⟨cs V a b H g c true, hmem true, ?_⟩
      change cs V a b H g c true 0 - 1 / t * dist (cs V a b H g c true) (tgt V a H g) = -(v / t)
      rw [hdist, cs_fst]
      field_simp
    · rintro _ ⟨x, hx, rfl⟩
      have := (cs_key hV ha hab hb hH g ht hx).2
      change x 0 - 1 / t * dist x (tgt V a H g) ≤ -(v / t)
      rw [le_neg, div_le_iff₀ ht0]
      have e : -(x 0 - 1 / t * dist x (tgt V a H g)) * t = dist x (tgt V a H g) - t * x 0 := by
        field_simp
        ring
      rw [e]
      exact this
  unfold CSample.profile CSample.radius
  rw [hup, hlo]
  field_simp
  ring

end Construction

/-! ### The characterization -/

theorem cost_sub_row {G : Type*} [Fintype G] [Nonempty G] (w : G → ℝ → ℝ) (g₀ : G)
    (t : ℕ → ℝ) (n : ℕ) :
    cost (slopes t (tab (fun g x => w g x - w g₀ x) t)) n = cost (slopes t (tab w t)) n := by
  have e : slopes t (tab (fun g x => w g x - w g₀ x) t) =
      fun g i => 1 * slopes t (tab w t) g i + (-(slope t (fun j => w g₀ (t j)) i)) := by
    funext g i
    simp only [slopes, slope, tab]
    ring
  rw [e, cost_affine _ zero_le_one, one_mul]

/-- `thm:compact`, necessity: a realization on `[a, b]` by an exact compact sample in any
pseudometric space with label half range at most `H` forces `Cst_I(w) ≤ H`. -/
theorem compact_necessary {X : Type*} [PseudoMetricSpace X] {m : ℕ} {a b H : ℝ} (ha : 0 < a)
    (w : Fin (m+1) → ℝ → ℝ) (S : CSample X) (q : Fin (m+1) → X) (β : ℝ → ℝ)
    (hy : ∀ x ∈ S.K, ∀ x' ∈ S.K, S.y x' - S.y x ≤ 2 * H)
    (hr : ∀ g, ∀ t ∈ Icc a b, S.profile (q g) t = w g t - β t) :
    ∀ n t, GridIn a b t n → cost (slopes t (tab w t)) n ≤ H := by
  intro n t hg
  exact compact_lower S q hy hg.1 (fun j hj => ha.trans_le (hg.2 j hj).1) (tab w t)
    (fun j => β (t j)) (fun g j hj => hr g (t j) (hg.2 j hj))

/-- `thm:compact`: for `I = [a, b] ⊆ (0, 1]`, the differences `w_g - w_h` on `I` are realized by
an exact compact sample with label half range at most `H` if and only if every finite grid in
`I` has cost at most `H`, i.e. `Cst_I(w) ≤ H`. A planar compact sample labeled by the first
coordinate suffices, and it is compatible at every bound `L ≥ 1`. -/
theorem compact_iff {m : ℕ} {a b H : ℝ} (ha : 0 < a) (hab : a < b) (hb : b ≤ 1)
    (w : Fin (m+1) → ℝ → ℝ) :
    (∀ n t, GridIn a b t n → cost (slopes t (tab w t)) n ≤ H) ↔
      ∃ (S : CSample Plane) (q : Fin (m+1) → Plane) (β : ℝ → ℝ),
        (∀ x ∈ S.K, S.y x = x 0 ∧ |x 0| ≤ H) ∧
        (∀ L, 1 ≤ L → ∀ x ∈ S.K, ∀ x' ∈ S.K, S.y x ≤ S.y x' + L * dist x x') ∧
        ∀ g, ∀ t ∈ Icc a b, S.profile (q g) t = w g t - β t := by
  constructor
  · intro hcost
    let u : Fin (m+1) → ℝ → ℝ := fun g x => w g x - w 0 x
    have hcu : ∀ n t, GridIn a b t n → cost (slopes t (tab u t)) n ≤ H := by
      intro n t hg
      rw [cost_sub_row w 0 t n]
      exact hcost n t hg
    have hH : 0 ≤ H := (cost_nonneg' _ _).trans (hcost 0 _ (grid2_in hab le_rfl le_rfl))
    have hf := corr_feas hcu 0 (fun x => sub_self (w 0 x)) hab
    let V : Fin (m+1) → ℝ → ℝ := fun g x => u g x - corr u a b x
    have hV : ∀ g, Shape H a b (V g) := fun g => hf g
    refine ⟨csample hV ha hab hH, tgt V a H, fun x => w 0 x + corr u a b x - kap V a H,
      fun x hx => ⟨rfl, ?_⟩, fun L hL x _ x' _ => ?_, fun g t ht => ?_⟩
    · obtain ⟨l, c, bb, hc, rfl⟩ := cK_mem hx
      rw [cs_fst]
      split <;> simp [abs_of_nonneg hc.1, hc.2]
    · change x 0 ≤ x' 0 + L * dist x x'
      have h1 := PiLp.dist_apply_le x x' 0
      rw [Real.dist_eq] at h1
      have h2 : dist x x' ≤ L * dist x x' := le_mul_of_one_le_left dist_nonneg hL
      linarith [le_abs_self (x 0 - x' 0)]
    · rw [csample_profile hV ha hab hb hH g ht]
      simp only [V, u]
      ring
  · rintro ⟨S, q, β, hy, _, hr⟩
    apply compact_necessary ha w S q β _ hr
    intro x hx x' hx'
    rw [(hy x hx).1, (hy x' hx').1]
    linarith [(abs_le.mp (hy x hx).2).1, (abs_le.mp (hy x' hx').2).2]

/-! ### Piecewise affine differences -/

/-- The finite construction with every supporting line attached to its segment. -/
theorem lift_seg {G : Type*} [Fintype G] [Nonempty G] {t : ℕ → ℝ} {w : G → ℕ → ℝ} {n : ℕ}
    {H : ℝ} (ht : ∀ i ≤ n, t i < t (i+1)) (h : cost (slopes t w) n ≤ H) :
    ∃ (b : ℕ → ℝ) (d c : G → Fin (n+1) → ℝ),
      (∀ g k, 0 ≤ c g k ∧ c g k ≤ H ∧ c g k ≤ d g k) ∧
      (∀ g j, j ≤ n+1 → ∀ k, w g j - b j ≤ d g k - c g k * t j) ∧
      (∀ g (k : Fin (n+1)), w g k.val - b k.val = d g k - c g k * t k.val ∧
        w g (k.val+1) - b (k.val+1) = d g k - c g k * t (k.val+1)) := by
  let s := slopes t w
  let p := shift s
  let v := fun g j => w g j - integral t p j
  let z := fun g i => p i - s g i
  have hm (g : G) : Monotone (z g) := shift_mono s g
  have inc (g : G) (i : ℕ) (hi : i ≤ n) :
      v g (i+1) - v g i = -z g i * (t (i+1) - t i) := by
    have eq : s g i * (t (i+1) - t i) = w g (i+1) - w g i :=
      div_mul_cancel₀ _ (sub_pos.mpr (ht i hi)).ne'
    simp only [v, integral, z]
    rw [sum_range_succ]
    linarith only [eq]
  let a := fun g (k : Fin (n+1)) => v g k.val + z g k.val * t k.val
  let K := Finset.univ.sup' Finset.univ_nonempty (fun r : G × Fin (n+1) => H - a r.1 r.2)
  refine ⟨fun j => integral t p j - K, fun g k => a g k + K, fun g k => z g k.val, ?_, ?_, ?_⟩
  · intro g k
    have he := shift_bounds s g (show k.val ≤ n by omega)
    have hb : z g k.val ≤ H := he.2.trans h
    have hK : H - a g k ≤ K :=
      le_sup' (fun r : G × Fin (n+1) => H - a r.1 r.2) (Finset.mem_univ (g,k))
    exact ⟨he.1, hb, by dsimp only; linarith only [hb,hK]⟩
  · intro g j hj k
    have he : v g j ≤ a g k - z g k.val * t j :=
      chord_bound t (v g) (z g) n ht (hm g) (inc g) k.val (by omega) j hj
    simp only [v] at he
    dsimp only
    linarith only [he]
  · intro g k
    have hi := inc g k.val (by omega)
    simp only [v, a] at hi ⊢
    constructor <;> linarith only [hi]

theorem seg_cover {n : ℕ} {t : ℕ → ℝ} {s : ℝ} (hs : t 0 ≤ s) (hs' : s ≤ t (n+1)) :
    ∃ i ≤ n, t i ≤ s ∧ s ≤ t (i+1) := by
  classical
  have hex : ∃ j, s ≤ t (j+1) := ⟨n, hs'⟩
  refine ⟨Nat.find hex, Nat.find_min' hex hs', ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h | h
  · rw [h]
    exact hs
  · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at this
    exact (not_le.mp this).le

theorem affine_mid {α β p p' s : ℝ} (h1 : 0 ≤ α + β * p) (h2 : 0 ≤ α + β * p')
    (hs : p ≤ s) (hs' : s ≤ p') : 0 ≤ α + β * s := by
  rcases le_total 0 β with hb | hb
  · nlinarith
  · nlinarith

theorem affine_agree {α β α' β' p p' s : ℝ} (hp : p < p') (h1 : α + β * p = α' + β' * p)
    (h2 : α + β * p' = α' + β' * p') : α + β * s = α' + β' * s := by
  have hβ : β = β' := by
    have : (β - β') * (p' - p) = 0 := by linarith only [h1, h2]
    rcases mul_eq_zero.mp this with h | h
    · linarith only [h]
    · exact absurd h (sub_pos.mpr hp).ne'
  subst hβ
  linarith only [h1]

/-- `thm:compact`, piecewise affine case: if every difference `w_g - w_0` is affine on each
segment of a grid `a = t 0 < ⋯ < t (n+1) = b` whose cost is at most `H`, then
`2 (m+1) (n+1)` exact planar records realize the differences on all of `[a, b]`. -/
theorem affine_finite {m n : ℕ} {a b H : ℝ} {t : ℕ → ℝ} (w : Fin (m+1) → ℝ → ℝ)
    (hg : GridIn a b t n) (h0 : t 0 = a) (h1 : t (n+1) = b) (ha : 0 < a) (hb : b ≤ 1)
    (haff : ∀ g, ∀ i ≤ n, ∃ α β : ℝ, ∀ s ∈ Icc (t i) (t (i+1)), w g s - w 0 s = α + β * s)
    (hc : cost (slopes t (tab w t)) n ≤ H) :
    ∃ (x : Index m n → Plane) (q : Fin (m+1) → Plane) (β : ℝ → ℝ),
      (∀ i, |x i 0| ≤ H) ∧
      (∀ s ∈ Icc a b, (exactData x (fun i => x i 0) s).Fits (fun z => z 0)) ∧
      ∀ g, ∀ s ∈ Icc a b, profile x (fun i => x i 0) (q g) s = w g s - β s := by
  obtain ⟨bb, d, c, hok, hall, hseg⟩ := lift_seg hg.1 hc
  let R := Finset.univ.sup' Finset.univ_nonempty (fun p : Fin (m+1) × Fin (n+1) => d p.1 p.2)
  have ub (g k) : d g k ≤ R :=
    le_sup' (fun p : Fin (m+1) × Fin (n+1) => d p.1 p.2) (Finset.mem_univ (g,k))
  have hR : 0 < R + 1 := by linarith only [(hok 0 0).1, (hok 0 0).2.2, ub 0 0]
  let A : Layout m n H := ⟨c, d, R+1, hR, hok, fun g k => by linarith only [ub g k]⟩
  let P := fun g (s : ℝ) => Finset.univ.inf' Finset.univ_nonempty (fun k => d g k - c g k * s)
  have hPle (g : Fin (m+1)) (s : ℝ) (k : Fin (n+1)) : P g s ≤ d g k - c g k * s :=
    inf'_le (fun k => d g k - c g k * s) (Finset.mem_univ k)
  have hPex (g : Fin (m+1)) (s : ℝ) : ∃ k, P g s = d g k - c g k * s := by
    obtain ⟨k, _, hk⟩ := exists_mem_eq_inf' Finset.univ_nonempty (fun k => d g k - c g k * s)
    exact ⟨k, hk⟩
  have hPseg (g : Fin (m+1)) (k : Fin (n+1)) {s : ℝ} (hs : s ∈ Icc (t k.val) (t (k.val+1))) :
      P g s = d g k - c g k * s := by
    apply le_antisymm (hPle g s k)
    apply le_inf'
    intro l _
    have e1 := hall g k.val (by omega) l
    have e2 := hall g (k.val+1) (by omega) l
    rw [(hseg g k).1] at e1
    rw [(hseg g k).2] at e2
    have := affine_mid (α := d g l - d g k) (β := -(c g l - c g k)) (by linarith only [e1])
      (by linarith only [e2]) hs.1 hs.2
    linarith only [this]
  have hdiff (g : Fin (m+1)) {s : ℝ} (hs : s ∈ Icc a b) : P g s - P 0 s = w g s - w 0 s := by
    obtain ⟨i, hi, hsi⟩ := seg_cover (s := s) (n := n) (t := t) (h0 ▸ hs.1) (h1 ▸ hs.2)
    let k : Fin (n+1) := ⟨i, by omega⟩
    obtain ⟨α, β, hαβ⟩ := haff g i hi
    rw [hPseg g k hsi, hPseg 0 k hsi, hαβ s hsi]
    have ht := hg.1 i hi
    have key := affine_agree (α := d g k - d 0 k) (β := -(c g k - c 0 k)) (α' := α) (β' := β)
      (s := s) ht (by
        have := hαβ (t i) ⟨le_rfl, ht.le⟩
        have e1 := (hseg g k).1
        have e2 := (hseg 0 k).1
        simp only [tab] at e1 e2
        linarith only [this, e1, e2]) (by
        have := hαβ (t (i+1)) ⟨ht.le, le_rfl⟩
        have e1 := (hseg g k).2
        have e2 := (hseg 0 k).2
        simp only [tab] at e1 e2
        linarith only [this, e1, e2])
    linarith only [key]
  have hs01 {s : ℝ} (hs : s ∈ Icc a b) : 0 < s ∧ s ≤ 1 := ⟨ha.trans_le hs.1, hs.2.trans hb⟩
  refine ⟨A.site, A.target, fun s => w 0 s - P 0 s,
    fun i => (A.bound i).trans (A.ok _ _).2.1,
    fun s hs => projection_fits A.site (hs01 hs).1 (hs01 hs).2, fun g s hs => ?_⟩
  rw [A.match_value g (hs01 hs).1 (hs01 hs).2 (hPle g s) (hPex g s)]
  dsimp only
  linarith only [hdiff g hs]

/-- `thm:compact`, piecewise affine case: `Cst_I(w)` is attained on the knot grid. -/
theorem affine_cost {m n : ℕ} {a b : ℝ} {t : ℕ → ℝ} (w : Fin (m+1) → ℝ → ℝ)
    (hg : GridIn a b t n) (h0 : t 0 = a) (h1 : t (n+1) = b) (ha : 0 < a) (hb : b ≤ 1)
    (haff : ∀ g, ∀ i ≤ n, ∃ α β : ℝ, ∀ s ∈ Icc (t i) (t (i+1)), w g s - w 0 s = α + β * s) :
    IsGreatest {C | ∃ n' t', GridIn a b t' n' ∧ C = cost (slopes t' (tab w t')) n'}
      (cost (slopes t (tab w t)) n) := by
  refine ⟨⟨n, t, hg, rfl⟩, ?_⟩
  rintro _ ⟨n', t', hg', rfl⟩
  obtain ⟨x, q, β, hx, _, hr⟩ := affine_finite w hg h0 h1 ha hb haff le_rfl
  apply universal_lower hg'.1 (fun j hj => ha.trans_le (hg'.2 j hj).1) x (fun i => x i 0) q
  · intro i j
    linarith [(abs_le.mp (hx i)).1, (abs_le.mp (hx j)).2]
  · exact ⟨fun j => β (t' j), fun g j hj => hr g (t' j) (hg'.2 j hj)⟩

end
end VCC.Free
