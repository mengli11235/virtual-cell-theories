import Identifiability
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.NormNum

/-!
# Prediction from observed training intervals
For a fixed perturbation, constrain the true response by one global slope bound
and one interval at each training point. No target response is an input.
-/
namespace VCC
noncomputable section
open Finset
variable {X I : Type*} [PseudoMetricSpace X]

/-- The reverse inequality follows by exchanging the two inputs. -/
def Stable (L : ℝ) (f : X → ℝ) : Prop := ∀ x y, f x ≤ f y + L * dist x y

theorem stable_iff_abs (L : ℝ) (f : X → ℝ) :
    Stable L f ↔ ∀ x y, |f x - f y| ≤ L * dist x y := by
  constructor
  · intro h x y
    have hy := h y x
    rw [dist_comm y x] at hy
    exact abs_le.mpr ⟨by linarith, by linarith [h x y]⟩
  · intro h x y
    linarith [(abs_le.mp (h x y)).2]

/-- This bound constrains the predictor, independently of the training model below. -/
theorem near_collision {Y : Type*} [PseudoMetricSpace Y] (f : X → Y)
    {L ε δ : ℝ} (hL : 0 ≤ L) (hf : ∀ x y, dist (f x) (f y) ≤ L * dist x y)
    {x y : X} {a b : Y} (hx : dist x y ≤ ε) (hy : δ ≤ dist a b) :
    max 0 ((δ - L * ε) / 2) ≤ max (dist (f x) a) (dist (f y) b) := by
  apply max_le (le_trans dist_nonneg (le_max_left _ _))
  have ha := dist_triangle a (f x) b
  rw [dist_comm a (f x)] at ha
  linarith only [ha, dist_triangle (f x) (f y) b, hf x y,
    mul_le_mul_of_nonneg_left hx hL, hy, le_max_left (dist (f x) a) (dist (f y) b),
    le_max_right (dist (f x) a) (dist (f y) b)]

structure Panel (I X : Type*) where
  x : I → X
  lo : I → ℝ
  hi : I → ℝ
  L : ℝ
  nonneg : 0 ≤ L

namespace Panel
variable (D : Panel I X)

def Fits (f : X → ℝ) : Prop :=
  Stable D.L f ∧ ∀ i, D.lo i ≤ f (D.x i) ∧ f (D.x i) ≤ D.hi i

def Compatible : Prop :=
  ∀ i j, D.lo i ≤ D.hi j + D.L * dist (D.x i) (D.x j)

theorem necessary {f : X → ℝ} (hf : D.Fits f) : D.Compatible := by
  intro i j
  exact (hf.2 i).1.trans ((hf.1 _ _).trans (add_le_add_right (hf.2 j).2 _))

variable [Fintype I] [Nonempty I]

def lower (q : X) : ℝ :=
  univ.sup' univ_nonempty fun i => D.lo i - D.L * dist (D.x i) q

def upper (q : X) : ℝ :=
  univ.inf' univ_nonempty fun i => D.hi i + D.L * dist (D.x i) q

def center (q : X) : ℝ := (D.lower q + D.upper q) / 2
def radius (q : X) : ℝ := (D.upper q - D.lower q) / 2

theorem lower_ge (q : X) (i : I) : D.lo i - D.L * dist (D.x i) q ≤ D.lower q :=
  le_sup' (fun j => D.lo j - D.L * dist (D.x j) q) (mem_univ i)

theorem upper_le (q : X) (i : I) : D.upper q ≤ D.hi i + D.L * dist (D.x i) q :=
  inf'_le (fun j => D.hi j + D.L * dist (D.x j) q) (mem_univ i)

theorem lower_stable : Stable D.L D.lower := by
  intro x y
  apply sup'_le
  intro i _
  have ht := mul_le_mul_of_nonneg_left (dist_triangle (D.x i) x y) D.nonneg
  linarith only [ht, D.lower_ge y i]

theorem lower_fits (h : D.Compatible) : D.Fits D.lower := by
  refine ⟨D.lower_stable, fun i => ⟨?_, ?_⟩⟩
  · simpa using D.lower_ge (D.x i) i
  · apply sup'_le
    intro j _
    linarith only [h j i]

theorem feasible_iff : (∃ f, D.Fits f) ↔ D.Compatible :=
  ⟨fun ⟨_, hf⟩ => D.necessary hf, fun h => ⟨_, D.lower_fits h⟩⟩

theorem enclosed {f : X → ℝ} (hf : D.Fits f) (q : X) :
    D.lower q ≤ f q ∧ f q ≤ D.upper q := by
  constructor
  · apply sup'_le
    intro i _
    linarith only [hf.1 (D.x i) q, (hf.2 i).1]
  · apply le_inf'
    intro i _
    have hv := hf.1 q (D.x i)
    rw [dist_comm] at hv
    linarith only [hv, (hf.2 i).2]

theorem ordered (h : D.Compatible) (q : X) : D.lower q ≤ D.upper q :=
  (D.enclosed (D.lower_fits h) q).2

/-- Exact identified set. Every interior value, as well as each endpoint,
is attained by a globally defined stable function on the input space. -/
theorem attainable_iff (h : D.Compatible) (q : X) (t : ℝ) :
    (∃ f, D.Fits f ∧ f q = t) ↔ D.lower q ≤ t ∧ t ≤ D.upper q := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact D.enclosed hf q
  · rintro ⟨hl, hu⟩
    let g := fun x => max (D.lower x) (t - D.L * dist q x)
    refine ⟨g, ⟨?_, ?_⟩, ?_⟩
    · intro x y
      apply max_le
      · exact (D.lower_stable x y).trans (add_le_add_right (le_max_left _ _) _)
      · have ht := mul_le_mul_of_nonneg_left (dist_triangle q x y) D.nonneg
        have hm : t - D.L * dist q y ≤ g y := le_max_right _ _
        linarith only [ht, hm]
    · intro i
      refine ⟨((D.lower_fits h).2 i).1.trans (le_max_left _ _), ?_⟩
      apply max_le ((D.lower_fits h).2 i).2
      rw [dist_comm]
      linarith only [hu, D.upper_le q i]
    · simp [g, max_eq_right hl]

theorem center_bound {f : X → ℝ} (hf : D.Fits f) (q : X) :
    |D.center q - f q| ≤ D.radius q := by
  obtain ⟨hl, hu⟩ := D.enclosed hf q
  unfold center radius
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem adversary (h : D.Compatible) (q : X) (t : ℝ) :
    ∃ f, D.Fits f ∧ D.radius q ≤ |t - f q| := by
  by_cases hm : D.center q ≤ t
  · refine ⟨D.lower, D.lower_fits h, ?_⟩
    apply le_trans _ (le_abs_self _)
    unfold center at hm
    unfold radius
    linarith
  · obtain ⟨f, hf, hv⟩ := (D.attainable_iff h q (D.upper q)).mpr ⟨D.ordered h q, le_rfl⟩
    refine ⟨f, hf, ?_⟩
    rw [hv]
    apply le_trans _ (neg_le_abs _)
    unfold center at hm
    unfold radius
    linarith

/-- Exact minimax absolute error, expressed as the smallest guaranteed error. -/
theorem guarantee_iff (h : D.Compatible) (q : X) (r : ℝ) :
    (∃ t : ℝ, ∀ f, D.Fits f → |t - f q| ≤ r) ↔ D.radius q ≤ r := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨f, hf, he⟩ := D.adversary h q t
    exact he.trans (ht f hf)
  · intro hr
    exact ⟨D.center q, fun _ hf => (D.center_bound hf q).trans hr⟩

/-- Adding compatible information cannot enlarge the worst case radius. -/
theorem radius_mono {J : Type*} [Fintype J] [Nonempty J] (E : Panel J X)
    (h : E.Compatible) (refineFits : ∀ f, E.Fits f → D.Fits f) (q : X) :
    E.radius q ≤ D.radius q :=
  (E.guarantee_iff h q _).mp ⟨D.center q, fun f hf => D.center_bound (refineFits f hf) q⟩

theorem radius_nonneg (h : D.Compatible) (q : X) : 0 ≤ D.radius q :=
  (abs_nonneg _).trans (D.center_bound (D.lower_fits h) q)

end Panel

section Coordinates
variable {G : Type*} [Fintype I] [Nonempty I]
  (D : G → Panel I X) (s : Finset G)

/-- Each output coordinate has independent feasibility constraints. -/
def boxRisk (q : X) : ℝ := (∑ j ∈ s, ((D j).radius q)^2) / (s.card : ℝ)

def mse (t v : G → ℝ) : ℝ := (∑ j ∈ s, (t j - v j)^2) / (s.card : ℝ)

theorem box_minimax (hs : s.Nonempty) (h : ∀ j, (D j).Compatible) (q : X) (r : ℝ) :
    (∃ t : G → ℝ, ∀ F : G → X → ℝ, (∀ j, (D j).Fits (F j)) →
      mse s t (fun j => F j q) ≤ r) ↔ boxRisk D s q ≤ r := by
  have hc : (0 : ℝ) < s.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  constructor
  · rintro ⟨t, ht⟩
    have hw := fun j => (D j).adversary (h j) q (t j)
    let F := fun j => Classical.choose (hw j)
    refine le_trans ?_ (ht F (fun j => (Classical.choose_spec (hw j)).1))
    apply div_le_div_of_nonneg_right _ hc.le
    apply sum_le_sum
    intro j _
    have he : (D j).radius q ≤ |t j - F j q| := (Classical.choose_spec (hw j)).2
    simpa only [sq_abs] using pow_le_pow_left₀ ((D j).radius_nonneg (h j) q) he 2
  · intro hr
    refine ⟨fun j => (D j).center q, fun F hf => le_trans ?_ hr⟩
    apply div_le_div_of_nonneg_right _ hc.le
    apply sum_le_sum
    intro j _
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ((D j).center_bound (hf j) q) 2
end Coordinates
end
end VCC

namespace VCC
namespace Panel
variable {X I : Type*} [PseudoMetricSpace X] [Fintype I] [Nonempty I]
  (D : Panel I X)

/-- Finite training data alone cannot certify a global slope upper bound.
At a query positively separated from all controls, even fixing an exact training
fit, arbitrary positive spikes are possible with a sufficiently large finite slope. -/
theorem unknown_slope_unbounded {f : X → ℝ} (hf : D.Fits f) (q : X)
    (sep : ∀ i, 0 < dist q (D.x i)) (t M : ℝ) :
    ∃ (L : ℝ) (g : X → ℝ), D.L ≤ L ∧ Stable L g ∧
      (∀ i, g (D.x i) = f (D.x i)) ∧ M < |g q - t| := by
  let b := t + M + 1
  let slope := fun i => (b - f (D.x i)) / dist q (D.x i)
  let L := max D.L (Finset.univ.sup' Finset.univ_nonempty slope)
  have hl : D.L ≤ L := le_max_left _ _
  have hn := D.nonneg.trans hl
  let g := fun x => max (f x) (b - L * dist q x)
  refine ⟨L, g, hl, ?_, ?_, ?_⟩
  · intro x y
    have h₁ : f y ≤ g y := le_max_left _ _
    have h₂ : b - L * dist q y ≤ g y := le_max_right _ _
    apply max_le
    · exact (hf.1 x y).trans (add_le_add h₁ (mul_le_mul_of_nonneg_right hl dist_nonneg))
    · have ht := mul_le_mul_of_nonneg_left (dist_triangle q x y) hn
      linarith only [ht, h₂]
  · intro i
    have he : slope i ≤ L := (Finset.le_sup' slope (Finset.mem_univ i)).trans (le_max_right _ _)
    have hv := (div_le_iff₀ (sep i)).mp he
    exact max_eq_left (by linarith only [hv])
  · have hh : b - L * dist q q ≤ g q := le_max_right _ _
    rw [dist_self, mul_zero, sub_zero] at hh
    apply lt_of_lt_of_le _ (le_abs_self _)
    unfold b at hh
    linarith
end Panel
end VCC
