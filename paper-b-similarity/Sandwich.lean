import Prediction

/-!
# What similarity to the references determines

For exact data, the minimax radius at a query `q` lies between `L ρ - H` and `L ρ`, where
`ρ` is the distance from `q` to its nearest reference and `H` is the half range of the labels.
If one query is closer to an exact reference than every reference is to another query, by more
than `H / L`, it is strictly easier, whatever the labels are.
-/
namespace VCC.Panel
open Finset
variable {X I : Type*} [PseudoMetricSpace X] (D : Panel I X) [Fintype I] [Nonempty I]

/-- The radius is at most `L` times the distance to any exactly observed reference. -/
theorem radius_le_of_exact (a : I) (h : D.lo a = D.hi a) (q : X) :
    D.radius q ≤ D.L * dist (D.x a) q := by
  have hu := D.upper_le q a
  have hl := D.lower_ge q a
  unfold radius
  rw [h] at hl
  linarith

/-- With every interval inside `[c - H, c + H]` and every reference at distance at least `ρ`
from `q`, the radius is at least `L ρ - H`. -/
theorem radius_ge (c H ρ : ℝ) (hlo : ∀ i, c - H ≤ D.hi i) (hhi : ∀ i, D.lo i ≤ c + H)
    (q : X) (hρ : ∀ i, ρ ≤ dist (D.x i) q) : D.L * ρ - H ≤ D.radius q := by
  have hu : c - H + D.L * ρ ≤ D.upper q := by
    unfold upper
    apply le_inf'
    intro i _
    have := mul_le_mul_of_nonneg_left (hρ i) D.nonneg
    linarith [hlo i]
  have hl : D.lower q ≤ c + H - D.L * ρ := by
    unfold lower
    apply sup'_le
    intro i _
    have := mul_le_mul_of_nonneg_left (hρ i) D.nonneg
    linarith [hhi i]
  unfold radius
  linarith

/-- Similarity decides the ranking outside a band of width `H / L`. -/
theorem easier_of_closer (c H ρ₁ : ℝ) (hlo : ∀ i, c - H ≤ D.hi i) (hhi : ∀ i, D.lo i ≤ c + H)
    (q₁ q₂ : X) (hρ : ∀ i, ρ₁ ≤ dist (D.x i) q₁) (a : I) (ha : D.lo a = D.hi a)
    (hgap : D.L * dist (D.x a) q₂ < D.L * ρ₁ - H) : D.radius q₂ < D.radius q₁ :=
  lt_of_le_of_lt (D.radius_le_of_exact a ha q₂)
    (lt_of_lt_of_le hgap (D.radius_ge c H ρ₁ hlo hhi q₁ hρ))

end VCC.Panel
