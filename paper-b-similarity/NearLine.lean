import DimensionOne

/-!
# A quantitative obstruction to approximate line representations

Only contraction of training distances matters. Both signs of distortion
matter for the training-to-query distances. No constraint on the distance
between the queries is used. Intervals may have different widths.
-/
namespace VCC
namespace NearLine
noncomputable section
open Finset OneDim
variable {I X : Type*} [Fintype I] [Nonempty I] [PseudoMetricSpace X]
variable (D : Panel I X)

def rad (p : X) (L : ℝ) : ℝ :=
  ((univ.inf' univ_nonempty fun i => D.hi i + L * dist (D.x i) p) -
    (univ.sup' univ_nonempty fun i => D.lo i - L * dist (D.x i) p)) / 2

theorem rad_eq (p : X) (L : ℝ) (h : 0 ≤ L) :
    rad D p L = ({D with L := L, nonneg := h} : Panel I X).radius p := rfl

/-- One common set of exact labels for the line at every larger budget. -/
theorem shadow (hc : D.Compatible) (x : I → ℝ) (δ : ℝ)
    (hδ : ∀ i j, dist (D.x i) (D.x j) ≤ dist (x i) (x j) + δ) :
    ∃ z : I → ℝ, (∀ i, D.lo i ≤ z i ∧ z i ≤ D.hi i + D.L * δ) ∧
      ∀ L (h : 0 ≤ L), D.L ≤ L → (experiment x z L h).Compatible := by
  let E : Panel I ℝ := ⟨x,D.lo,fun i => D.hi i + D.L * δ,D.L,D.nonneg⟩
  have he : E.Compatible := by
    intro i j
    change D.lo i ≤ D.hi j + D.L * δ + D.L * dist (x i) (x j)
    linarith only [hc i j, mul_le_mul_of_nonneg_left (hδ i j) D.nonneg]
  refine ⟨fun i => E.lower (x i), (E.lower_fits he).2, ?_⟩
  intro L h hL i j
  change E.lower (x i) ≤ E.lower (x j) + L * dist (x i) (x j)
  exact (E.lower_stable (x i) (x j)).trans
    (add_le_add_left (mul_le_mul_of_nonneg_right hL dist_nonneg) _)

theorem sandwich (x z : I → ℝ) (W b : ℝ)
    (hw : ∀ i, D.hi i - D.lo i ≤ W)
    (hz : ∀ i, D.lo i ≤ z i ∧ z i ≤ D.hi i + b)
    (p : X) (a ρ : ℝ) (hp : ∀ i, |dist (D.x i) p - dist (x i) a| ≤ ρ)
    (L : ℝ) (hl : 0 ≤ L) :
    -b/2 - L*ρ ≤ rad D p L - (experiment x z L hl).radius a ∧
    rad D p L - (experiment x z L hl).radius a ≤ W + b/2 + L*ρ := by
  let E : Panel I X := {D with L := L, nonneg := hl}
  let F := experiment x z L hl
  have dx (i : I) := mul_le_mul_of_nonneg_left (abs_le.mp (hp i)).1 hl
  have dy (i : I) := mul_le_mul_of_nonneg_left (abs_le.mp (hp i)).2 hl
  have u₁ : F.upper a - b - L*ρ ≤ E.upper p := by
    apply le_inf'
    intro i _
    have hi : F.upper a ≤ z i + L * dist (x i) a := F.upper_le _ i
    change _ ≤ D.hi i + L * dist (D.x i) p
    linarith only [hi, (hz i).2, dx i]
  have u₂ : E.upper p - W - L*ρ ≤ F.upper a := by
    apply le_inf'
    intro i _
    have hi : E.upper p ≤ D.hi i + L * dist (D.x i) p := E.upper_le _ i
    change _ ≤ z i + L * dist (x i) a
    linarith only [hi, hw i, (hz i).1, dy i]
  have l₁ : E.lower p ≤ F.lower a + L*ρ := by
    apply sup'_le
    intro i _
    have hi : z i - L * dist (x i) a ≤ F.lower a := F.lower_ge _ i
    change D.lo i - L * dist (D.x i) p ≤ _
    linarith only [hi, (hz i).1, dx i]
  have l₂ : F.lower a ≤ E.lower p + W + b + L*ρ := by
    apply sup'_le
    intro i _
    have hi : D.lo i - L * dist (D.x i) p ≤ E.lower p := E.lower_ge _ i
    change z i - L * dist (x i) a ≤ _
    linarith only [hi, hw i, (hz i).2, dy i]
  change -b/2 - L*ρ ≤ E.radius p - F.radius a ∧ E.radius p - F.radius a ≤ W + b/2 + L*ρ
  unfold Panel.radius
  constructor <;> linarith only [u₁,u₂,l₁,l₂]

/-- Four alternating observations with sufficiently large signed gaps rule
out every approximate line representation with the specified tolerances. -/
theorem robust_limit (hc : D.Compatible) (x : I → ℝ) (p q : X) (a b W δ ρ : ℝ)
    (hw : ∀ i, D.hi i - D.lo i ≤ W)
    (hδ : ∀ i j, dist (D.x i) (D.x j) ≤ dist (x i) (x j) + δ)
    (hp : ∀ i, |dist (D.x i) p - dist (x i) a| ≤ ρ)
    (hq : ∀ i, |dist (D.x i) q - dist (x i) b| ≤ ρ)
    (t u v w : ℝ) (hbase : D.L ≤ t) (ht : 0 < t) (hu : t < u) (hv : u < v) (hs : v < w)
    (h₁ : rad D p t + (W + D.L*δ + 2*t*ρ) < rad D q t)
    (h₂ : rad D q u + (W + D.L*δ + 2*u*ρ) < rad D p u)
    (h₃ : rad D p v + (W + D.L*δ + 2*v*ρ) < rad D q v)
    (h₄ : rad D q w + (W + D.L*δ + 2*w*ρ) < rad D p w) : False := by
  obtain ⟨z,hz,hc'⟩ := shadow D hc x δ hδ
  obtain ⟨F,G,he,hno⟩ := one_dimensional_limit x z a b
  have transfer (L : ℝ) (hl : D.L ≤ L) :
      (rad D p L + (W + D.L*δ + 2*L*ρ) < rad D q L → F L < G L) ∧
      (rad D q L + (W + D.L*δ + 2*L*ρ) < rad D p L → G L < F L) := by
    have nn := D.nonneg.trans hl
    obtain ⟨ef,eg⟩ := he L nn (hc' L nn hl)
    obtain ⟨f₁,f₂⟩ := sandwich D x z W (D.L*δ) hw hz p a ρ hp L nn
    obtain ⟨g₁,g₂⟩ := sandwich D x z W (D.L*δ) hw hz q b ρ hq L nn
    rw [ef,eg]
    constructor <;> intro h <;> linarith only [f₁,f₂,g₁,g₂,h]
  exact hno t u v w ht hu hv hs ((transfer t hbase).1 h₁)
    ((transfer u (by linarith only [hbase,hu])).2 h₂)
    ((transfer v (by linarith only [hbase,hu,hv])).1 h₃)
    ((transfer w (by linarith only [hbase,hu,hv,hs])).2 h₄)

/-- A lower bound on uniform additive distortion. If the alternating
margin exceeds the maximum interval width, the bound is positive. -/
theorem distortion_lower_bound (hc : D.Compatible) (x : I → ℝ) (p q : X) (a b W ε γ : ℝ)
    (hw : ∀ i, D.hi i - D.lo i ≤ W) (hn : 0 ≤ ε)
    (hd : ∀ i j, dist (D.x i) (D.x j) ≤ dist (x i) (x j) + ε)
    (hp : ∀ i, |dist (D.x i) p - dist (x i) a| ≤ ε)
    (hq : ∀ i, |dist (D.x i) q - dist (x i) b| ≤ ε)
    (t u v w : ℝ) (hbase : D.L ≤ t) (ht : 0 < t) (hu : t < u) (hv : u < v) (hs : v < w)
    (h₁ : rad D p t + γ ≤ rad D q t)
    (h₂ : rad D q u + γ ≤ rad D p u)
    (h₃ : rad D p v + γ ≤ rad D q v)
    (h₄ : rad D q w + γ ≤ rad D p w) :
    (γ - W) / (D.L + 2*w) ≤ ε := by
  apply (div_le_iff₀ (by linarith only [D.nonneg,ht,hu,hv,hs] : 0 < D.L + 2*w)).mpr
  by_contra! h
  have temp (L : ℝ) (hl : L ≤ w) : W + D.L*ε + 2*L*ε < γ := by
    linarith only [h, mul_le_mul_of_nonneg_right hl hn]
  exact robust_limit D hc x p q a b W ε ε hw hd hp hq t u v w hbase ht hu hv hs
    (by linarith only [h₁,temp t (hu.trans (hv.trans hs)).le])
    (by linarith only [h₂,temp u (hv.trans hs).le])
    (by linarith only [h₃,temp v hs.le])
    (by linarith only [h₄,temp w le_rfl])

end
end NearLine
end VCC
