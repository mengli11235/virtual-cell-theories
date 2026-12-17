import Lift
namespace Budget
noncomputable section
open Finset VCC
variable {X I G : Type*} [PseudoMetricSpace X] [Fintype I] [Nonempty I]
def exactData (x : I → X) (y : I → ℝ) (t : ℝ) : Panel I X :=
  ⟨x,y,y,(max t 0)⁻¹,inv_nonneg.mpr (le_max_right _ _)⟩

def profile (x : I → X) (y : I → ℝ) (q : X) (t : ℝ) :=
  t * (exactData x y t).radius q

omit [PseudoMetricSpace X] [Fintype I] [Nonempty I] in
theorem rescale {t : ℝ} (hp : 0 < t) (x : I → X) (y : I → ℝ) :
    t * (exactData x y t).L = 1 := by
  simp only [exactData, max_eq_left hp.le, mul_inv_cancel₀ hp.ne']

theorem pair {t : ℝ} (hp : 0 < t) (x : I → X) (y : I → ℝ) (q : X) (a b : I) :
    profile x y q t ≤ (dist (x a) q + dist (x b) q) / 2 - ((y b - y a)/2)*t := by
  let D := exactData x y t
  have up : D.upper q ≤ y a + D.L * dist (x a) q := D.upper_le _ a
  have lo : y b - D.L * dist (x b) q ≤ D.lower q := D.lower_ge _ b
  have h₁ := mul_le_mul_of_nonneg_left up hp.le
  have h₂ := mul_le_mul_of_nonneg_left lo hp.le
  have e : t * D.L = 1 := rescale hp x y
  change t * ((D.upper q - D.lower q)/2) ≤ _
  linarith only [h₁,h₂,congrArg (fun z => z * dist (x a) q) e,
    congrArg (fun z => z * dist (x b) q) e]

theorem active {t : ℝ} (hp : 0 < t) (x : I → X) (y : I → ℝ) (q : X) :
    ∃ a b, profile x y q t =
      (dist (x a) q + dist (x b) q) / 2 - ((y b - y a)/2)*t := by
  let D := exactData x y t
  obtain ⟨a,_,ha⟩ := exists_mem_eq_inf' univ_nonempty (fun i => y i + D.L * dist (x i) q)
  obtain ⟨b,_,hb⟩ := exists_mem_eq_sup' univ_nonempty (fun i => y i - D.L * dist (x i) q)
  have up : D.upper q = y a + D.L * dist (x a) q := ha
  have lo : D.lower q = y b - D.L * dist (x b) q := hb
  refine ⟨a,b,?_⟩
  change t * ((D.upper q - D.lower q)/2) = _
  rw [up,lo]
  have h (d : ℝ) : t * D.L * d = d := by
    have e : t * D.L = 1 := rescale hp x y
    rw [e,one_mul]
  linarith only [h (dist (x a) q),h (dist (x b) q)]

theorem supported {n : ℕ} {t : ℕ → ℝ} (ht : ∀ j ≤ n+1, 0 < t j)
    (x : I → X) (y : I → ℝ) (q : X) {H : ℝ} (hy : ∀ a b, y b - y a ≤ 2 * H) :
    Supported t (fun j => profile x y q (t j)) n H := by
  intro i hi
  obtain ⟨a,b,he⟩ := active (ht i hi) x y q
  refine ⟨(y b - y a)/2,?_,by linarith only [hy a b],?_⟩
  · have h : 0 ≤ (y b - y a) * t i := by
      linarith only [he,pair (ht i hi) x y q b a]
    exact div_nonneg (nonneg_of_mul_nonneg_left h (ht i hi)) (by norm_num)
  · intro j hj
    dsimp only
    linarith only [he,pair (ht j hj) x y q a b]

variable [Fintype G] [Nonempty G]

/-- A table records differences: its entries are normalized radii
up to an arbitrary common number in each column. -/
def Matches (x : I → X) (y : I → ℝ) (q : G → X) (t : ℕ → ℝ)
    (w : G → ℕ → ℝ) (n : ℕ) : Prop :=
  ∃ b : ℕ → ℝ, ∀ g j, j ≤ n+1 → profile x y (q g) (t j) = w g j - b j

theorem universal_lower {n : ℕ} {t : ℕ → ℝ} {w : G → ℕ → ℝ} {H : ℝ}
    (ht : ∀ j ≤ n, t j < t (j+1)) (hp : ∀ j ≤ n+1, 0 < t j)
    (x : I → X) (y : I → ℝ) (q : G → X) (hy : ∀ a b, y b - y a ≤ 2 * H)
    (h : Matches x y q t w n) : cost (slopes t w) n ≤ H := by
  obtain ⟨b,hb⟩ := h
  apply necessary ht b
  intro g i hi
  obtain ⟨c,h₁,h₂,h₃⟩ := supported hp x y (q g) hy i hi
  refine ⟨c,h₁,h₂,?_⟩
  intro j hj
  have hv := h₃ j hj
  dsimp only at hv
  rw [hb g j hj, hb g i hi] at hv
  exact hv
end
end Budget
