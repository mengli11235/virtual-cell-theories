import Exact

/-! Exact scalar tests with prescribed training and query locations. -/
namespace Fixed
noncomputable section
open VCC Budget
variable {X I G : Type*} [PseudoMetricSpace X] [Fintype I] [Nonempty I]
variable (x : I → X) (y : I → ℝ) (q : X)

/-- A contact with one ordered pair, including diagonal pairs. -/
def bound (q : X) (t v : ℝ) (a b : I) :=
  dist (x a) q + dist (x b) q - 2*v - t*(y b - y a)

def Contacts (q : X) (t v : ℝ) :=
  (∀ a b, 0 ≤ bound x y q t v a b) ∧ ∃ a b, bound x y q t v a b = 0

theorem contact_iff {t : ℝ} (ht : 0 < t) (v : ℝ) :
    profile x y q t = v ↔ Contacts x y q t v := by
  obtain ⟨a,b,he⟩ := active ht x y q
  constructor
  · intro e
    exact ⟨fun i j => by unfold bound; linarith only [e, pair ht x y q i j],
      a,b,by unfold bound; linarith only [e,he]⟩
  · rintro ⟨h,i,j,hij⟩
    have hab := h a b
    unfold bound at hab hij
    linarith only [hab,hij,he,pair ht x y q i j]

theorem fit_iff {t : ℝ} (ht : 0 < t) :
    (∃ f, (exactData x y t).Fits f) ↔ ∀ a b, t*(y b-y a) ≤ dist (x a) (x b) := by
  rw [Panel.feasible_iff]
  constructor
  · intro h a b
    have e := mul_le_mul_of_nonneg_left (h b a) ht.le
    change t * y b ≤ t * (y a + (exactData x y t).L * dist (x b) (x a)) at e
    rw [mul_add, ← mul_assoc, rescale ht, one_mul, dist_comm] at e
    linarith only [e]
  · intro h a b
    change y a ≤ y b + (exactData x y t).L * dist (x a) (x b)
    apply le_of_mul_le_mul_left _ ht
    rw [mul_add, ← mul_assoc, rescale ht, one_mul, dist_comm]
    linarith only [h b a]

def Feasible {J : Type*} (x : I → X) (z : G → X) (t : J → ℝ)
    (w : G → J → ℝ) (H : ℝ) :=
  ∃ (y : I → ℝ) (b : J → ℝ), (∀ a c, y c - y a ≤ 2*H) ∧
    (∀ j, ∃ f, (exactData x y (t j)).Fits f) ∧
    ∀ g j, profile x y (z g) (t j) = w g j - b j

theorem fixed_iff {J : Type*} (z : G → X) (t : J → ℝ) (ht : ∀ j, 0 < t j)
    (w : G → J → ℝ) (H : ℝ) :
    Feasible x z t w H ↔
    ∃ (y : I → ℝ) (b : J → ℝ), (∀ a c, y c - y a ≤ 2*H) ∧
    (∀ j a c, t j * (y c-y a) ≤ dist (x a) (x c)) ∧
    ∀ g j, Contacts x y (z g) (t j) (w g j - b j) := by
  constructor
  · rintro ⟨u,b,hu,hf,hw⟩
    exact ⟨u,b,hu,fun j => (fit_iff x u (ht j)).mp (hf j),
      fun g j => (contact_iff x u _ (ht j) _).mp (hw g j)⟩
  · rintro ⟨u,b,hu,hf,hw⟩
    exact ⟨u,b,hu,fun j => (fit_iff x u (ht j)).mpr (hf j),
      fun g j => (contact_iff x u _ (ht j) _).mpr (hw g j)⟩

end
end Fixed
