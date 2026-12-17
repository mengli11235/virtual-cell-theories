import Incidence
import Lens
namespace VectorRisk
noncomputable section
open VCC.Realization DesignRisk Lens
variable {X I G : Type*} [PseudoMetricSpace X] [DecidableEq I]

def diam (y : I → Plane) (r : ℝ) := ∀ i j, dist (y i) (y j) ≤ r

def possible (D : Layout X I G) (y : I → Plane) (g : G) (z : Plane) :=
  ∀ i, dist z (y i) ≤ dist (D.x i) (D.q g)

def bounded (D : Layout X I G) (y : I → Plane) (g : G) (B : ℝ) :=
  ∃ p : Plane, ∀ z, possible D y g z → dist z p ^ 2 ≤ B

theorem possible_iff (D : Layout X I G) {g : G} {a b : I} (he : D.e g = {a,b})
    {y : I → Plane} (hy : diam y 2) (z : Plane) :
    possible D y g z ↔ cap (y a) (y b) z := by
  constructor
  · intro h
    exact ⟨(h a).trans (D.inside g a (by simp [he])).le,
      (h b).trans (D.inside g b (by simp [he])).le⟩
  · intro h i
    by_cases hi : i ∈ D.e g
    · rw [D.inside g i hi]
      rw [he,Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact h.1
      · exact h.2
    · linarith only [dist_triangle z (y a) (y i),hy a i,h.1,D.outside g i hi]

theorem threshold (D : Layout X I G) {g : G} {a b : I} (he : D.e g = {a,b})
    {y : I → Plane} (hy : diam y 2) {s : ℝ} (hs : 0 < s) :
    bounded D y g (121-s^2/4) ↔ s ≤ dist (y a) (y b) := by
  unfold bounded
  simp_rw [possible_iff D he hy]
  rw [show (∃ p : Plane, ∀ z, cap (y a) (y b) z → dist z p ^ 2 ≤ 121-s^2/4) ↔
    risk (y a) (y b) ≤ 121-s^2/4 from Lens.exact _ _ (hy a b) _]
  unfold risk
  constructor
  · intro h
    nlinarith [dist_nonneg (x:=y a) (y:=y b)]
  · intro h
    linarith only [pow_le_pow_left₀ hs.le h 2]

theorem width_iff (D : Layout X I G) (a b : G → I) (he : ∀ g, D.e g = {a g,b g})
    {s : ℝ} (hs : 0 < s) :
    (∃ y : I → Plane, diam y 2 ∧ ∀ g, bounded D y g (121-s^2/4)) ↔
    (∃ z : I → Plane, diam z (2/s) ∧ ∀ g, 1 ≤ dist (z (a g)) (z (b g))) := by
  have sc (t : ℝ) (ht : 0 < t) (u v : Plane) : dist (t • u) (t • v) = t * dist u v := by
    rw [dist_smul₀,Real.norm_eq_abs,abs_of_pos ht]
  constructor
  · rintro ⟨y,hy,h⟩
    refine ⟨fun i => s⁻¹ • y i,fun i j => ?_,fun g => ?_⟩
    · rw [sc _ (inv_pos.mpr hs),inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hy i j) hs.le
    · rw [sc _ (inv_pos.mpr hs),inv_mul_eq_div,le_div_iff₀ hs,one_mul]
      exact (threshold D (he g) hy hs).mp (h g)
  · rintro ⟨z,hz,h⟩
    let y := fun i => s • z i
    have hy : diam y 2 := by
      intro i j
      unfold y
      rw [sc _ hs,mul_comm]
      exact (le_div_iff₀ hs).mp (hz i j)
    refine ⟨y,hy,fun g => (threshold D (he g) hy hs).mpr ?_⟩
    unfold y
    rw [sc _ hs]
    exact le_mul_of_one_le_right hs.le (h g)

end
end VectorRisk
