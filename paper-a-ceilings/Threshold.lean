import Example
namespace Noise.Illustration

/-- The two rows are (control, raw post level). Clean values can vary independently. -/
def Boxes (ε x y p q : ℝ) :=
  |x-1| ≤ ε ∧ |y-1| ≤ ε ∧ |p| ≤ ε ∧ |q-1| ≤ ε

theorem det_bound {ε x y p q : ℝ} (h : Boxes ε x y p q) (e : ε ≤ 1) :
    1-3*ε ≤ x*q - y*p := by
  obtain ⟨a,b,c,d⟩ := h
  have xlo : 1-ε ≤ x := by linarith [(abs_le.mp a).1]
  have qlo : 1-ε ≤ q := by linarith [(abs_le.mp d).1]
  have yhi : |y| ≤ 1+ε := by
    have t := abs_sub_abs_le_abs_sub y 1
    rw [abs_one] at t
    linarith
  have u := mul_le_mul xlo qlo (by linarith) (by linarith)
  have v : y*p ≤ (1+ε)*ε := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul yhi c (abs_nonneg _) ((abs_nonneg y).trans yhi)
  linarith

/-- Nonzero determinant gives two linear combinations with the same control and
different changes from baseline. No regularity of the predictor is needed. -/
theorem two_combinations {ε x y p q : ℝ} (h : Boxes ε x y p q) (e : ε < 1/3) :
    ¬ ∃ f : ℝ → ℝ, ∀ a b : ℝ, f (a*x+b*y) = a*(p-x)+b*(q-y) := by
  rintro ⟨f,r⟩
  have z := r 0 0
  have t := r (-y) x
  rw [show -y*x+x*y = 0 by ring] at t
  simp only [zero_mul,add_zero] at z
  linarith [det_bound h (by linarith)]

theorem threshold (ε : ℝ) :
    (∃ x y p q, Boxes ε x y p q ∧
      ∃ f : ℝ → ℝ, ∀ a b : ℝ, f (a*x+b*y) = a*(p-x)+b*(q-y)) ↔ 1/3 ≤ ε := by
  constructor
  · rintro ⟨_,_,_,_,h,r⟩
    exact le_of_not_gt (fun n => two_combinations h n r)
  · intro e
    refine ⟨2/3,4/3,1/3,2/3,?_,fun s => -s/2,?_⟩
    · unfold Boxes
      simp only [abs_le]
      constructor <;> first | linarith | (repeat' constructor) <;> linarith
    · intro a b
      ring
end Noise.Illustration
