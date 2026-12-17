import Contrast

namespace Noise.Illustration
/-- Controls are 1. Auxiliary levels 0 and 1 have nominal target zero.
Their two unknown target values interpolate linearly at s. -/
def answer (a b s : ℝ) := (1-s)*a + s*b

theorem fixed_upper {a b ε : ℝ} (ha : |a| ≤ ε) (hb : |b| ≤ ε) (s : ℝ) :
    |answer a b s| ≤ ε*(1+2*|s|) := by
  have he := (abs_nonneg a).trans ha
  have u := abs_sub (1:ℝ) s
  rw [abs_one] at u
  unfold answer
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  calc
    _ ≤ (1+|s|)*ε + |s| * ε :=
      add_le_add (mul_le_mul u ha (abs_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_left hb (abs_nonneg _))
    _ = _ := by ring

theorem arbitrarily_small_iff (s t : ℝ) :
    (∀ ε : ℝ, 0 < ε → ∃ a b, |a| < ε ∧ |b| < ε ∧ answer a b s = t) ↔ t = 0 := by
  constructor
  · intro h
    by_contra n
    have r : 0 < 1+2*|s| := by positivity
    have m : 0 < |t|/2/(1+2*|s|) := by have := abs_pos.mpr n; positivity
    obtain ⟨a,b,u,v,e⟩ := h _ m
    have g := fixed_upper u.le v.le s
    rw [e,div_mul_cancel₀ _ r.ne'] at g
    linarith [abs_pos.mpr n]
  · rintro rfl ε d
    exact ⟨0,0,by simpa,by simpa,by simp [answer]⟩

theorem unbounded {ε : ℝ} (e : 0 < ε) (t : ℝ) :
    ∃ a b s, |a| < ε ∧ |b| < ε ∧ answer a b s = t := by
  refine ⟨0,ε/2,t/(ε/2),by simpa,?_,?_⟩
  · rw [abs_of_pos (by positivity)]; linarith
  · unfold answer
    rw [mul_zero,zero_add,div_mul_cancel₀ _ (by positivity)]

def Guarantee (ε B y r : ℝ) := ∀ a b s, |a| ≤ ε → |b| ≤ ε → |s| ≤ B →
    |answer a b s - y| ≤ r

theorem exact_radius {ε B : ℝ} (he : 0 ≤ ε) (hB : 0 ≤ B) :
    Guarantee ε B 0 (ε*(1+2*B)) ∧
    ∀ y r, Guarantee ε B y r → ε*(1+2*B) ≤ r := by
  constructor
  · intro a b s ha hb hs
    rw [sub_zero]
    exact (fixed_upper ha hb s).trans (mul_le_mul_of_nonneg_left (by linarith) he)
  · intro y r t
    have p : |ε| ≤ ε := (abs_of_nonneg he).le
    have n : |-ε| ≤ ε := by rwa [abs_neg]
    have z : |-B| ≤ B := by rw [abs_neg,abs_of_nonneg hB]
    have h := (abs_le.mp (t ε (-ε) (-B) p n z)).2
    have g := (abs_le.mp (t (-ε) ε (-B) n p z)).1
    unfold answer at h g
    linarith

/-- One fixed exact linear model with two different underlying controls.
Bounded readout noise alone can make them indistinguishable. -/
theorem same_reading {δ : ℝ} (d : 0 < δ) (f : ℝ → ℝ) :
    (∃ g : ℝ → ℝ, ∀ c, g (δ*c) = c) ∧
    |δ*1 - 0| ≤ δ ∧ |δ*(-1) - 0| ≤ δ ∧
    (1 ≤ |f 0 - 1| ∨ 1 ≤ |f 0 - (-1)|) := by
  obtain ⟨g,h,_⟩ := tiny_control δ d
  refine ⟨⟨g,h⟩,by simp [abs_of_pos d],by simp [abs_of_pos d],?_⟩
  by_cases a : f 0 ≤ 0
  · exact Or.inl (le_trans (by linarith) (neg_le_abs _))
  · exact Or.inr (le_trans (by linarith) (le_abs_self _))
end Noise.Illustration
