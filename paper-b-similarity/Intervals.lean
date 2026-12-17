import Synthesis
import DimensionOne
namespace Budget
noncomputable section
open VCC VCC.OneDim
variable {m n : ℕ} {H : ℝ}

namespace Layout
variable (A : Layout m n H)

def line (i : Index m n) := A.posY i.1 +
  (if i.2.2 then A.d i.1 i.2.1 else -A.d i.1 i.2.1)
def y (i : Index m n) := A.site i 0

theorem line_distance (g : Fin (m+1)) (j : Fin (n+1)) (b : Bool) :
    dist (A.line (g,j,b)) (A.posY g) = A.d g j := by
  have h := (A.ok g j).1.trans (A.ok g j).2.2
  cases b <;> simp [line,Real.dist_eq,abs_of_nonneg h]

theorem line_remote {g l : Fin (m+1)} (h : g ≠ l) (j : Fin (n+1)) (b : Bool) :
    2 * A.R ≤ dist (A.line (l,j,b)) (A.posY g) := by
  have he := dist_triangle (A.posY l) (A.line (l,j,b)) (A.posY g)
  rw [dist_comm (A.posY l) (A.line _), A.line_distance] at he
  have hd := A.separation (Ne.symm h)
  rw [target,target,Realization.plane_dist, sub_self, zero_pow (by decide : 2 ≠ 0),
    zero_add, Real.sqrt_sq_eq_abs, ← Real.dist_eq] at hd
  linarith only [hd,he,A.upper l j]

theorem line_value (g : Fin (m+1)) {t u : ℝ} (ht : 0 < t) (hu : t ≤ 1)
    (hall : ∀ k, u ≤ A.d g k - A.c g k*t) (heq : ∃ k, u = A.d g k - A.c g k*t) :
    profile A.line A.y (A.posY g) t = u := by
  have low (i : Index m n) : u ≤ dist (A.line i) (A.posY g) - A.c i.1 i.2.1*t := by
    obtain ⟨l,k,b⟩ := i
    by_cases h : g = l
    · subst l
      rw [A.line_distance]
      exact hall k
    · have e := mul_le_of_le_one_right (A.ok l k).1 hu
      have hz := mul_nonneg (A.ok g 0).1 ht.le
      dsimp only
      linarith only [A.line_remote h k b, hall 0, A.upper g 0, (A.ok l k).2.2, A.upper l k, e,hz]
  apply le_antisymm
  · obtain ⟨k,hk⟩ := heq
    have h := pair ht A.line A.y (A.posY g) (g,k,false) (g,k,true)
    rw [A.line_distance,A.line_distance] at h
    change profile _ _ _ _ ≤ (A.d g k + A.d g k)/2 - ((A.c g k - -A.c g k)/2)*t at h
    linarith only [h,hk]
  · obtain ⟨a,b,hab⟩ := active ht A.line A.y (A.posY g)
    rw [hab]
    have h₁ := mul_le_mul_of_nonneg_right (abs_le.mp (A.bound a)).1 ht.le
    have h₂ := mul_le_mul_of_nonneg_right (abs_le.mp (A.bound b)).2 ht.le
    unfold y
    linarith only [low a,low b,h₁,h₂]

end Layout

def measured {I : Type*} (x y : I → ℝ) (H t : ℝ) :=
  blur x y H (max t 0)⁻¹ (inv_nonneg.mpr (le_max_right _ _))

theorem measured_eq {I : Type*} [Fintype I] [Nonempty I] (x y : I → ℝ) (q H t : ℝ) :
    t * (measured x y H t).radius q = profile x y q t + t*H := by
  unfold measured
  rw [padding,mul_add]
  rfl

theorem line_iff {t : ℕ → ℝ} {w : Fin (m+1) → ℕ → ℝ}
    (ht : ∀ i ≤ n, t i < t (i+1)) (hp : ∀ i ≤ n+1, 0 < t i ∧ t i ≤ 1) :
    cost (slopes t w) n ≤ H ↔
      ∃ (x y : Index m n → ℝ) (q : Fin (m+1) → ℝ) (b : ℕ → ℝ),
        (∀ i, |y i| ≤ H) ∧
        (∀ z, (measured x y H z).Fits (fun _ => 0)) ∧
        ∀ g j, j ≤ n+1 → t j * (measured x y H (t j)).radius (q g) = w g j - b j := by
  constructor
  · intro h
    obtain ⟨b,d,c,hok,hw⟩ := lift ht h
    let R := Finset.univ.sup' Finset.univ_nonempty
      (fun p : Fin (m+1) × Fin (n+1) => d p.1 p.2)
    have ub (g k) : d g k ≤ R :=
      Finset.le_sup' (fun p : Fin (m+1) × Fin (n+1) => d p.1 p.2) (Finset.mem_univ (g,k))
    have hR : 0 < R + 1 := by linarith only [(hok 0 0).1,(hok 0 0).2.2,ub 0 0]
    let A : Layout m n H := ⟨c,d,R+1,hR,hok,fun g k => by linarith only [ub g k]⟩
    have ha (i : Index m n) : |A.y i| ≤ H := (A.bound i).trans (A.ok _ _).2.1
    refine ⟨A.line,A.y,A.posY,fun j => b j - t j * H,ha,?_,?_⟩
    · intro z
      constructor
      · intro a b
        exact le_add_of_nonneg_right
          (mul_nonneg (measured A.line A.y H z).nonneg dist_nonneg)
      · intro i
        change A.y i - H ≤ 0 ∧ 0 ≤ A.y i + H
        constructor <;> linarith only [(abs_le.mp (ha i)).1,(abs_le.mp (ha i)).2]
    · intro g j hj
      rw [measured_eq,A.line_value g (hp j hj).1 (hp j hj).2 (hw g j hj).1 (hw g j hj).2]
      ring
  · rintro ⟨x,y,q,b,hy,_,hb⟩
    apply universal_lower ht (fun i hi => (hp i hi).1) x y q
    · intro a l
      linarith only [(abs_le.mp (hy a)).1,(abs_le.mp (hy l)).2]
    · refine ⟨fun j => b j + t j * H,?_⟩
      intro g j hj
      have h := hb g j hj
      rw [measured_eq] at h
      dsimp only
      linarith only [h]
end
end Budget
