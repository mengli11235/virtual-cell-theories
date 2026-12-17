import Realization

/-! Squared Chebyshev radius of a Euclidean lens in the plane. -/
namespace Lens
noncomputable section
open VCC.Realization

def mid (u v : Plane) : Plane := pt ((u 0+v 0)/2) ((u 1+v 1)/2)
def cap (u v z : Plane) := dist z u ≤ 11 ∧ dist z v ≤ 11
def risk (u v : Plane) : ℝ := 121 - dist u v ^ 2 / 4
def covers (u v : Plane) (B : ℝ) := ∃ p : Plane, ∀ z : Plane, cap u v z → dist z p ^ 2 ≤ B

theorem d2 (u v : Plane) : dist u v ^ 2 = (u 0-v 0)^2+(u 1-v 1)^2 := by
  rw [EuclideanSpace.dist_eq]
  simp only [Fin.sum_univ_two,Real.dist_eq,sq_abs]
  rw [Real.sq_sqrt (by positivity)]

theorem parallelogram (u v z : Plane) :
    dist z (mid u v)^2 = (dist z u ^ 2 + dist z v ^ 2)/2 - dist u v ^ 2/4 := by
  simp only [d2,mid]
  change (z 0 - (u 0+v 0)/2)^2 + (z 1 - (u 1+v 1)/2)^2 = _
  ring

theorem upper (u v z : Plane) (hz : cap u v z) : dist z (mid u v)^2 ≤ risk u v := by
  rw [parallelogram,risk]
  linarith only [pow_le_pow_left₀ dist_nonneg hz.1 2, pow_le_pow_left₀ dist_nonneg hz.2 2]

theorem offset (u v : Plane) (h : dist u v ≤ 2) :
    ∃ a b : ℝ, a^2+b^2=risk u v ∧ a*(u 0-v 0)+b*(u 1-v 1)=0 := by
  have hh : 0 ≤ risk u v := by
    unfold risk
    linarith only [pow_le_pow_left₀ dist_nonneg h 2]
  by_cases e : u = v
  · subst v
    exact ⟨Real.sqrt (risk u u),0, by rw [Real.sq_sqrt hh]; ring, by ring⟩
  · let c := Real.sqrt (risk u v)/dist u v
    have hd := (dist_pos.mpr e).ne'
    refine ⟨c*(u 1-v 1),-c*(u 0-v 0),?_,by ring⟩
    calc
      _ = c^2*((u 0-v 0)^2+(u 1-v 1)^2) := by ring
      _ = risk u v := by rw [← d2]; unfold c; rw [div_pow,Real.sq_sqrt hh,div_mul_cancel₀ _ (pow_ne_zero 2 hd)]

theorem boundary (u v : Plane) {a b : ℝ} (h : a^2+b^2=risk u v)
    (ho : a*(u 0-v 0)+b*(u 1-v 1)=0) :
    cap u v (pt ((u 0+v 0)/2+a) ((u 1+v 1)/2+b)) := by
  rw [risk,d2] at h
  have aux (z p : Plane) (hd : dist z p ^2 = 121) : dist z p ≤ 11 := by nlinarith
  constructor <;> apply aux <;> rw [d2] <;>
    change ((u 0+v 0)/2+a-_)^2+((u 1+v 1)/2+b-_)^2 = 121 <;> linarith only [h,ho]

theorem exact (u v : Plane) (h : dist u v ≤ 2) (B : ℝ) :
    covers u v B ↔ risk u v ≤ B := by
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨a,b,hs,ho⟩ := offset u v h
    have h₁ := hp _ (boundary u v hs ho)
    have h₂ := hp _ (boundary u v (a := -a) (b := -b) (by simpa using hs) (by linarith only [ho]))
    rw [d2] at h₁ h₂
    change ((u 0+v 0)/2+a-p 0)^2+((u 1+v 1)/2+b-p 1)^2 ≤ B at h₁
    change ((u 0+v 0)/2 + -a-p 0)^2+((u 1+v 1)/2 + -b-p 1)^2 ≤ B at h₂
    linarith only [h₁,h₂,hs,sq_nonneg ((u 0+v 0)/2-p 0),sq_nonneg ((u 1+v 1)/2-p 1)]
  · exact fun hb => ⟨mid u v,fun z hz => (upper u v z hz).trans hb⟩
end
end Lens
