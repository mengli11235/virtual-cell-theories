import NearLine
import Realization

/-! A concrete four-record Euclidean obstruction. -/
namespace VCC
namespace Example
noncomputable section
open Realization NearLine Finset

def sites (i : Fin 4) : Plane :=
  if i.val = 0 then pt (-8) 0 else if i.val = 1 then pt 12 0
  else if i.val = 2 then pt 25 9 else pt 34 0
def labels (i : Fin 4) : ℝ :=
  if i.val = 0 then 0 else if i.val = 1 then 12 else if i.val = 2 then 4 else -3
def P := pt 0 0
def Q := pt 25 0
def data : Panel (Fin 4) Plane := ⟨sites,labels,labels,1,by norm_num⟩

set_option maxHeartbeats 800000 in
theorem compatible : data.Compatible := by
  intro i j
  change labels i ≤ labels j + 1 * dist (sites i) (sites j)
  fin_cases i <;> fin_cases j <;> norm_num [sites,labels,plane_dist]
  all_goals
    have h₁ : (8 : ℝ) ≤ Real.sqrt 250 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have h₂ : (7 : ℝ) ≤ Real.sqrt 162 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have h₃ : (4 : ℝ) ≤ Real.sqrt 1170 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have h₄ : (12 : ℝ) ≤ Real.sqrt 400 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have h₅ : (3 : ℝ) ≤ Real.sqrt 1764 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have h₆ : (15 : ℝ) ≤ Real.sqrt 484 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    linarith

theorem value (p : Plane) (L a b : ℝ) (i j : Fin 4)
    (ha : labels i - L * dist (sites i) p = a)
    (hb : labels j + L * dist (sites j) p = b)
    (hh : ∀ k, labels k - L * dist (sites k) p ≤ a ∧ b ≤ labels k + L * dist (sites k) p) :
    rad data p L = (b-a)/2 := by
  have h₁ : univ.sup' univ_nonempty (fun k => labels k - L * dist (sites k) p) = a :=
    le_antisymm (sup'_le _ _ fun k _ => (hh k).1) (ha ▸ le_sup' (fun k => labels k - L * dist (sites k) p) (mem_univ i))
  have h₂ : univ.inf' univ_nonempty (fun k => labels k + L * dist (sites k) p) = b :=
    le_antisymm (hb ▸ inf'_le (fun k => labels k + L * dist (sites k) p) (mem_univ j)) (le_inf' _ _ fun k _ => (hh k).2)
  unfold rad data
  simp only [h₁,h₂]


/- The difference P minus Q is successively 1/2, -1/2, 1/2, -1/2. -/
set_option maxHeartbeats 1600000 in
theorem four_values :
    rad data P 1 = 4 ∧ rad data Q 1 = 7/2 ∧
    rad data P 2 = 14 ∧ rad data Q 2 = 29/2 ∧
    rad data P 3 = 24 ∧ rad data Q 3 = 47/2 ∧
    rad data P 4 = 32 ∧ rad data Q 4 = 65/2 := by
  have e8 : Real.sqrt 64 = 8 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have e12 : Real.sqrt 144 = 12 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have e34 : Real.sqrt 1156 = 34 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have e33 : Real.sqrt 1089 = 33 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have e13 : Real.sqrt 169 = 13 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have e9 : Real.sqrt 81 = 9 := (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have h : (25 : ℝ) ≤ Real.sqrt 706 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [value P 1 (0) 8 1 0]
    · norm_num
    · norm_num [labels,sites,P,plane_dist,e8,e12,e34,e33,e13,e9]
    · norm_num [labels,sites,P,plane_dist,e8,e12,e34,e33,e13,e9]
    · intro k
      fin_cases k <;> norm_num [labels,sites,P,plane_dist,e8,e12,e34,e33,e13,e9]
      all_goals constructor <;> linarith only [h]
  · rw [value Q 1 (-1) 6 1 ⟨3,by decide⟩]
    · norm_num
    · norm_num [labels,sites,Q,plane_dist,e8,e12,e34,e33,e13,e9]
    · norm_num [labels,sites,Q,plane_dist,e8,e12,e34,e33,e13,e9]
    · intro k
      fin_cases k <;> norm_num [labels,sites,Q,plane_dist,e8,e12,e34,e33,e13,e9]
  · rw [value P 2 (-12) 16 1 0]
    · norm_num
    · norm_num [labels,sites,P,plane_dist,e8,e12,e34,e33,e13,e9]
    · norm_num [labels,sites,P,plane_dist,e8,e12,e34,e33,e13,e9]
    · intro k
      fin_cases k <;> norm_num [labels,sites,P,plane_dist,e8,e12,e34,e33,e13,e9]
      all_goals constructor <;> linarith only [h]
  · rw [value Q 2 (-14) 15 2 ⟨3,by decide⟩]
    · norm_num
    · norm_num [labels,sites,Q,plane_dist,e8,e12,e34,e33,e13,e9]
    · norm_num [labels,sites,Q,plane_dist,e8,e12,e34,e33,e13,e9]
    · intro k
      fin_cases k <;> norm_num [labels,sites,Q,plane_dist,e8,e12,e34,e33,e13,e9]
  · rw [value P 3 (-24) 24 1 0]
    · norm_num
    · norm_num [labels,sites,P,plane_dist,e8,e12,e34,e33,e13,e9]
    · norm_num [labels,sites,P,plane_dist,e8,e12,e34,e33,e13,e9]
    · intro k
      fin_cases k <;> norm_num [labels,sites,P,plane_dist,e8,e12,e34,e33,e13,e9]
      all_goals constructor <;> linarith only [h]
  · rw [value Q 3 (-23) 24 2 ⟨3,by decide⟩]
    · norm_num
    · norm_num [labels,sites,Q,plane_dist,e8,e12,e34,e33,e13,e9]
    · norm_num [labels,sites,Q,plane_dist,e8,e12,e34,e33,e13,e9]
    · intro k
      fin_cases k <;> norm_num [labels,sites,Q,plane_dist,e8,e12,e34,e33,e13,e9]
  · rw [value P 4 (-32) 32 0 0]
    · norm_num
    · norm_num [labels,sites,P,plane_dist,e8,e12,e34,e33,e13,e9]
    · norm_num [labels,sites,P,plane_dist,e8,e12,e34,e33,e13,e9]
    · intro k
      fin_cases k <;> norm_num [labels,sites,P,plane_dist,e8,e12,e34,e33,e13,e9]
      all_goals constructor <;> linarith only [h]
  · rw [value Q 4 (-32) 33 2 ⟨3,by decide⟩]
    · norm_num
    · norm_num [labels,sites,Q,plane_dist,e8,e12,e34,e33,e13,e9]
    · norm_num [labels,sites,Q,plane_dist,e8,e12,e34,e33,e13,e9]
    · intro k
      fin_cases k <;> norm_num [labels,sites,Q,plane_dist,e8,e12,e34,e33,e13,e9]

/-- Any line coordinates which preserve the required distances up to ε
must incur at least 1/18 additive error. -/
theorem obstruction (x : Fin 4 → ℝ) (p q ε : ℝ) (hn : 0 ≤ ε)
    (hd : ∀ i j, dist (sites i) (sites j) ≤ dist (x i) (x j) + ε)
    (hp : ∀ i, |dist (sites i) P - dist (x i) p| ≤ ε)
    (hq : ∀ i, |dist (sites i) Q - dist (x i) q| ≤ ε) :
    1/18 ≤ ε := by
  obtain ⟨a,b,c,d,e,f,g,k⟩ := four_values
  have r := distortion_lower_bound data compatible x Q P q p 0 ε (1/2)
    (by intro i; simp [data]) hn hd hq hp 1 2 3 4 (by norm_num [data])
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [a,b]; norm_num) (by rw [c,d]; norm_num)
    (by rw [e,f]; norm_num) (by rw [g,k]; norm_num)
  have dl : data.L = 1 := rfl
  rw [dl] at r
  linarith only [r]

end
end Example
end VCC
