import Exact
import Realization

/-! Synthesis on a Euclidean plane. -/
namespace Budget
noncomputable section
open Finset VCC VCC.Realization

structure Layout (m n : ℕ) (H : ℝ) where
  c : Fin (m+1) → Fin (n+1) → ℝ
  d : Fin (m+1) → Fin (n+1) → ℝ
  R : ℝ
  pos : 0 < R
  ok : ∀ g k, 0 ≤ c g k ∧ c g k ≤ H ∧ c g k ≤ d g k
  upper : ∀ g k, d g k ≤ R

abbrev Index (m n : ℕ) := Fin (m+1) × Fin (n+1) × Bool
variable {m n : ℕ} {H : ℝ}
namespace Layout
variable (A : Layout m n H)
def posY (g : Fin (m+1)) := 3 * A.R * (g.val : ℝ)
def target (g : Fin (m+1)) := pt 0 (A.posY g)
def site (i : Index m n) :=
  let g := i.1
  let j := i.2.1
  pt (if i.2.2 then A.c g j else -A.c g j)
    (A.posY g + Real.sqrt (A.d g j ^ 2 - A.c g j ^ 2))

theorem local_dist (g : Fin (m+1)) (j : Fin (n+1)) (b : Bool) :
    dist (A.site (g,j,b)) (A.target g) = A.d g j := by
  obtain ⟨hp,_,hd⟩ := A.ok g j
  have hsq := sub_nonneg.mpr (pow_le_pow_left₀ hp hd 2)
  cases b <;> simp only [site,target,plane_dist,Bool.false_eq_true,if_false,if_true,
    sub_zero,add_sub_cancel_left,neg_sq,Real.sq_sqrt hsq,add_sub_cancel,Real.sqrt_sq (hp.trans hd)]

theorem separation {g k : Fin (m+1)} (h : g ≠ k) :
    3 * A.R ≤ dist (A.target g) (A.target k) := by
  have hv := PiLp.dist_apply_le (A.target g) (A.target k) 1
  rw [Real.dist_eq] at hv
  change |A.posY g - A.posY k| ≤ _ at hv
  apply le_trans _ hv
  have hu : g.val ≠ k.val := fun e => h (Fin.ext e)
  unfold posY
  rcases lt_or_gt_of_ne hu with he | he
  · have ht : (g.val : ℝ) + 1 ≤ k.val := by exact_mod_cast he
    apply le_trans _ (neg_le_abs _)
    nlinarith only [mul_le_mul_of_nonneg_left ht A.pos.le]
  · have ht : (k.val : ℝ) + 1 ≤ g.val := by exact_mod_cast he
    apply le_trans _ (le_abs_self _)
    nlinarith only [mul_le_mul_of_nonneg_left ht A.pos.le]

theorem remote {g k : Fin (m+1)} (h : g ≠ k) (j : Fin (n+1)) (b : Bool) :
    2 * A.R ≤ dist (A.site (k,j,b)) (A.target g) := by
  have he := dist_triangle (A.target k) (A.site (k,j,b)) (A.target g)
  rw [dist_comm (A.target k) (A.site _), A.local_dist] at he
  linarith only [A.separation (Ne.symm h), he, A.upper k j]

theorem bound (i : Index m n) : |A.site i 0| ≤ A.c i.1 i.2.1 := by
  change |if i.2.2 then A.c i.1 i.2.1 else -A.c i.1 i.2.1| ≤ _
  split <;> simp [abs_of_nonneg (A.ok i.1 i.2.1).1]

theorem match_value (g : Fin (m+1)) {t u : ℝ} (ht : 0 < t) (hu : t ≤ 1)
    (hall : ∀ k, u ≤ A.d g k - A.c g k*t) (heq : ∃ k, u = A.d g k - A.c g k*t) :
    profile A.site (fun i => A.site i 0) (A.target g) t = u := by
  have low (i : Index m n) : u ≤ dist (A.site i) (A.target g) - A.c i.1 i.2.1*t := by
    obtain ⟨l,k,b⟩ := i
    by_cases h : g = l
    · subst l
      rw [A.local_dist]
      exact hall k
    · have e := mul_le_of_le_one_right (A.ok l k).1 hu
      have hz := mul_nonneg (A.ok g 0).1 ht.le
      dsimp only
      linarith only [A.remote h k b, hall 0, A.upper g 0, (A.ok l k).2.2, A.upper l k, e,hz]
  apply le_antisymm
  · obtain ⟨k,hk⟩ := heq
    have h := pair ht A.site (fun i => A.site i 0) (A.target g) (g,k,false) (g,k,true)
    rw [A.local_dist,A.local_dist] at h
    change profile _ _ _ _ ≤ (A.d g k + A.d g k)/2 - ((A.c g k - -A.c g k)/2)*t at h
    linarith only [h,hk]
  · obtain ⟨a,b,hab⟩ := active ht A.site (fun i => A.site i 0) (A.target g)
    rw [hab]
    have h₁ := mul_le_mul_of_nonneg_right (abs_le.mp (A.bound a)).1 ht.le
    have h₂ := mul_le_mul_of_nonneg_right (abs_le.mp (A.bound b)).2 ht.le
    linarith only [low a,low b,h₁,h₂]

end Layout

theorem projection_fits {I : Type*} (x : I → Plane) {t : ℝ} (hp : 0 < t) (hu : t ≤ 1) :
    (exactData x (fun i => x i 0) t).Fits (fun z => z 0) := by
  refine ⟨?_,fun _ => ⟨le_rfl,le_rfl⟩⟩
  rw [stable_iff_abs]
  intro a b
  rw [← Real.dist_eq]
  have h : 1 ≤ (exactData x (fun i => x i 0) t).L := by
    simp only [exactData, max_eq_left hp.le]
    rw [← one_div]
    exact (le_div_iff₀ hp).mpr (by simpa using hu)
  exact (PiLp.dist_apply_le a b 0).trans (le_mul_of_one_le_left dist_nonneg h)

theorem synthesis {t : ℕ → ℝ} {w : Fin (m+1) → ℕ → ℝ}
    (ht : ∀ i ≤ n, t i < t (i+1)) (hp : ∀ i ≤ n+1, 0 < t i ∧ t i ≤ 1)
    (h : cost (slopes t w) n ≤ H) :
    ∃ A : Layout m n H, Matches A.site (fun i => A.site i 0) A.target t w n := by
  obtain ⟨b,d,c,hok,hw⟩ := lift ht h
  let R := univ.sup' univ_nonempty (fun p : Fin (m+1) × Fin (n+1) => d p.1 p.2)
  have ub (g k) : d g k ≤ R :=
    le_sup' (fun p : Fin (m+1) × Fin (n+1) => d p.1 p.2) (mem_univ (g,k))
  have hR : 0 < R + 1 := by linarith only [(hok 0 0).1,(hok 0 0).2.2,ub 0 0]
  let A : Layout m n H := ⟨c,d,R+1,hR,hok,fun g k => by linarith only [ub g k]⟩
  refine ⟨A,b,?_⟩
  intro g i hi
  exact A.match_value g (hp i hi).1 (hp i hi).2 (hw g i hi).1 (hw g i hi).2

/-- The full finite inverse problem, with a fixed number of rows. -/
theorem plane_iff {t : ℕ → ℝ} {w : Fin (m+1) → ℕ → ℝ}
    (ht : ∀ i ≤ n, t i < t (i+1)) (hp : ∀ i ≤ n+1, 0 < t i ∧ t i ≤ 1) :
    cost (slopes t w) n ≤ H ↔
      ∃ (x : Index m n → Plane) (q : Fin (m+1) → Plane),
        (∀ i, |x i 0| ≤ H) ∧ (∀ g, q g 0 = 0) ∧
        (∀ i ≤ n+1, (exactData x (fun a => x a 0) (t i)).Fits (fun z => z 0)) ∧
        Matches x (fun i => x i 0) q t w n := by
  constructor
  · intro h
    obtain ⟨A,ha⟩ := synthesis ht hp h
    exact ⟨A.site,A.target,fun i => (A.bound i).trans (A.ok _ _).2.1,
      fun _ => rfl, fun i hi => projection_fits A.site (hp i hi).1 (hp i hi).2,ha⟩
  · rintro ⟨x,q,hx,_,_,h⟩
    apply universal_lower ht (fun i hi => (hp i hi).1) x (fun i => x i 0) q _ h
    intro a b
    dsimp only
    linarith only [(abs_le.mp (hx a)).1,(abs_le.mp (hx b)).2]

end
end Budget
