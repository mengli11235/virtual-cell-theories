import Guard
import Realization

namespace GridGap
noncomputable section
open VCC.Realization Fixed Budget

abbrev Point := ℤ × ℤ
def site (p : Point) : Plane := pt (22*p.1) (22*p.2)
def horizontal (p : Point) : Plane := pt (22*p.1+11) (22*p.2)
def right (p : Point) : Point := (p.1+1,p.2)
def turn (v : Bool) (p : Point) : Point := if v then p.swap else p
def centre (v : Bool) (p : Point) : Plane :=
  if v then pt (22*p.2) (22*p.1+11) else horizontal p

theorem axis_bound {i j : ℤ} (h : i ≠ j) : (22:ℝ)^2 ≤ (22*i-22*j)^2 := by
  have h' : (i:ℝ)+1 ≤ j ∨ (j:ℝ)+1 ≤ i := by
    exact_mod_cast (show i+1 ≤ j ∨ j+1 ≤ i by omega)
  rcases h' with hi|hi
  · nlinarith only [sq_nonneg (22*i-22*j+(22:ℝ)),hi]
  · nlinarith only [sq_nonneg (22*i-22*j-(22:ℝ)),hi]

theorem sites_apart (p q : Point) (h : p ≠ q) : 22 ≤ dist (site p) (site q) := by
  rw [site,site,plane_dist,Real.le_sqrt (by norm_num) (by positivity)]
  by_cases a : p.1 = q.1
  · have ne : p.2 ≠ q.2 := fun e => h (Prod.ext a e)
    linarith only [axis_bound ne,sq_nonneg (22*p.1-22*q.1 : ℝ)]
  · linarith only [axis_bound a,sq_nonneg (22*p.2-22*q.2 : ℝ)]

theorem at_ends (p : Point) :
    dist (site p) (horizontal p) = 11 ∧ dist (site (right p)) (horizontal p) = 11 := by
  simp only [site,horizontal,right,plane_dist,Int.cast_add,Int.cast_one]
  rw [show (22*(p.1:ℝ)-(22*p.1+11)) = -11 by ring,
      show (22*((p.1:ℝ)+1)-(22*p.1+11)) = 11 by ring]
  norm_num
  all_goals exact (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).2 (by norm_num)

theorem off_ends (z p : Point) (ha : z ≠ p) (hb : z ≠ right p) :
    17 ≤ dist (site z) (horizontal p) := by
  rw [site,horizontal,plane_dist,Real.le_sqrt (by norm_num) (by positivity)]
  by_cases e : z.2 = p.2
  · have h : z.1 ≠ p.1 := fun f => ha (Prod.ext f e)
    have g : z.1 ≠ p.1+1 := fun f => hb (Prod.ext f e)
    have w : (z.1:ℝ)+1 ≤ p.1 ∨ (p.1:ℝ)+2 ≤ z.1 := by
      exact_mod_cast (show z.1+1 ≤ p.1 ∨ p.1+2 ≤ z.1 by omega)
    rw [e]
    rcases w with l|l
    · nlinarith only [sq_nonneg (22*z.1-(22*p.1+11)+(33:ℝ)),l]
    · nlinarith only [sq_nonneg (22*z.1-(22*p.1+11)-(33:ℝ)),l]
  · linarith only [axis_bound e,sq_nonneg (22*z.1-(22*p.1+11) : ℝ)]

theorem rotated (v : Bool) (z p : Point) :
    dist (site z) (centre v p) = dist (site (turn v z)) (horizontal p) := by
  cases v
  · rfl
  · simp [site,centre,turn,horizontal,plane_dist,add_comm]

variable {I : Type*} [Fintype I] [Nonempty I]

theorem grid_compatible (x : I → Point) (hi : Function.Injective x)
    (y : I → ℝ) (h : ∀ i, Box (y i)) :
    ∃ f, (exactData (site ∘ x) y 1).Fits f := by
  apply (fit_iff _ _ (by norm_num : (0:ℝ)<1)).2
  intro a b
  by_cases e : a = b
  · subst b
    simp
  · simp only [Function.comp_apply]
    linarith only [sites_apart _ _ (hi.ne e),(h a).1,(h b).2]

theorem two_contacts {X : Type*} [PseudoMetricSpace X] (x : I → X) (y : I → ℝ)
    (q : X) (a b : I) (h : ∀ i, Box (y i))
    (ha : dist (x a) q = 11) (hb : dist (x b) q = 11)
    (hout : ∀ i, i ≠ a → i ≠ b → 17 ≤ dist (x i) q) :
    profile x y q 1 = 11 - |y a-y b|/2 := by
  have lo (i : I) : 11 ≤ dist (x i) q := by
    by_cases u : i = a
    · rw [u,ha]
    by_cases v : i = b
    · rw [v,hb]
    linarith only [hout i u v]
  apply (contact_iff x y q (by norm_num : (0:ℝ)<1) _).2
  constructor
  · intro i j
    unfold bound
    by_cases l : i = a ∨ i = b
    · by_cases r : j = a ∨ j = b
      · rcases l with l|l <;> rcases r with r|r <;> rw [l,r] <;>
          linarith [le_abs_self (y a-y b),neg_le_abs (y a-y b),abs_nonneg (y a-y b)]
      · linarith only [lo i,hout j (not_or.mp r).1 (not_or.mp r).2,
          (h i).1,(h j).2,abs_nonneg (y a-y b)]
    · linarith only [lo j,hout i (not_or.mp l).1 (not_or.mp l).2,
        (h i).1,(h j).2,abs_nonneg (y a-y b)]
  · rcases le_total (y a) (y b) with e|e
    · exact ⟨a,b,by unfold bound; rw [ha,hb,abs_of_nonpos (sub_nonpos.mpr e)]; ring⟩
    · exact ⟨b,a,by unfold bound; rw [ha,hb,abs_of_nonneg (sub_nonneg.mpr e)]; ring⟩

theorem grid_radius (x : I → Point) (hi : Function.Injective x) (y : I → ℝ)
    (h : ∀ i, Box (y i)) (v : Bool) (p : Point) (a b : I)
    (ha : turn v (x a) = p) (hb : turn v (x b) = right p) :
    profile (site ∘ x) y (centre v p) 1 = 11 - |y a-y b|/2 := by
  apply two_contacts _ _ _ _ _ h
  · rw [Function.comp_apply,rotated,ha]
    exact (at_ends p).1
  · rw [Function.comp_apply,rotated,hb]
    exact (at_ends p).2
  · intro i ia ib
    have ht : Function.Injective (turn v) := by
      intro u w h'
      cases v <;> simpa [turn] using h'
    rw [Function.comp_apply,rotated]
    exact off_ends _ _ (fun e => ia (hi (ht (e.trans ha.symm))))
      (fun e => ib (hi (ht (e.trans hb.symm))))

theorem ref_radius (x : I → Point) (hi : Function.Injective x) (y : I → ℝ)
    (h : ∀ i, Box (y i)) (a : I) (miss : ∀ i, x i ≠ right (x a)) :
    profile (site ∘ x) y (horizontal (x a)) 1 = 11 := by
  have f := two_contacts (site ∘ x) y (horizontal (x a)) a a h
    (at_ends (x a)).1 (at_ends (x a)).1
    (fun i ne _ => off_ends _ _ (hi.ne ne) (miss i))
  simpa using f

theorem gap_step (x : I → Point) (hi : Function.Injective x) (y : I → ℝ)
    (h : ∀ i, Box (y i)) (v : Bool) (p : Point) (a b r : I)
    (ha : turn v (x a) = p) (hb : turn v (x b) = right p)
    (miss : ∀ i, x i ≠ right (x r)) (w ε : ℝ) :
    |profile (site ∘ x) y (centre v p) 1 - profile (site ∘ x) y (horizontal (x r)) 1
      - (-w/2)| ≤ ε ↔ Step (2*ε) w (y a) (y b) := by
  rw [grid_radius x hi y h v p a b ha hb,ref_radius x hi y h r miss,
    Step,and_iff_right (h a),and_iff_right (h b),abs_le,abs_le]
  constructor <;> intro l <;> constructor <;> linarith

end
end GridGap
