import GridSites
namespace GridGap.Shifted
noncomputable section
open Fixed Budget

variable {I X : Type*} [Fintype I] [Nonempty I] [PseudoMetricSpace X]
    (x : I → X) (y : I → ℝ) (hy : ∀ i, Box (y i)) {h : ℝ}

include hy in
theorem offset_radius (q : X) (a b : I) (hp : 0 ≤ h)
    (ha : dist (x a) q = 11-h) (hb : dist (x b) q = 11+h)
    (far : ∀ i, i ≠ a → i ≠ b → 17 ≤ dist (x i) q) :
    profile x y q 1 = 11 - max h (|y a-y b|/2) := by
  have lo (i : I) : 11-h ≤ dist (x i) q := by
    by_cases u : i=a
    · rw [u,ha]
    by_cases v : i=b
    · rw [v,hb]
      linarith
    linarith only [far i u v,hp]
  apply (contact_iff x y q (by norm_num : (0:ℝ)<1) _).2
  constructor
  · intro i j
    have m := le_max_left h (|y a-y b|/2)
    have n := le_max_right h (|y a-y b|/2)
    unfold bound
    by_cases l : i=a ∨ i=b
    · by_cases k : j=a ∨ j=b
      · rcases l with l|l <;> rcases k with k|k <;> rw [l,k] <;>
          linarith only [le_abs_self (y a-y b),neg_le_abs (y a-y b),ha,hb,m,n,hp]
      · linarith only [lo i,far j (not_or.mp k).1 (not_or.mp k).2,(hy i).1,(hy j).2,m,hp]
    · linarith only [lo j,far i (not_or.mp l).1 (not_or.mp l).2,(hy i).1,(hy j).2,m,hp]
  · rcases le_total (|y a-y b|/2) h with l|l
    · exact ⟨a,a,by unfold bound; rw [max_eq_left l,ha]; ring⟩
    rw [max_eq_right l]
    rcases le_total (y a) (y b) with e|e
    · exact ⟨a,b,by unfold bound; rw [ha,hb,abs_of_nonpos (sub_nonpos.mpr e)]; ring⟩
    · exact ⟨b,a,by unfold bound; rw [ha,hb,abs_of_nonneg (sub_nonneg.mpr e)]; ring⟩

include hy in
theorem offset_reference (r : X) (a : I) (hp : 0 ≤ h)
    (ha : dist (x a) r = 11-h) (far : ∀ i, i ≠ a → 17 ≤ dist (x i) r) :
    profile x y r 1 = 11-h := by
  have lo (i : I) : 11-h ≤ dist (x i) r := by
    by_cases u : i=a
    · rw [u,ha]
    linarith only [far i u,hp]
  apply (contact_iff x y r (by norm_num : (0:ℝ)<1) _).2
  constructor
  · intro i j
    unfold bound
    by_cases l : i=a
    · by_cases k : j=a
      · rw [l,k,ha]
        linarith
      · linarith only [lo i,far j k,(hy i).1,(hy j).2,hp]
    · linarith only [lo j,far i l,(hy i).1,(hy j).2,hp]
  · exact ⟨a,a,by unfold bound; rw [ha]; ring⟩

theorem same_test (a b w c ε : ℝ) (hw : 1 ≤ w) (hh : h < 3/7) (he : ε ≤ 1/14) :
    |(11-max h (|a-b|/2)) - (11-c) - (c-w/2)| ≤ ε ↔ abs (|a-b|-w) ≤ 2*ε := by
  rcases le_total h (|a-b|/2) with e|e
  · rw [max_eq_right e,abs_le,abs_le]
    constructor <;> intro t <;> constructor <;> linarith
  · rw [max_eq_left e,abs_le,abs_le]
    constructor <;> intro t <;> exfalso <;> linarith

include hy in
theorem offset_iff (q r : X) (a b d : I) (hp : 0 ≤ h) (hh : h < 3/7)
    (ha : dist (x a) q = 11-h) (hb : dist (x b) q = 11+h)
    (far : ∀ i, i ≠ a → i ≠ b → 17 ≤ dist (x i) q)
    {c : ℝ} (hc : 0 ≤ c) (hr : dist (x d) r = 11-c)
    (fr : ∀ i, i ≠ d → 17 ≤ dist (x i) r) (w ε : ℝ) (hw : 1 ≤ w) (he : ε ≤ 1/14) :
    |profile x y q 1 - profile x y r 1 - (c-w/2)| ≤ ε ↔
    Step (2*ε) w (y a) (y b) := by
  rw [offset_radius x y hy q a b hp ha hb far,offset_reference x y hy r d hc hr fr,
    Step,and_iff_right (hy a),and_iff_right (hy b)]
  exact same_test _ _ _ _ _ hw hh he
end
end GridGap.Shifted
