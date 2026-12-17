import LinePartition
import TwoTargets

/-! Appendix `sec:path`: Theorem `thm:path` (bounded paths on the line) and the two
tractable regimes. Complexity classifications are not formalized; we prove the envelope
identity, the exactness of the Boolean dynamic program with its update count, the
reductions and the approximation scheme. -/
namespace VCC.Appx
noncomputable section
open Finset Budget Fixed VCC

/-! ### The envelope identity on a line -/

theorem contacts_two {X I : Type*} [PseudoMetricSpace X] [Fintype I] [Nonempty I]
    (x : I → X) (y : I → ℝ) (q : X) (a b : I) {ρ B : ℝ} (hB : 0 ≤ B)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ B) (ha : dist (x a) q = ρ) (hb : dist (x b) q = ρ)
    (hout : ∀ i, i ≠ a → i ≠ b → ρ + B ≤ dist (x i) q) :
    profile x y q 1 = ρ - |y a - y b| / 2 := by
  have lo (i : I) : ρ ≤ dist (x i) q := by
    by_cases u : i = a
    · rw [u, ha]
    by_cases v : i = b
    · rw [v, hb]
    linarith only [hout i u v, hB]
  apply (contact_iff x y q (by norm_num : (0:ℝ) < 1) _).2
  constructor
  · intro i j
    unfold bound
    by_cases l : i = a ∨ i = b
    · by_cases r : j = a ∨ j = b
      · rcases l with l|l <;> rcases r with r|r <;> rw [l, r] <;>
          linarith [le_abs_self (y a - y b), neg_le_abs (y a - y b), abs_nonneg (y a - y b)]
      · linarith only [lo i, hout j (not_or.mp r).1 (not_or.mp r).2,
          (hy i).1, (hy j).2, abs_nonneg (y a - y b)]
    · linarith only [lo j, hout i (not_or.mp l).1 (not_or.mp l).2,
        (hy i).1, (hy j).2, abs_nonneg (y a - y b)]
  · rcases le_total (y a) (y b) with e|e
    · exact ⟨a, b, by unfold bound; rw [ha, hb, abs_of_nonpos (sub_nonpos.mpr e)]; ring⟩
    · exact ⟨b, a, by unfold bound; rw [ha, hb, abs_of_nonneg (sub_nonneg.mpr e)]; ring⟩

/-- Translating all labels preserves every radius. -/
theorem profile_shift {X I : Type*} [PseudoMetricSpace X] [Fintype I] [Nonempty I]
    (x : I → X) (y : I → ℝ) (q : X) {t : ℝ} (ht : 0 < t) (c : ℝ) :
    profile x (fun i => y i + c) q t = profile x y q t := by
  apply (contact_iff x _ q ht _).2
  have h := (contact_iff x y q ht (profile x y q t)).1 rfl
  unfold Contacts bound at *
  simp only [add_sub_add_right_eq_sub]
  exact h

/-- Equally spaced sites `D i`, `i = 0..N`, on the real line. -/
def lineSite (D : ℝ) {N : ℕ} (i : Fin (N+1)) : ℝ := D * i
/-- The midpoint of the `i`-th consecutive pair. -/
def lineQuery (D : ℝ) {N : ℕ} (i : Fin N) : ℝ := D * i + D / 2
/-- The reference, half a step beyond the last site. -/
def lineRef (D : ℝ) (N : ℕ) : ℝ := D * N + D / 2

/-- Exact midpoint feasibility on the line at `L = 1`: observed label diameter at most `B`,
compatible data, and ordinary gaps `r_1(q_{i,i+1}) - r_1(q_*) = -w_i/2`. -/
def LineFeasible (D B : ℝ) {N : ℕ} (w : Fin N → ℝ) : Prop :=
  ∃ y : Fin (N+1) → ℝ, (∀ i j, y i - y j ≤ B) ∧ (∃ f, (exactData (lineSite D) y 1).Fits f) ∧
    ∀ i : Fin N, (exactData (lineSite D) y 1).radius (lineQuery D i) -
      (exactData (lineSite D) y 1).radius (lineRef D N) = -w i / 2

theorem rad_one {X I : Type*} [PseudoMetricSpace X] [Fintype I] [Nonempty I]
    (x : I → X) (y : I → ℝ) (q : X) : (exactData x y 1).radius q = profile x y q 1 := by
  simp [profile]

theorem line_far {D : ℝ} (hD : 0 ≤ D) {j i : ℕ} (h1 : j ≠ i) (h2 : j ≠ i+1) :
    D / 2 + D ≤ |D * j - (D * i + D / 2)| := by
  rcases Nat.lt_or_gt_of_ne h1 with h|h
  · have : (j:ℝ) + 1 ≤ i := by exact_mod_cast h
    rw [abs_of_nonpos (by nlinarith)]
    nlinarith
  · have : (i:ℝ) + 2 ≤ j := by exact_mod_cast (show i+2 ≤ j by omega)
    rw [abs_of_nonneg (by nlinarith)]
    nlinarith

/-- The midpoint identity on the line: exact midpoint feasibility is a walk in `[0,B]`. -/
theorem line_walk {D B : ℝ} (hB : 0 ≤ B) (hBD : B ≤ D) {N : ℕ} (w : Fin N → ℝ) :
    LineFeasible D B w ↔ ∃ y : Fin (N+1) → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ B) ∧
      ∀ i : Fin N, |y i.succ - y i.castSucc| = w i := by
  have hD : 0 ≤ D := hB.trans hBD
  have mid (y : Fin (N+1) → ℝ) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ B) (i : Fin N) :
      profile (lineSite D) y (lineQuery D i) 1 = D/2 - |y i.castSucc - y i.succ| / 2 := by
    apply contacts_two _ y _ _ _ hB hy
    · simp only [lineSite, lineQuery, Real.dist_eq, Fin.coe_castSucc]
      rw [show D * (i:ℝ) - (D * i + D/2) = -(D/2) by ring, abs_neg, abs_of_nonneg (by linarith)]
    · simp only [lineSite, lineQuery, Real.dist_eq, Fin.val_succ, Nat.cast_add, Nat.cast_one]
      rw [show D * ((i:ℝ) + 1) - (D * i + D/2) = D/2 by ring, abs_of_nonneg (by linarith)]
    · intro j h1 h2
      simp only [lineSite, lineQuery, Real.dist_eq]
      exact (by linarith : D/2 + B ≤ D/2 + D).trans (line_far hD
        (fun e => h1 (Fin.ext (by simpa using e))) (fun e => h2 (Fin.ext (by simpa using e))))
  have refr (y : Fin (N+1) → ℝ) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ B) :
      profile (lineSite D) y (lineRef D N) 1 = D/2 := by
    have := contacts_two (lineSite D) y (lineRef D N) (Fin.last N) (Fin.last N) hB hy
      (ρ := D/2) (by
        simp only [lineSite, lineRef, Real.dist_eq, Fin.val_last]
        rw [show D * (N:ℝ) - (D * N + D/2) = -(D/2) by ring, abs_neg,
          abs_of_nonneg (by linarith)])
      (by
        simp only [lineSite, lineRef, Real.dist_eq, Fin.val_last]
        rw [show D * (N:ℝ) - (D * N + D/2) = -(D/2) by ring, abs_neg,
          abs_of_nonneg (by linarith)])
      (fun j h1 _ => by
        simp only [lineSite, lineRef, Real.dist_eq]
        have hj : j.val ≠ N := fun e => h1 (Fin.ext e)
        exact (by linarith : D/2 + B ≤ D/2 + D).trans (line_far hD hj (by omega)))
    rw [this]
    simp
  have fits (y : Fin (N+1) → ℝ) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ B) :
      ∃ f, (exactData (lineSite D) y 1).Fits f := by
    apply (fit_iff _ y (by norm_num : (0:ℝ) < 1)).2
    intro a b
    by_cases e : a = b
    · subst b
      simp
    · have hab : (a:ℕ) ≠ b := fun k => e (Fin.ext k)
      have h1 : (1:ℝ) ≤ |(a:ℝ) - b| := by
        rcases Nat.lt_or_gt_of_ne hab with h|h
        · have : (a:ℝ) + 1 ≤ b := by exact_mod_cast h
          rw [abs_of_neg (by linarith)]
          linarith
        · have : (b:ℝ) + 1 ≤ a := by exact_mod_cast h
          rw [abs_of_pos (by linarith)]
          linarith
      simp only [lineSite, Real.dist_eq, one_mul]
      rw [show D * (a:ℝ) - D * b = D * (a - b) by ring, abs_mul, abs_of_nonneg hD]
      nlinarith [(hy a).1, (hy b).2]
  constructor
  · rintro ⟨y,hd,_,hg⟩
    obtain ⟨k,_,hk⟩ := exists_mem_eq_inf' univ_nonempty y
    let z := fun i => y i + -(univ.inf' univ_nonempty y)
    have hz (i : Fin (N+1)) : 0 ≤ z i ∧ z i ≤ B := by
      have := inf'_le y (mem_univ i)
      have := hd i k
      constructor <;> simp only [z] <;> linarith
    refine ⟨z, hz, fun i => ?_⟩
    have h := hg i
    rw [rad_one, rad_one, ← profile_shift _ y _ (by norm_num : (0:ℝ) < 1)
      (-(univ.inf' univ_nonempty y)), ← profile_shift _ y (lineRef D N)
      (by norm_num : (0:ℝ) < 1) (-(univ.inf' univ_nonempty y))] at h
    change profile (lineSite D) z _ 1 - profile (lineSite D) z _ 1 = _ at h
    rw [mid z hz, refr z hz, abs_sub_comm] at h
    linarith
  · rintro ⟨y,hy,hw⟩
    refine ⟨y, fun i j => by linarith [(hy i).2, (hy j).1], fits y hy, fun i => ?_⟩
    rw [rad_one, rad_one, mid y hy, refr y hy, abs_sub_comm, hw]
    ring

/-! ### The Boolean dynamic program of Theorem `thm:path` -/

/-- Integral walks in `{0,…,B}` of `k` steps with lengths `w 0, …, w (k-1)`, ending at `x`. -/
def IntReach (B : ℕ) (w : ℕ → ℕ) (k x : ℕ) : Prop :=
  ∃ y : ℕ → ℕ, (∀ i ≤ k, y i ≤ B) ∧
    (∀ i < k, y (i+1) + w i = y i ∨ y (i+1) = y i + w i) ∧ y k = x

/-- Reading an entry of a Boolean array on `{0,…,B}`; `false` outside the range. -/
def look {B : ℕ} (S : Fin (B+1) → Bool) (n : ℕ) : Bool :=
  if h : n < B+1 then S ⟨n,h⟩ else false

/-- One elementary Boolean update: the entry `x` of `S_i = ((S_{i-1}+w) ∪ (S_{i-1}-w)) ∩ [0,B]`,
computed from two reads of the previous array. -/
def entry {B : ℕ} (wk : ℕ) (S : Fin (B+1) → Bool) (x : Fin (B+1)) : Bool :=
  (decide (wk ≤ x.val) && look S (x.val - wk)) || look S (x.val + wk)

/-- Write the entries listed in `l` one at a time, counting the writes. -/
def sweep {B : ℕ} (f : Fin (B+1) → Bool) :
    List (Fin (B+1)) → (Fin (B+1) → Bool) × ℕ → (Fin (B+1) → Bool) × ℕ
  | [], st => st
  | x :: l, st => sweep f l (Function.update st.1 x (f x), st.2 + 1)

/-- The dynamic program: the array `S_k` and the number of elementary updates performed. -/
def runDP (B : ℕ) (w : ℕ → ℕ) : ℕ → (Fin (B+1) → Bool) × ℕ
  | 0 => sweep (fun _ => true) (List.finRange (B+1)) (fun _ => false, 0)
  | k+1 => sweep (entry (w k) (runDP B w k).1) (List.finRange (B+1)) (runDP B w k)

theorem sweep_spec {B : ℕ} (f : Fin (B+1) → Bool) (l : List (Fin (B+1)))
    (st : (Fin (B+1) → Bool) × ℕ) :
    sweep f l st = (fun x => if x ∈ l then f x else st.1 x, st.2 + l.length) := by
  induction l generalizing st with
  | nil => simp [sweep]
  | cons x l ih =>
    rw [sweep, ih]
    simp only [List.mem_cons, List.length_cons, Prod.mk.injEq]
    refine ⟨funext fun y => ?_, by ring⟩
    by_cases hy : y = x
    · subst y
      simp
    · simp [hy, Function.update_of_ne hy]

/-- The array after `k` steps. -/
def arr (B : ℕ) (w : ℕ → ℕ) : ℕ → Fin (B+1) → Bool
  | 0 => fun _ => true
  | k+1 => entry (w k) (arr B w k)

theorem runDP_spec (B : ℕ) (w : ℕ → ℕ) (k : ℕ) :
    runDP B w k = (arr B w k, (k+1) * (B+1)) := by
  induction k with
  | zero =>
    rw [runDP, sweep_spec]
    simp [arr]
  | succ k ih =>
    rw [runDP, sweep_spec, ih]
    simp only [List.mem_finRange, if_true, List.length_finRange, Prod.mk.injEq]
    exact ⟨rfl, by ring⟩

theorem look_iff {B : ℕ} (w : ℕ → ℕ) (k n : ℕ)
    (ih : ∀ x : Fin (B+1), arr B w k x = true ↔ IntReach B w k x.val) :
    look (arr B w k) n = true ↔ IntReach B w k n := by
  unfold look
  split_ifs with h
  · exact ih ⟨n,h⟩
  · simp only [Bool.false_eq_true, false_iff]
    rintro ⟨y,hy,_,rfl⟩
    exact h (Nat.lt_succ_of_le (hy k le_rfl))

/-- By induction the arrays are precisely the reachable integral endpoints. -/
theorem arr_iff (B : ℕ) (w : ℕ → ℕ) (k : ℕ) (x : Fin (B+1)) :
    arr B w k x = true ↔ IntReach B w k x.val := by
  induction k generalizing x with
  | zero =>
    simp only [arr, true_iff]
    exact ⟨fun _ => x.val, fun _ _ => Nat.le_of_lt_succ x.2, fun i h => absurd h (by omega), rfl⟩
  | succ k ih =>
    have hl := look_iff (B := B) w k
    simp only [arr, entry, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rw [hl _ ih, hl _ ih]
    have hx := Nat.le_of_lt_succ x.2
    constructor
    · rintro (⟨hw,y,hy,hs,he⟩|⟨y,hy,hs,he⟩)
      · refine ⟨fun i => if i ≤ k then y i else x.val, fun i hi => ?_, fun i hi => ?_, by simp⟩
        · dsimp only
          split_ifs
          · exact hy i ‹_›
          · exact hx
        · by_cases h : i < k
          · simp only [if_pos (show i+1 ≤ k by omega), if_pos h.le]
            exact hs i h
          · have : i = k := by omega
            subst i
            simp only [if_neg (show ¬ k+1 ≤ k by omega), le_refl, if_true, he]
            right
            omega
      · refine ⟨fun i => if i ≤ k then y i else x.val, fun i hi => ?_, fun i hi => ?_, by simp⟩
        · dsimp only
          split_ifs
          · exact hy i ‹_›
          · exact hx
        · by_cases h : i < k
          · simp only [if_pos (show i+1 ≤ k by omega), if_pos h.le]
            exact hs i h
          · have : i = k := by omega
            subst i
            simp only [if_neg (show ¬ k+1 ≤ k by omega), le_refl, if_true, he]
            left
            trivial
    · rintro ⟨y,hy,hs,he⟩
      have hr : IntReach B w k (y k) :=
        ⟨y, fun i hi => hy i (by omega), fun i hi => hs i (by omega), rfl⟩
      rcases hs k (by omega) with e|e
      · right
        rw [← he, e]
        exact hr
      · left
        refine ⟨by omega, ?_⟩
        rw [show x.val - w k = y k by omega]
        exact hr

/-- Real walks in `[0,B]` with integral step lengths floor to integral walks. -/
theorem walk_floor (B : ℕ) (w : ℕ → ℕ) (N : ℕ) :
    (∃ Y : Fin (N+1) → ℝ, (∀ i, 0 ≤ Y i ∧ Y i ≤ B) ∧
        ∀ i : Fin N, |Y i.succ - Y i.castSucc| = w i) ↔
      ∃ x : Fin (B+1), IntReach B w N x.val := by
  constructor
  · rintro ⟨Y,hY,hw⟩
    let Z : ℕ → ℤ := fun n => ⌊Y ⟨min n N, by omega⟩⌋
    have zb (n : ℕ) : 0 ≤ Z n ∧ Z n ≤ B := by
      have h := hY ⟨min n N, by omega⟩
      constructor
      · exact Int.floor_nonneg.mpr h.1
      · exact Int.floor_le_floor h.2 |>.trans (by simp)
    have zs (i : ℕ) (hi : i < N) : Z (i+1) - Z i = w i ∨ Z i - Z (i+1) = w i := by
      have h := hw ⟨i,hi⟩
      have e1 : (⟨i,hi⟩ : Fin N).succ = ⟨min (i+1) N, by omega⟩ := Fin.ext (by simp; omega)
      have e2 : (⟨i,hi⟩ : Fin N).castSucc = ⟨min i N, by omega⟩ := Fin.ext (by simp; omega)
      rw [e1, e2] at h
      rcases abs_eq (Nat.cast_nonneg (w i)) |>.mp h with e|e
      · left
        exact GridGap.floor_diff (k := (w i : ℤ)) (by rw [e]; simp)
      · right
        exact GridGap.floor_diff (k := (w i : ℤ)) (by push_cast; linarith)
    refine ⟨⟨(Z N).toNat, by have := zb N; omega⟩,
      fun n => (Z n).toNat, fun i _ => by dsimp only; have := zb i; omega, fun i hi => ?_, rfl⟩
    have := zb i
    have := zb (i+1)
    dsimp only
    rcases zs i hi with e|e <;> omega
  · rintro ⟨x,y,hy,hs,_⟩
    refine ⟨fun i => (y i.val : ℝ), fun i => ⟨by positivity, ?_⟩, fun i => ?_⟩
    · have := hy i (by omega)
      dsimp only
      exact_mod_cast this
    simp only [Fin.val_succ, Fin.coe_castSucc]
    rcases hs i i.2 with e|e
    · rw [show (y i.val : ℝ) = y (i.val+1) + w i by exact_mod_cast e.symm]
      rw [show (y (i.val+1) : ℝ) - (y (i.val+1) + w i) = -(w i) by ring, abs_neg]
      simp
    · rw [e]
      push_cast
      rw [add_sub_cancel_left]
      simp

/-- Theorem `thm:path`, the algorithm: for integral `B ≤ D` and integral weights, exact
midpoint feasibility on the line holds exactly when the final Boolean array of the dynamic
program has a true entry; the program performs exactly `(n+1)(B+1)` elementary updates. -/
theorem path_dp (B : ℕ) {D : ℝ} (hBD : (B:ℝ) ≤ D) (w : ℕ → ℕ) (n : ℕ) :
    (LineFeasible D B (fun i : Fin n => (w i : ℝ)) ↔ ∃ x, (runDP B w n).1 x = true) ∧
      (runDP B w n).2 = (n+1) * (B+1) := by
  rw [runDP_spec]
  refine ⟨?_, rfl⟩
  rw [line_walk (Nat.cast_nonneg B) hBD, walk_floor]
  simp only [arr_iff]

/-! ### Reductions from `Partition` -/
section Reductions
open LinePartition

theorem walk_seq (S : ℝ) (l : List ℝ) (x : ℝ) :
    (∃ y, Walk S l x y) ↔ ∃ z : Fin (l.length + 1) → ℝ, z 0 = x ∧ (∀ i, Inside S (z i)) ∧
      ∀ i : Fin l.length, |z i.succ - z i.castSucc| = l.get i := by
  induction l generalizing x with
  | nil =>
    constructor
    · rintro ⟨y,_,hx⟩
      exact ⟨fun _ => x, rfl, fun _ => hx, fun i => i.elim0⟩
    · rintro ⟨z,hz,hi,_⟩
      exact ⟨x, rfl, hz ▸ hi 0⟩
  | cons a l ih =>
    constructor
    · rintro ⟨y,hx,c,hc,hw⟩
      obtain ⟨z,hz,hi,hs⟩ := (ih c).mp ⟨y,hw⟩
      refine ⟨Fin.cons x z, rfl, fun i => ?_, fun i => ?_⟩
      · refine Fin.cases ?_ (fun j => ?_) i
        · exact hx
        · simpa using hi j
      · refine Fin.cases ?_ (fun j => ?_) i
        · simp only [Fin.succ_zero_eq_one, Fin.castSucc_zero, List.get_eq_getElem,
            List.length_cons, Fin.val_zero, List.getElem_cons_zero]
          rw [show (Fin.cons x z : Fin (l.length + 2) → ℝ) 1 = z 0 from rfl, hz]
          simpa using hc
        · have := hs j
          simp only [List.get_eq_getElem] at this ⊢
          simpa [Fin.cons_succ] using this
    · rintro ⟨z,hz,hi,hs⟩
      have h0 := hs ⟨0, Nat.succ_pos _⟩
      simp only [List.get_eq_getElem, List.getElem_cons_zero] at h0
      obtain ⟨y,hy⟩ := (ih (z 1)).mpr ⟨Fin.tail z, rfl, fun i => hi i.succ, fun i => by
        have := hs (Fin.succ i)
        simpa [Fin.tail] using this⟩
      refine ⟨y, hz ▸ hi 0, z 1, ?_, hy⟩
      rw [← hz]
      simpa using h0

theorem walk_scale {S c : ℝ} (hc : 0 < c) (l : List ℝ) (x y : ℝ) :
    Walk S l x y ↔ Walk (c*S) (l.map (c * ·)) (c*x) (c*y) := by
  have ins (u : ℝ) : Inside S u ↔ Inside (c*S) (c*u) := by
    unfold Inside
    constructor
    · rintro ⟨a,b⟩
      exact ⟨by positivity, by nlinarith⟩
    · rintro ⟨a,b⟩
      exact ⟨nonneg_of_mul_nonneg_right (by linarith) hc, by nlinarith⟩
  induction l generalizing x with
  | nil =>
    simp only [Walk, List.map_nil, ins]
    constructor
    · rintro ⟨rfl,h⟩
      exact ⟨rfl,h⟩
    · rintro ⟨e,h⟩
      exact ⟨mul_left_cancel₀ hc.ne' e, h⟩
  | cons a l ih =>
    simp only [Walk, List.map_cons]
    rw [ins]
    constructor
    · rintro ⟨hx,z,hz,hw⟩
      refine ⟨hx, c*z, ?_, (ih z).mp hw⟩
      rw [← mul_sub, abs_mul, abs_of_pos hc, hz]
    · rintro ⟨hx,z,hz,hw⟩
      refine ⟨hx, z/c, ?_, (ih (z/c)).mpr (by rwa [mul_div_cancel₀ _ hc.ne'])⟩
      rw [show z / c - x = (z - c*x)/c by field_simp, abs_div, abs_of_pos hc, hz]
      field_simp

/-- Weights of the reduction from `Partition`: `(2S, S, a_1, …, a_n, S, 2S)`. -/
def partWeights (l : List ℝ) (S : ℝ) : List ℝ := 2*S :: S :: (l ++ [S, 2*S])

theorem seq_iff (S : ℝ) (L : List ℝ) :
    (∃ u v, Walk S L u v) ↔ ∃ z : Fin (L.length + 1) → ℝ, (∀ i, 0 ≤ z i ∧ z i ≤ 2*S) ∧
      ∀ i : Fin L.length, |z i.succ - z i.castSucc| = L.get i := by
  constructor
  · rintro ⟨u,v,h⟩
    obtain ⟨z,_,hi,hs⟩ := (walk_seq S L u).mp ⟨v,h⟩
    exact ⟨z, hi, hs⟩
  · rintro ⟨z,hi,hs⟩
    obtain ⟨v,h⟩ := (walk_seq S L (z 0)).mpr ⟨z, rfl, hi, hs⟩
    exact ⟨z 0, v, h⟩

/-- Theorem `thm:path`, reduction with `D = B = 2S`: nonnegative `a_i` of sum `S` have a
signed sum zero exactly when the weights `(2S, S, a_1, …, a_n, S, 2S)` are exactly midpoint
feasible on the line with spacing and label diameter `2S`. -/
theorem partition_line (l : List ℝ) (pos : ∀ a ∈ l, 0 ≤ a) {S : ℝ} (sum : l.sum = S) :
    Signed l 0 ↔
      LineFeasible (2*S) (2*S) (fun i : Fin (partWeights l S).length => (partWeights l S).get i) := by
  have hS : 0 ≤ S := sum ▸ List.sum_nonneg pos
  rw [line_walk (by linarith) le_rfl, ← partition_iff pos sum]
  exact seq_iff S (partWeights l S)

/-- Theorem `thm:path`, "hardness persists with `D = 22` and `B = 6` if rational targets are
allowed": multiplying the weights by `3/S` gives an equivalent instance on spacing `22` with
label diameter `6`. -/
theorem partition_line22 (l : List ℝ) (pos : ∀ a ∈ l, 0 ≤ a) {S : ℝ} (sum : l.sum = S)
    (hS : 0 < S) :
    Signed l 0 ↔
      LineFeasible 22 6 (fun i : Fin ((partWeights l S).map ((3/S) * ·)).length =>
        ((partWeights l S).map ((3/S) * ·)).get i) := by
  have hc : 0 < 3/S := div_pos (by norm_num) hS
  have sq := seq_iff 3 ((partWeights l S).map ((3/S) * ·))
  simp only [show (2:ℝ)*3 = 6 by norm_num] at sq
  rw [line_walk (by norm_num) (by norm_num), ← sq, ← partition_iff pos sum]
  have e : 3/S * S = 3 := by field_simp
  constructor
  · rintro ⟨u,v,h⟩
    refine ⟨3/S*u, 3/S*v, ?_⟩
    have := (walk_scale hc _ u v).mp h
    rwa [e] at this
  · rintro ⟨u,v,h⟩
    refine ⟨u/(3/S), v/(3/S), (walk_scale hc _ _ _).mpr ?_⟩
    rw [e, mul_div_cancel₀ _ hc.ne', mul_div_cancel₀ _ hc.ne']
    exact h

/-- For weights at most three and `B = 6`, every instance on a path is feasible: from every
point of `[0,6]` one can move up or down by any length at most three. -/
theorem path_free (l : List ℝ) (hl : ∀ a ∈ l, 0 ≤ a ∧ a ≤ 3) (x : ℝ) (hx : 0 ≤ x ∧ x ≤ 6) :
    ∃ y, Walk 3 l x y := by
  induction l generalizing x with
  | nil => exact ⟨x, rfl, hx.1, by linarith [hx.2]⟩
  | cons a l ih =>
    have ha := hl a (by simp)
    have hl' : ∀ b ∈ l, 0 ≤ b ∧ b ≤ 3 := fun b hb => hl b (by simp [hb])
    by_cases h : x + a ≤ 6
    · obtain ⟨y,hy⟩ := ih hl' (x+a) ⟨by linarith, h⟩
      exact ⟨y, ⟨hx.1, by linarith [hx.2]⟩, x+a, by simp [abs_of_nonneg ha.1], hy⟩
    · obtain ⟨y,hy⟩ := ih hl' (x-a) ⟨by linarith, by linarith⟩
      refine ⟨y, ⟨hx.1, by linarith [hx.2]⟩, x-a, ?_, hy⟩
      rw [show x - a - x = -a by ring, abs_neg, abs_of_nonneg ha.1]

theorem line_free {D : ℝ} (hD : 6 ≤ D) {n : ℕ} (w : Fin n → ℝ) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 3) :
    LineFeasible D 6 w := by
  rw [line_walk (by norm_num) hD]
  obtain ⟨u,v,h⟩ : ∃ u v, Walk 3 (List.ofFn w) u v := by
    obtain ⟨v,h⟩ := path_free (List.ofFn w) (fun a ha => by
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
      exact hw i) 0 ⟨le_rfl, by norm_num⟩
    exact ⟨0,v,h⟩
  obtain ⟨z,hi,hs⟩ := (seq_iff 3 _).mp ⟨u,v,h⟩
  have hl : (List.ofFn w).length = n := List.length_ofFn
  refine ⟨fun i => z (Fin.cast (by rw [hl]) i), fun i => ?_, fun i => ?_⟩
  · have := hi (Fin.cast (by rw [hl]) i)
    exact ⟨this.1, by linarith [this.2]⟩
  have := hs (Fin.cast hl.symm i)
  simp only [List.get_ofFn] at this
  convert this using 3

/-- Move up by `a` when this stays in `[0,6]`, otherwise down. -/
def moveBy (x a : ℝ) : ℝ := if x + a ≤ 6 then x + a else x - a

theorem moveBy_range {x a : ℝ} (hx : 0 ≤ x ∧ x ≤ 6) (ha : 0 ≤ a ∧ a ≤ 3) :
    0 ≤ moveBy x a ∧ moveBy x a ≤ 6 := by
  unfold moveBy
  split_ifs <;> constructor <;> linarith [hx.1, hx.2, ha.1, ha.2]

theorem moveBy_dist (x a : ℝ) (ha : 0 ≤ a) : |moveBy x a - x| = a := by
  unfold moveBy
  split_ifs
  · rw [add_sub_cancel_left, abs_of_nonneg ha]
  · rw [show x - a - x = -a by ring, abs_neg, abs_of_nonneg ha]

def forestLabel {V : Type*} (par : V → Option V) (rank : V → ℕ)
    (hr : ∀ v u, par v = some u → rank u < rank v) (w : V → ℝ) (v : V) : ℝ :=
  match _hp : par v with
  | none => 0
  | some u => moveBy (forestLabel par rank hr w u) (w v)
termination_by rank v
decreasing_by exact hr v u _hp

/-- The forest version: on a rooted forest (parents of strictly smaller rank) with edge
weights in `[0,3]`, labels in `[0,6]` meet every weight exactly. -/
theorem forest_free {V : Type*} (par : V → Option V) (rank : V → ℕ)
    (hr : ∀ v u, par v = some u → rank u < rank v) (w : V → ℝ)
    (hw : ∀ v, 0 ≤ w v ∧ w v ≤ 3) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ 6) ∧ ∀ v u, par v = some u → |y v - y u| = w v := by
  let y := forestLabel par rank hr w
  have eq (v : V) : y v = match par v with
      | none => 0
      | some u => moveBy (y u) (w v) := by
    simp only [y]
    rw [forestLabel]
    split <;> simp_all
  have range : ∀ n, ∀ v, rank v = n → 0 ≤ y v ∧ y v ≤ 6 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hv
      rw [eq]
      split
      · norm_num
      · rename_i u hu
        exact moveBy_range (ih (rank u) (hv ▸ hr v u hu) u rfl) (hw v)
  refine ⟨y, fun v => range _ v rfl, fun v u hu => ?_⟩
  rw [eq v]
  split
  · rename_i hn
    rw [hu] at hn
    exact absurd hn (by simp)
  · rename_i u' hu'
    rw [hu] at hu'
    cases hu'
    exact moveBy_dist _ _ (hw v).1

end Reductions

/-! ### Two tractable regimes: grids of bounded column width -/
section Columns

variable {V : Type*} [Fintype V] (col : V → ℕ) (req : V → V → Prop) (wt : V → V → ℕ)

/-- Exact requirements `|y_u - y_v| = w_{uv}` with real labels in `[0,6]`. -/
def RealOK (y : V → ℝ) : Prop :=
  (∀ v, 0 ≤ y v ∧ y v ≤ 6) ∧ ∀ u v, req u v → |y u - y v| = wt u v

/-- The same requirements for the seven integral labels. -/
def IntOK (y : V → Fin 7) : Prop := ∀ u v, req u v → |(y u : ℤ) - y v| = wt u v

omit [Fintype V] in
/-- Flooring preserves integral requirements, so integral labels suffice. -/
theorem real_int : (∃ y, RealOK req wt y) ↔ ∃ y, IntOK req wt y := by
  constructor
  · rintro ⟨y,hy,hr⟩
    have fb (v : V) : 0 ≤ ⌊y v⌋ ∧ ⌊y v⌋ ≤ 6 :=
      ⟨Int.floor_nonneg.mpr (hy v).1, (Int.floor_le_floor (hy v).2).trans (by simp)⟩
    refine ⟨fun v => ⟨(⌊y v⌋).toNat, by have := fb v; omega⟩, fun u v h => ?_⟩
    have e := hr u v h
    have hu := fb u
    have hv := fb v
    simp only
    rcases abs_eq (Nat.cast_nonneg (wt u v)) |>.mp e with e|e
    · have := GridGap.floor_diff (k := (wt u v : ℤ)) (by rw [e]; simp)
      rw [Int.toNat_of_nonneg hu.1, Int.toNat_of_nonneg hv.1, this]
      simp
    · have := GridGap.floor_diff (k := -(wt u v : ℤ)) (by rw [e]; simp)
      rw [Int.toNat_of_nonneg hu.1, Int.toNat_of_nonneg hv.1, this]
      simp
  · rintro ⟨y,hy⟩
    refine ⟨fun v => ((y v : ℕ) : ℝ), fun v => ⟨by positivity, ?_⟩, fun u v h => ?_⟩
    · have := (y v).2
      dsimp only
      exact_mod_cast (show (y v : ℕ) ≤ 6 by omega)
    · have := hy u v h
      have e : ((y u : ℕ) : ℝ) - ((y v : ℕ) : ℝ) = (((y u : ℤ) - (y v : ℤ) : ℤ) : ℝ) := by
        push_cast
        ring
      rw [e, ← Int.cast_abs, this]
      simp

/-- The sites of grid column `c`. -/
abbrev Col (c : ℕ) := {v // col v = c}

/-- Requirements inside one column. -/
def intra (c : ℕ) (s : Col col c → Fin 7) : Prop :=
  ∀ u v : Col col c, req u v → |(s u : ℤ) - s v| = wt u v

/-- Requirements between consecutive columns. -/
def inter (c : ℕ) (s : Col col c → Fin 7) (s' : Col col (c+1) → Fin 7) : Prop :=
  ∀ (u : Col col c) (v : Col col (c+1)),
    (req u v → |(s u : ℤ) - s' v| = wt u v) ∧ (req v u → |(s' v : ℤ) - s u| = wt v u)

/-- The reachable column states. -/
def reach : (c : ℕ) → Set (Col col c → Fin 7)
  | 0 => {s | intra col req wt 0 s}
  | c+1 => {s | intra col req wt (c+1) s ∧ ∃ s' ∈ reach c, inter col req wt c s' s}

variable {col req wt}

omit [Fintype V] in
theorem reach_back (hadj : ∀ u v, req u v → col u = col v ∨ col u + 1 = col v ∨ col v + 1 = col u)
    (c : ℕ) (s : Col col c → Fin 7) (hs : s ∈ reach col req wt c) :
    ∃ y : V → Fin 7, (∀ v : Col col c, y v.1 = s v) ∧
      ∀ u v, col u ≤ c → col v ≤ c → req u v → |(y u : ℤ) - y v| = wt u v := by
  induction c with
  | zero =>
    refine ⟨fun v => if h : col v = 0 then s ⟨v,h⟩ else 0, fun v => by simp [v.2], ?_⟩
    intro u v hu hv h
    have hu' : col u = 0 := by omega
    have hv' : col v = 0 := by omega
    simp only [hu', hv', dif_pos]
    exact hs ⟨u,hu'⟩ ⟨v,hv'⟩ h
  | succ c ih =>
    obtain ⟨hin,s',hs',hl⟩ := hs
    obtain ⟨y',hy',hall⟩ := ih s' hs'
    refine ⟨fun v => if h : col v = c+1 then s ⟨v,h⟩ else y' v, fun v => by simp [v.2], ?_⟩
    intro u v hu hv h
    by_cases eu : col u = c+1 <;> by_cases ev : col v = c+1
    · simp only [eu, ev, dif_pos]
      exact hin ⟨u,eu⟩ ⟨v,ev⟩ h
    · have cv : col v = c := by rcases hadj u v h with e|e|e <;> omega
      simp only [eu, ev, dif_pos, dif_neg, not_false_eq_true]
      rw [hy' ⟨v,cv⟩]
      exact (hl ⟨v,cv⟩ ⟨u,eu⟩).2 h
    · have cu : col u = c := by rcases hadj u v h with e|e|e <;> omega
      simp only [eu, ev, dif_pos, dif_neg, not_false_eq_true]
      rw [hy' ⟨u,cu⟩]
      exact (hl ⟨u,cu⟩ ⟨v,ev⟩).1 h
    · simp only [eu, ev, dif_neg, not_false_eq_true]
      exact hall u v (by omega) (by omega) h

omit [Fintype V] in
/-- The column dynamic program decides exact feasibility with integral weights and cap `6`,
for sites in columns `0,…,C` with requirements only inside a column or between consecutive
columns (empty columns remove the requirements across them). -/
theorem column_dp {C : ℕ} (hcol : ∀ v, col v ≤ C)
    (hadj : ∀ u v, req u v → col u = col v ∨ col u + 1 = col v ∨ col v + 1 = col u) :
    (∃ y, RealOK req wt y) ↔ ∃ s, s ∈ reach col req wt C := by
  rw [real_int]
  constructor
  · rintro ⟨y,hy⟩
    have all (c : ℕ) : (fun v : Col col c => y v.1) ∈ reach col req wt c := by
      induction c with
      | zero => exact fun u v h => hy u v h
      | succ c ih =>
        exact ⟨fun u v h => hy u v h, _, ih, fun u v => ⟨fun h => hy u v h, fun h => hy v u h⟩⟩
    exact ⟨_, all C⟩
  · rintro ⟨s,hs⟩
    obtain ⟨y,_,hall⟩ := reach_back hadj C s hs
    exact ⟨y, fun u v h => hall u v (hcol u) (hcol v) h⟩

/-- At most `7^k` states per column and `7^(2k)` transitions between consecutive columns. -/
theorem column_counts [DecidableEq V] {k : ℕ} (hk : ∀ c, Fintype.card (Col col c) ≤ k)
    (c : ℕ) :
    Fintype.card (Col col c → Fin 7) ≤ 7 ^ k ∧
      Fintype.card ((Col col c → Fin 7) × (Col col (c+1) → Fin 7)) ≤ 7 ^ (2*k) := by
  have one (c : ℕ) : Fintype.card (Col col c → Fin 7) ≤ 7 ^ k := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.pow_le_pow_right (by norm_num) (hk c)
  refine ⟨one c, ?_⟩
  rw [Fintype.card_prod, two_mul, pow_add]
  exact Nat.mul_le_mul (one c) (one (c+1))

end Columns

/-! ### Two tractable regimes: approximation on a path -/
section Approx

variable (B : ℝ) (m : ℕ) (w : ℕ → ℝ)

/-- The gap discrepancy of a step: `| -|a-b|/2 + w/2 |`. -/
def disc (a b wk : ℝ) : ℝ := |(-|a - b| / 2) - (-wk / 2)|

/-- The `m+1` grid levels `jB/m`. -/
def lev (j : Fin (m+1)) : ℝ := B * j / m

/-- Least possible maximum discrepancy along the prefix, ending at each level. -/
def val : ℕ → Fin (m+1) → ℝ
  | 0 => fun _ => 0
  | k+1 => fun j => univ.inf' univ_nonempty
      (fun i => max (val k i) (disc (lev B m i) (lev B m j) (w k)))

variable {B m w}

theorem val_nonneg (k : ℕ) (j : Fin (m+1)) : 0 ≤ val B m w k j := by
  induction k generalizing j with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [val]
    exact le_inf' _ _ fun i _ => (ih i).trans (le_max_left _ _)

/-- The dynamic program is exact on grid walks: a witness ending at `j` attains `val k j`, and
no grid walk ending at `j` does better. -/
theorem val_spec (k : ℕ) (j : Fin (m+1)) :
    (∃ g : ℕ → Fin (m+1), g k = j ∧
      ∀ i < k, disc (lev B m (g i)) (lev B m (g (i+1))) (w i) ≤ val B m w k j) ∧
    ∀ g : ℕ → Fin (m+1), g k = j → ∀ E, 0 ≤ E →
      (∀ i < k, disc (lev B m (g i)) (lev B m (g (i+1))) (w i) ≤ E) → val B m w k j ≤ E := by
  induction k generalizing j with
  | zero =>
    exact ⟨⟨fun _ => j, rfl, fun i h => absurd h (by omega)⟩, fun _ _ E hE _ => hE⟩
  | succ k ih =>
    constructor
    · obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' univ_nonempty
        (fun i => max (val B m w k i) (disc (lev B m i) (lev B m j) (w k)))
      obtain ⟨g,hg,hb⟩ := (ih i).1
      refine ⟨fun l => if l ≤ k then g l else j, by simp, fun l hl => ?_⟩
      simp only [val]
      rw [hi]
      by_cases h : l < k
      · simp only [if_pos h.le, if_pos (show l+1 ≤ k by omega)]
        exact (hb l h).trans (le_max_left _ _)
      · have : l = k := by omega
        subst l
        simp only [le_refl, if_true, if_neg (show ¬ k+1 ≤ k by omega), hg]
        exact le_max_right _ _
    · intro g hg E hE hd
      simp only [val]
      apply (inf'_le _ (mem_univ (g k))).trans
      apply max_le
      · exact (ih (g k)).2 g rfl E hE fun i hi => hd i (by omega)
      · rw [← hg]
        exact hd k (by omega)

/-- The value of the dynamic program. -/
def dpValue (n : ℕ) : ℝ := univ.inf' univ_nonempty (val B m w n)

theorem round_level (hB : 0 < B) (hm : 0 < m) {y : ℝ} (hy : 0 ≤ y ∧ y ≤ B) :
    ∃ j : Fin (m+1), |lev B m j - y| ≤ B / (2*m) := by
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  set x := y * m / B with hx
  have x0 : 0 ≤ x := div_nonneg (mul_nonneg hy.1 mp.le) hB.le
  have x1 : x ≤ m := by
    rw [hx, div_le_iff₀ hB]
    nlinarith [hy.2]
  let r := ⌊x + 1/2⌋₊
  have r1 : (r : ℝ) ≤ x + 1/2 := Nat.floor_le (by linarith)
  have r2 : x + 1/2 < r + 1 := Nat.lt_floor_add_one _
  have rm : r ≤ m := by
    have : (r:ℝ) < m + 1 := by linarith
    exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
  refine ⟨⟨r, Nat.lt_succ_of_le rm⟩, ?_⟩
  simp only [lev]
  have e : B * (r:ℝ) / m - y = (B / m) * (r - x) := by
    rw [hx]
    field_simp
    ring
  rw [e, abs_mul, abs_of_pos (div_pos hB mp)]
  have : |(r:ℝ) - x| ≤ 1/2 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc B / m * |(r:ℝ) - x| ≤ B / m * (1/2) :=
        mul_le_mul_of_nonneg_left this (div_pos hB mp).le
    _ = B / (2*m) := by
        rw [div_mul_eq_mul_div, mul_one_div, div_div]

theorem disc_move (a b a' b' wk : ℝ) :
    disc a' b' wk ≤ disc a b wk + (|a' - a| + |b' - b|) / 2 := by
  unfold disc
  have h1 : |(-|a' - b'| / 2) - (-wk / 2)| ≤ |(-|a - b| / 2) - (-wk / 2)| + |(|a - b| - |a' - b'|)| / 2 := by
    have := abs_sub_le ((-|a' - b'| / 2) - (-wk / 2)) ((-|a - b| / 2) - (-wk / 2)) 0
    rw [show (-|a' - b'| / 2) - (-wk / 2) - ((-|a - b| / 2) - (-wk / 2)) = (|a - b| - |a' - b'|)/2
      by ring] at this
    have e : |(|a - b| - |a' - b'|) / 2| = |(|a - b| - |a' - b'|)| / 2 := by
      rw [abs_div, abs_two]
    have := abs_sub_abs_le_abs_sub ((-|a' - b'| / 2) - (-wk / 2)) ((-|a - b| / 2) - (-wk / 2))
    rw [show (-|a' - b'| / 2) - (-wk / 2) - ((-|a - b| / 2) - (-wk / 2)) = (|a - b| - |a' - b'|)/2
      by ring, e] at this
    linarith
  have h2 : |(|a - b| - |a' - b'|)| ≤ |a' - a| + |b' - b| := by
    have := abs_abs_sub_abs_le_abs_sub (a - b) (a' - b')
    have t : |a - b - (a' - b')| ≤ |a' - a| + |b' - b| := by
      rw [show a - b - (a' - b') = -(a' - a) + (b' - b) by ring]
      exact (abs_add _ _).trans (by rw [abs_neg])
    linarith
  linarith

/-- "Two tractable regimes", approximation on a path: restricting labels to the `m+1`
multiples of `B/m`, the dynamic program value is achieved by labels in `[0,B]` and exceeds
any achievable maximum discrepancy by at most `B/(2m)`. Each step examines `(m+1)^2` pairs of
levels. -/
theorem approx_path (hB : 0 < B) (hm : 0 < m) (n : ℕ) :
    (∃ y : ℕ → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ B) ∧
        ∀ i < n, disc (y i) (y (i+1)) (w i) ≤ dpValue (B := B) (m := m) (w := w) n) ∧
    (∀ E, 0 ≤ E →
      (∃ y : ℕ → ℝ, (∀ i ≤ n, 0 ≤ y i ∧ y i ≤ B) ∧ ∀ i < n, disc (y i) (y (i+1)) (w i) ≤ E) →
      dpValue (B := B) (m := m) (w := w) n ≤ E + B / (2*m)) ∧
    Fintype.card (Fin (m+1) × Fin (m+1)) = (m+1)^2 := by
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  refine ⟨?_, ?_, by simp [sq]⟩
  · obtain ⟨j,_,hj⟩ := exists_mem_eq_inf' univ_nonempty (val B m w n)
    obtain ⟨g,_,hb⟩ := (val_spec n j).1
    refine ⟨fun i => lev B m (g i), fun i => ⟨?_, ?_⟩, fun i hi => ?_⟩
    · simp only [lev]
      exact div_nonneg (mul_nonneg hB.le (Nat.cast_nonneg _)) mp.le
    · simp only [lev]
      rw [div_le_iff₀ mp]
      have : ((g i : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.le_of_lt_succ (g i).2
      nlinarith
    · simp only [dpValue]
      rw [hj]
      exact hb i hi
  · rintro E hE ⟨y,hy,hd⟩
    choose r hr using fun i => round_level hB hm (y := if i ≤ n then y i else 0)
      (by split_ifs with h; exact hy i h; exact ⟨le_rfl, hB.le⟩)
    have E0 : 0 ≤ E + B / (2*m) := add_nonneg hE (div_nonneg hB.le (by positivity))
    have hstep (i : ℕ) (hi : i < n) :
        disc (lev B m (r i)) (lev B m (r (i+1))) (w i) ≤ E + B / (2*m) := by
      have a := hr i
      have b := hr (i+1)
      simp only [if_pos hi.le, if_pos (show i+1 ≤ n by omega)] at a b
      have := disc_move (y i) (y (i+1)) (lev B m (r i)) (lev B m (r (i+1))) (w i)
      have := hd i hi
      have e : B / (2*m) + B / (2*m) = 2 * (B / (2*m)) := by ring
      linarith
    exact (inf'_le _ (mem_univ (r n))).trans ((val_spec n (r n)).2 r rfl _ E0 hstep)

end Approx

end
end VCC.Appx
