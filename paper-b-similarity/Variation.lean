import Certificate

/-!
# A limit on large rank reversals, even at unevenly spaced budgets
n counts the interior grid points. The two endpoints are additional.
-/
namespace VCC
namespace Ranking
noncomputable section
open Finset
variable {A X : Type*} [Fintype A] [Nonempty A] [PseudoMetricSpace X]

/-- The agreement with the actual radius is used only for nonnegative offsets. -/
def curve (D : Panel A X) (x : X) (t : ℝ) := floorAt (pairs D x) t / 2

theorem curve_eq (D : Panel A X) (x : X) (t : ℝ) (ht : 0 ≤ t) :
    curve D x t = (grow D t ht).radius x := by
  rw [curve, pair_formula D x t ht]
  ring

def Supported (f : ℝ → ℝ) (M : ℝ) : Prop :=
  ∀ t, ∃ k, 0 ≤ k ∧ k ≤ M ∧ ∀ u, f u ≤ f t + (u - t) * k

theorem curve_support (D : Panel A X) (x : X) (M : ℝ)
    (h : ∀ i, dist (D.x i) x ≤ M) : Supported (curve D x) M := by
  intro t
  obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' univ_nonempty (fun i => val (pairs D x i) t)
  have he : floorAt (pairs D x) t = val (pairs D x i) t := hi
  refine ⟨(pairs D x i).k / 2, ?_, ?_, ?_⟩
  · simp only [pairs]
    exact div_nonneg (add_nonneg dist_nonneg dist_nonneg) (by norm_num)
  · simp only [pairs]
    linarith only [h i.1, h i.2]
  · intro u
    have hu : floorAt (pairs D x) u ≤ val (pairs D x i) u :=
      inf'_le (fun i => val (pairs D x i) u) (mem_univ i)
    rw [curve, curve, he]
    unfold val at hu ⊢
    linarith only [hu]

def inc (s : ℕ → ℝ) (i : ℕ) := s (i+1) - s i
def sec (s : ℕ → ℝ) (f : ℝ → ℝ) (i : ℕ) :=
  (f (s (i+1)) - f (s i)) / inc s i

theorem sec_bounds {f : ℝ → ℝ} {M : ℝ} (hf : Supported f M)
    {s : ℕ → ℝ} {i : ℕ} (hi : 0 < inc s i) :
    0 ≤ sec s f i ∧ sec s f i ≤ M := by
  obtain ⟨k, _, hu, ha⟩ := hf (s i)
  obtain ⟨l, hl, _, hb⟩ := hf (s (i+1))
  unfold sec
  constructor
  · apply div_nonneg _ hi.le
    have he := mul_nonneg hi.le hl
    unfold inc at he
    linarith only [he, hb (s i)]
  · apply (div_le_iff₀ hi).mpr
    have he := mul_le_mul_of_nonneg_left hu hi.le
    unfold inc at he ⊢
    linarith only [he, ha (s (i+1))]

theorem sec_decreases {f : ℝ → ℝ} {M : ℝ} (hf : Supported f M)
    {s : ℕ → ℝ} {i : ℕ} (hi : 0 < inc s i) (hj : 0 < inc s (i+1)) :
    sec s f (i+1) ≤ sec s f i := by
  obtain ⟨k, _, _, h⟩ := hf (s (i+1))
  unfold sec
  apply le_trans (b := k)
  · apply (div_le_iff₀ hj).mpr
    unfold inc
    linarith only [h (s (i+1+1))]
  · apply (le_div_iff₀ hi).mpr
    unfold inc
    linarith only [h (s i)]

/-- Consecutive signed differences have opposite directions, each with gap at least e. -/
def Flip (f g : ℝ → ℝ) (s : ℕ → ℝ) (e : ℝ) (i : ℕ) : Prop :=
  (f (s i) + e ≤ g (s i) ∧ g (s (i+1)) + e ≤ f (s (i+1))) ∨
  (g (s i) + e ≤ f (s i) ∧ f (s (i+1)) + e ≤ g (s (i+1)))

theorem sec_margin {f g : ℝ → ℝ} {s : ℕ → ℝ} {i : ℕ} {e : ℝ}
    (hi : 0 < inc s i) (h₁ : f (s i) + e ≤ g (s i))
    (h₂ : g (s (i+1)) + e ≤ f (s (i+1))) :
    2 * e / inc s i ≤ sec s f i - sec s g i := by
  unfold sec
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (by linarith only [h₁, h₂]) hi.le

theorem drop {f g : ℝ → ℝ} {M N : ℝ} (hf : Supported f M) (hg : Supported g N)
    {s : ℕ → ℝ} {i : ℕ} {e : ℝ} (he : 0 < e)
    (hi : 0 < inc s i) (hj : 0 < inc s (i+1))
    (ha : Flip f g s e i) (hb : Flip f g s e (i+1)) :
    2*e / inc s i + 2*e / inc s (i+1) ≤
      (sec s f i + sec s g i) - (sec s f (i+1) + sec s g (i+1)) := by
  rcases ha with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases hb with ⟨c,d⟩ | ⟨c,d⟩
  · linarith only [b,c,he]
  · linarith only [sec_margin hi a b, sec_margin hj c d, sec_decreases hg hi hj]
  · linarith only [sec_margin hi a b, sec_margin hj c d, sec_decreases hf hi hj]
  · linarith only [b,c,he]

/-- A scaled reciprocal bound obtained by completing a square. -/
theorem reciprocal {e h : ℝ} (he : 0 < e) (hh : 0 < h) (T k : ℝ) :
    2 * e * (2*k*T - k^2*h) ≤ T^2 * (2 * e / h) := by
  rw [← mul_div_assoc]
  apply (le_div_iff₀ hh).mpr
  linarith only [mul_nonneg he.le (sq_nonneg (T - k*h))]

/-- A uniform margin cannot exceed a constant times the inverse square
of the number of interior budgets. No equal spacing assumption is needed. -/
theorem reversal_bound {f g : ℝ → ℝ} {M N : ℝ} (hf : Supported f M) (hg : Supported g N)
    {s : ℕ → ℝ} {n : ℕ} {e : ℝ} (he : 0 < e)
    (hgrid : ∀ i ≤ n, 0 < inc s i) (halt : ∀ i ≤ n, Flip f g s e i) :
    4 * e * (n : ℝ)^2 ≤ (s (n+1) - s 0) * (M + N) := by
  let T := s (n+1) - s 0
  let v := fun i => sec s f i + sec s g i
  have hT : 0 < T := by
    have heq : ∑ i ∈ range (n+1), inc s i = T := sum_range_sub s (n+1)
    rw [← heq]
    exact sum_pos (fun i hi => hgrid i (Nat.le_of_lt_succ (mem_range.mp hi)))
      (nonempty_range_iff.mpr (Nat.succ_ne_zero n))
  have hlocal : ∀ i ∈ range n,
      8*e*n*T - 2*e*(n:ℝ)^2 * (inc s i + inc s (i+1)) ≤ T^2 * (v i - v (i+1)) := by
    intro i hi
    have hk : i + 1 ≤ n := mem_range.mp hi
    have hl := Nat.le_of_succ_le hk
    have hd := drop hf hg he (hgrid i hl) (hgrid _ hk) (halt i hl) (halt _ hk)
    unfold v
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hd (sq_nonneg T))
    rw [mul_add (T^2)]
    refine le_trans ?_ (add_le_add (reciprocal he (hgrid i hl) T n)
      (reciprocal he (hgrid (i+1) hk) T n))
    apply le_of_eq
    ring
  have hs := sum_le_sum hlocal
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, sum_add_distrib,
      ← mul_sum, sum_range_sub' v n] at hs
  have h₁ : ∑ i ∈ range n, inc s i = s n - s 0 := sum_range_sub s n
  have h₂ : ∑ i ∈ range n, inc s (i+1) = s (n+1) - s 1 := sum_range_sub (fun i => s (i+1)) n
  rw [h₁,h₂] at hs
  have span : s n - s 0 + (s (n+1) - s 1) ≤ 2*T := by
    have h₀ := hgrid 0 (Nat.zero_le _)
    have hn := hgrid n le_rfl
    unfold inc at h₀ hn
    unfold T
    linarith only [h₀, hn]
  have hv : v 0 - v n ≤ M + N := by
    unfold v
    linarith only [(sec_bounds hf (hgrid 0 (Nat.zero_le _))).2,
      (sec_bounds hg (hgrid 0 (Nat.zero_le _))).2,
      (sec_bounds hf (hgrid n le_rfl)).1, (sec_bounds hg (hgrid n le_rfl)).1]
  change _ ≤ T * (M + N)
  apply le_of_mul_le_mul_left _ hT
  have hw := mul_le_mul_of_nonneg_left span (show 0 ≤ 2*e*(n:ℝ)^2 by positivity)
  linarith only [hw, hs, mul_le_mul_of_nonneg_left hv (sq_nonneg T)]

theorem panel_reversal_bound (D : Panel A X) (x y : X) {M N : ℝ}
    (hx : ∀ i, dist (D.x i) x ≤ M) (hy : ∀ i, dist (D.x i) y ≤ N)
    {s : ℕ → ℝ} {n : ℕ} {e : ℝ} (he : 0 < e)
    (hgrid : ∀ i ≤ n, 0 < inc s i)
    (halt : ∀ i ≤ n, Flip (curve D x) (curve D y) s e i) :
    4 * e * (n : ℝ)^2 ≤ (s (n+1) - s 0) * (M + N) :=
  reversal_bound (curve_support D x M hx) (curve_support D y N hy) he hgrid halt

end
end Ranking
end VCC
