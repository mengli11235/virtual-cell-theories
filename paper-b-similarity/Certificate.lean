import Prediction

/-!
# A finite certificate for dominance at every larger budget
Shift the slope budget to L₀ + t. Each line is indexed by an ordered pair
of training records and bounds twice the pointwise radius from above.
-/
namespace VCC
namespace Ranking
noncomputable section
open Finset

structure Line where
  b : ℝ
  k : ℝ

def val (a : Line) (t : ℝ) := a.b + t * a.k
def cross (a b : Line) := (b.b - a.b) / (a.k - b.k)

/-- Either the first line works everywhere, or two half-lines overlap.
All divisions used in the second case have nonzero denominators. -/
def Witness (a c b : Line) : Prop :=
  (a.b ≤ b.b ∧ a.k ≤ b.k) ∨
  (a.b ≤ b.b ∧ b.k < a.k ∧ c.k < b.k ∧ cross b c ≤ cross a b)

theorem witness_covers {a c b : Line} (h : Witness a c b) {t : ℝ} (ht : 0 ≤ t) :
    val a t ≤ val b t ∨ val c t ≤ val b t := by
  unfold val
  rcases h with ⟨hb, hk⟩ | ⟨_, h₁, h₂, he⟩
  · exact Or.inl (add_le_add hb (mul_le_mul_of_nonneg_left hk ht))
  rcases le_total t (cross a b) with ht' | ht'
  · have hmul := (le_div_iff₀ (sub_pos.mpr h₁)).mp ht'
    exact Or.inl (by linarith only [hmul])
  · have hmul := (div_le_iff₀ (sub_pos.mpr h₂)).mp (he.trans ht')
    exact Or.inr (by linarith only [hmul])

variable {A B : Type*} [Fintype A]

/-- Exact alternative for one right hand line, including equality at a crossing. -/
theorem ray_iff (a : A → Line) (b : Line) :
    (∀ t : ℝ, 0 ≤ t → ∃ i, val (a i) t ≤ val b t) ↔
    ∃ i j, Witness (a i) (a j) b := by
  classical
  constructor
  · intro h
    by_cases hsingle : ∃ i, (a i).b ≤ b.b ∧ (a i).k ≤ b.k
    · obtain ⟨i, hi⟩ := hsingle
      exact ⟨i, i, Or.inl hi⟩
    have steep : ∀ i, (a i).b ≤ b.b → b.k < (a i).k :=
      fun i hi => lt_of_not_ge (fun he => hsingle ⟨i, hi, he⟩)
    let left := univ.filter (fun i => (a i).b ≤ b.b)
    obtain ⟨i₀, hi₀⟩ := h 0 le_rfl
    have hn : left.Nonempty :=
      ⟨i₀, mem_filter.mpr ⟨mem_univ _, by simpa [val] using hi₀⟩⟩
    obtain ⟨i, hi, best⟩ := left.exists_max_image (fun i => cross (a i) b) hn
    have hbi := (mem_filter.mp hi).2
    have hki := steep i hbi
    have ht : 0 ≤ cross (a i) b := div_nonneg (sub_nonneg.mpr hbi) (sub_nonneg.mpr hki.le)
    have after : ∀ u, cross (a i) b < u → ∃ j, (a j).k < b.k ∧ cross b (a j) ≤ u := by
      intro u hu
      obtain ⟨j, hj⟩ := h u (ht.trans hu.le)
      unfold val at hj
      have hb : b.b < (a j).b := by
        by_contra! hb'
        have hx : u ≤ cross (a j) b :=
          (le_div_iff₀ (sub_pos.mpr (steep j hb'))).mpr (by linarith only [hj])
        exact (not_le.mpr hu) (hx.trans (best j (mem_filter.mpr ⟨mem_univ _, hb'⟩)))
      have hk : (a j).k < b.k := by
        by_contra! hk'
        linarith only [hj, hb, mul_le_mul_of_nonneg_left hk' (ht.trans hu.le)]
      exact ⟨j, hk, (div_le_iff₀ (sub_pos.mpr hk)).mpr (by linarith only [hj])⟩
    let right := univ.filter (fun j => (a j).k < b.k)
    obtain ⟨j₀, hj₀, _⟩ := after (cross (a i) b + 1) (by linarith)
    have hn' : right.Nonempty := ⟨j₀, mem_filter.mpr ⟨mem_univ _, hj₀⟩⟩
    obtain ⟨j, hj, best'⟩ := right.exists_min_image (fun j => cross b (a j)) hn'
    refine ⟨i, j, Or.inr ⟨hbi, hki, (mem_filter.mp hj).2, ?_⟩⟩
    by_contra! hlt
    obtain ⟨k, hk, hh⟩ := after ((cross (a i) b + cross b (a j)) / 2) (by linarith)
    have hb : cross b (a j) ≤ cross b (a k) := best' k (mem_filter.mpr ⟨mem_univ _, hk⟩)
    linarith only [hb, hh, hlt]
  · rintro ⟨i, j, hw⟩ t ht
    exact (witness_covers hw ht).elim (fun he => ⟨i, he⟩) (fun he => ⟨j, he⟩)

variable [Nonempty A] [Fintype B] [Nonempty B]
def floorAt (a : A → Line) (t : ℝ) := univ.inf' univ_nonempty (fun i => val (a i) t)

theorem order_iff (a : A → Line) (b : B → Line) :
    (∀ t : ℝ, 0 ≤ t → floorAt a t ≤ floorAt b t) ↔
    ∀ j, ∃ i k, Witness (a i) (a k) (b j) := by
  constructor
  · intro h j
    apply (ray_iff a (b j)).mp
    intro t ht
    obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' univ_nonempty (fun i => val (a i) t)
    refine ⟨i, ?_⟩
    exact hi.ge.trans ((h t ht).trans (inf'_le (fun j => val (b j) t) (mem_univ j)))
  · intro h t ht
    apply le_inf'
    intro j _
    obtain ⟨i, hi⟩ := (ray_iff a (b j)).mpr (h j) t ht
    exact (inf'_le (fun i => val (a i) t) (mem_univ i)).trans hi

variable {X : Type*} [PseudoMetricSpace X]
def pairs (D : Panel A X) (x : X) (ij : A × A) : Line :=
  let d := dist (D.x ij.1) x + dist (D.x ij.2) x
  ⟨D.hi ij.1 - D.lo ij.2 + D.L * d, d⟩

def grow (D : Panel A X) (t : ℝ) (ht : 0 ≤ t) : Panel A X :=
  { D with L := D.L + t, nonneg := add_nonneg D.nonneg ht }

omit [Fintype A] [Nonempty A] in
theorem compatible_grow (D : Panel A X) (h : D.Compatible) (t : ℝ) (ht : 0 ≤ t) :
    (grow D t ht).Compatible := by
  intro i j
  exact (h i j).trans (add_le_add_left
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right ht) dist_nonneg) _)

theorem pair_formula (D : Panel A X) (x : X) (t : ℝ) (ht : 0 ≤ t) :
    floorAt (pairs D x) t = 2 * (grow D t ht).radius x := by
  let E := grow D t ht
  have h : ∀ i j, val (pairs D x (i,j)) t =
      E.hi i + E.L * dist (E.x i) x - (E.lo j - E.L * dist (E.x j) x) := by
    intro i j
    simp only [val, pairs, E, grow]
    ring
  change floorAt _ _ = 2 * E.radius x
  unfold Panel.radius
  apply le_antisymm
  · obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' univ_nonempty
      (fun i => E.hi i + E.L * dist (E.x i) x)
    obtain ⟨j, _, hj⟩ := exists_mem_eq_sup' univ_nonempty
      (fun j => E.lo j - E.L * dist (E.x j) x)
    refine (inf'_le (fun p => val (pairs D x p) t) (mem_univ (i,j))).trans ?_
    rw [h, Panel.upper, Panel.lower, hi, hj]
    linarith
  · apply le_inf'
    rintro ⟨i, j⟩ _
    rw [h]
    linarith only [E.upper_le x i, E.lower_ge x j]

theorem all_budgets_iff (D : Panel A X) (x y : X) :
    (∀ t : ℝ, ∀ ht : 0 ≤ t, (grow D t ht).radius x ≤ (grow D t ht).radius y) ↔
    ∀ j, ∃ i k, Witness (pairs D x i) (pairs D x k) (pairs D y j) := by
  rw [← order_iff]
  constructor
  · intro h t ht
    rw [pair_formula D x t ht, pair_formula D y t ht]
    linarith only [h t ht]
  · intro h t ht
    have he := h t ht
    rw [pair_formula D x t ht, pair_formula D y t ht] at he
    linarith only [he]

end
end Ranking
end VCC
