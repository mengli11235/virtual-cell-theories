import Diversity

/-! Finite diversities of negative type (Wu, Bryant and Tupper) and the
subproblem costs of Appendix `sec:div`. -/
namespace VCC.Appx
noncomputable section
open Finset
open scoped Classical

/-- The pairwise maximum is a conditionally negative definite kernel. -/
theorem max_kernel {ι : Type*} [Fintype ι] (v α : ι → ℝ) (hv : ∑ i, v i = 0) :
    ∑ i, ∑ j, v i * v j * max (α i) (α j) ≤ 0 := by
  suffices h : ∀ S : Finset ℝ, ∀ α : ι → ℝ, (∀ i, α i ∈ S) →
      ∑ i, ∑ j, v i * v j * max (α i) (α j) ≤ 0 from h (univ.image α) α (by simp)
  intro S
  induction S using Finset.induction_on_min with
  | h0 =>
    intro α h
    exact le_of_eq (sum_eq_zero fun i _ => absurd (h i) (not_mem_empty _))
  | step a s hlt ih =>
    intro α hα
    by_cases hs : s.Nonempty
    · let μ := s.min' hs
      have ha : a < μ := hlt μ (min'_mem s hs)
      let β := fun i => max (α i) μ
      have hβ (i : ι) : β i ∈ s := by
        rcases mem_insert.mp (hα i) with e|e
        · simp only [β, e, max_eq_right ha.le]
          exact min'_mem s hs
        · have e2 : β i = α i := max_eq_left (min'_le s _ e)
          rw [e2]
          exact e
      let u := fun i => if α i = a then v i else 0
      have key (i j : ι) : v i * v j * max (α i) (α j) =
          v i * v j * max (β i) (β j) - (μ - a) * (u i * u j) := by
        have lo (k : ι) (hk : α k ≠ a) : μ ≤ α k := by
          rcases mem_insert.mp (hα k) with e|e
          · exact absurd e hk
          · exact min'_le s _ e
        simp only [β, u]
        by_cases hi : α i = a <;> by_cases hj : α j = a
        · simp only [hi, hj, if_true, max_self, max_eq_right ha.le]
          ring
        · simp only [hi, hj, if_true, if_false, mul_zero, sub_zero, max_eq_right ha.le,
            max_eq_left (lo j hj), max_eq_right (ha.le.trans (lo j hj)), max_eq_right (lo j hj)]
        · simp only [hi, hj, if_true, if_false, zero_mul, mul_zero, sub_zero,
            max_eq_right ha.le, max_eq_left (lo i hi), max_eq_left (ha.le.trans (lo i hi))]
        · simp only [hi, hj, if_false, mul_zero, sub_zero, max_eq_left (lo i hi),
            max_eq_left (lo j hj)]
      have e : ∑ i, ∑ j, v i * v j * max (α i) (α j) =
          ∑ i, ∑ j, v i * v j * max (β i) (β j) - (μ - a) * ((∑ i, u i) * (∑ j, u j)) := by
        simp_rw [key, sum_sub_distrib, sum_mul_sum, mul_sum]
      rw [e]
      have h1 := ih β hβ
      have h2 := mul_nonneg (sub_nonneg.mpr ha.le) (mul_self_nonneg (∑ i, u i))
      linarith
    · have hc (i : ι) : α i = a := by
        rcases mem_insert.mp (hα i) with e|e
        · exact e
        · exact absurd ⟨_, e⟩ hs
      simp_rw [hc, max_self, ← sum_mul, ← sum_mul_sum, hv]
      simp

theorem sum_sub {α : Type*} [Fintype α] (p : α → Prop) [Fintype {y // p y}] (F : α → ℝ) :
    ∑ y : {y // p y}, F y.1 = ∑ y, if p y then F y else 0 := by
  rw [← Finset.sum_subtype (univ.filter p) (by simp) F, sum_filter]

variable {X : Type*}

/-- The diversity `δ_neg` on `ℝ^k`, with value zero on the empty set. -/
def deltaNeg {k : ℕ} (S : Finset (Fin k → ℝ)) : ℝ :=
  if h : S.Nonempty then
    (∑ j, S.sup' h (fun a => a j)) - S.inf' h (fun a => ∑ j, a j)
  else 0

/-- The diversity conditions (D1) and (D2), as stated in Appendix `sec:div`. -/
structure IsDiversity (δ : Finset X → ℝ) : Prop where
  nonneg : ∀ A, 0 ≤ δ A
  eq_zero : ∀ A, δ A = 0 ↔ A.card ≤ 1
  triangle : ∀ A B C, C.Nonempty → δ (A ∪ B) ≤ δ (A ∪ C) + δ (C ∪ B)

/-- Negative type: zero-sum vectors indexed by the nonempty subsets. -/
def NegType [Fintype X] (δ : Finset X → ℝ) : Prop :=
  ∀ v : {A : Finset X // A.Nonempty} → ℝ, ∑ A, v A = 0 →
    ∑ A, ∑ B, v A * v B * δ (A.1 ∪ B.1) ≤ 0

/-- The pullback of `δ_neg` along a map into `ℝ^k`. -/
def pullNeg {k : ℕ} (a : X → Fin k → ℝ) (A : Finset X) : ℝ :=
  if h : A.Nonempty then
    (∑ j, A.sup' h (fun x => a x j)) - A.inf' h (fun x => ∑ j, a x j)
  else 0

theorem pull_eq {k : ℕ} (a : X → Fin k → ℝ) (A : Finset X) :
    deltaNeg (A.image a) = pullNeg a A := by
  unfold deltaNeg pullNeg
  by_cases h : A.Nonempty
  · rw [dif_pos (h.image a), dif_pos h]
    simp only [sup'_image, inf'_image]
    rfl
  · rw [dif_neg (by rwa [image_nonempty]), dif_neg h]

theorem inf'_neg {s : Finset X} (h : s.Nonempty) (f : X → ℝ) :
    s.inf' h f = -s.sup' h (fun x => -f x) := by
  obtain ⟨x,hx,e⟩ := exists_mem_eq_sup' h (fun x => -f x)
  apply le_antisymm
  · rw [e, neg_neg]
    exact inf'_le f hx
  · apply le_inf'
    intro y hy
    linarith only [le_sup' (fun x => -f x) hy]

theorem pull_sup {k : ℕ} (a : X → Fin k → ℝ) {A : Finset X} (h : A.Nonempty) :
    pullNeg a A = (∑ j, A.sup' h (fun x => a x j)) + A.sup' h (fun x => -∑ j, a x j) := by
  rw [pullNeg, dif_pos h, inf'_neg h, sub_neg_eq_add]

theorem pull_negType [Fintype X] {k : ℕ} (a : X → Fin k → ℝ) : NegType (pullNeg a) := by
  intro v hv
  let M := fun (j : Fin k) (A : {A : Finset X // A.Nonempty}) => A.1.sup' A.2 (fun x => a x j)
  let N := fun (A : {A : Finset X // A.Nonempty}) => A.1.sup' A.2 (fun x => -∑ j, a x j)
  have e (A B : {A : Finset X // A.Nonempty}) : pullNeg a (A.1 ∪ B.1) =
      (∑ j, max (M j A) (M j B)) + max (N A) (N B) := by
    rw [pull_sup a (A.2.mono subset_union_left), sup'_union A.2 B.2]
    simp only [sup'_union A.2 B.2]
    rfl
  have split : ∑ A, ∑ B, v A * v B * pullNeg a (A.1 ∪ B.1) =
      (∑ j, ∑ A, ∑ B, v A * v B * max (M j A) (M j B)) +
        ∑ A, ∑ B, v A * v B * max (N A) (N B) := by
    simp_rw [e, mul_add, mul_sum, sum_add_distrib]
    congr 1
    exact (sum_congr rfl fun A _ => sum_comm).trans sum_comm
  rw [split]
  have h1 := sum_nonpos (fun j (_ : j ∈ (univ : Finset (Fin k))) => max_kernel v (M j) hv)
  have h2 := max_kernel v N hv
  linarith only [h1,h2]

theorem pull_pair {k : ℕ} (a : X → Fin k → ℝ) {A : Finset X} {x y : X}
    (hx : x ∈ A) (hy : y ∈ A) : ∑ j, |a x j - a y j| ≤ 2 * pullNeg a A := by
  have h : A.Nonempty := ⟨x,hx⟩
  rw [pullNeg, dif_pos h]
  have i1 := inf'_le (fun z => ∑ j, a z j) hx
  have i2 := inf'_le (fun z => ∑ j, a z j) hy
  have hs : ∑ j, |a x j - a y j| ≤
      ∑ j, (2 * A.sup' h (fun z => a z j) - a x j - a y j) := by
    apply sum_le_sum
    intro j _
    have u := le_sup' (fun z => a z j) hx
    have w := le_sup' (fun z => a z j) hy
    apply abs_sub_le_iff.mpr
    constructor <;> linarith only [u,w]
  simp only [sum_sub_distrib, ← mul_sum] at hs
  linarith only [hs,i1,i2]

theorem pull_nonneg {k : ℕ} (a : X → Fin k → ℝ) (A : Finset X) : 0 ≤ pullNeg a A := by
  by_cases h : A.Nonempty
  · obtain ⟨x,hx⟩ := h
    have e := pull_pair a hx hx
    simp only [sub_self, abs_zero, sum_const_zero] at e
    linarith only [e]
  · rw [pullNeg, dif_neg h]

theorem pull_singleton {k : ℕ} (a : X → Fin k → ℝ) (x : X) : pullNeg a {x} = 0 := by
  rw [pullNeg, dif_pos (singleton_nonempty x)]
  simp only [sup'_singleton, inf'_singleton, sub_self]

theorem pull_mono {k : ℕ} (a : X → Fin k → ℝ) {A B : Finset X} (hb : B.Nonempty)
    (h : B ⊆ A) : pullNeg a B ≤ pullNeg a A := by
  have ha := hb.mono h
  rw [pullNeg, pullNeg, dif_pos ha, dif_pos hb]
  have u : ∑ j, B.sup' hb (fun x => a x j) ≤ ∑ j, A.sup' ha (fun x => a x j) :=
    sum_le_sum fun j _ => sup'_mono _ h hb
  have w := inf'_mono (fun x => ∑ j, a x j) h hb
  linarith only [u,w]

theorem pull_diversity {k : ℕ} {a : X → Fin k → ℝ}
    (ha : Function.Injective a) : IsDiversity (pullNeg a) := by
  refine ⟨pull_nonneg a, fun A => ⟨fun h => ?_, fun h => ?_⟩, fun A B C hc => ?_⟩
  · by_contra hn
    obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp (not_le.mp hn)
    obtain ⟨j,hj⟩ : ∃ j, a x j ≠ a y j := by
      by_contra hall
      push_neg at hall
      exact ne (ha (funext hall))
    have p := pull_pair a hx hy
    have q : |a x j - a y j| ≤ ∑ i, |a x i - a y i| :=
      single_le_sum (f := fun i => |a x i - a y i|) (fun i _ => abs_nonneg _) (mem_univ j)
    have r : 0 < |a x j - a y j| := abs_pos.mpr (sub_ne_zero.mpr hj)
    linarith only [p,q,r,h]
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with e|e
    · rw [card_eq_zero.mp e, pullNeg, dif_neg (by simp)]
    · obtain ⟨x,rfl⟩ := card_eq_one.mp e
      exact pull_singleton a x
  · by_cases hab : (A ∪ B).Nonempty
    · obtain ⟨c,hcC⟩ := hc
      have h1 : (A ∪ C).Nonempty := ⟨c, mem_union_right _ hcC⟩
      have h2 : (C ∪ B).Nonempty := ⟨c, mem_union_left _ hcC⟩
      rw [pullNeg, pullNeg, pullNeg, dif_pos hab, dif_pos h1, dif_pos h2]
      have sups : ∑ j, (A ∪ B).sup' hab (fun x => a x j) ≤
          ∑ j, ((A ∪ C).sup' h1 (fun x => a x j) + (C ∪ B).sup' h2 (fun x => a x j) - a c j) := by
        apply sum_le_sum
        intro j _
        apply sup'_le
        intro x hx
        rcases mem_union.mp hx with hx|hx
        · linarith only [le_sup' (fun x => a x j) (mem_union_left C hx),
            le_sup' (fun x => a x j) (mem_union_left B hcC)]
        · linarith only [le_sup' (fun x => a x j) (mem_union_right C hx),
            le_sup' (fun x => a x j) (mem_union_right A hcC)]
      have infs : (A ∪ C).inf' h1 (fun x => ∑ j, a x j) + (C ∪ B).inf' h2 (fun x => ∑ j, a x j)
          - ∑ j, a c j ≤ (A ∪ B).inf' hab (fun x => ∑ j, a x j) := by
        apply le_inf'
        intro x hx
        rcases mem_union.mp hx with hx|hx
        · linarith only [inf'_le (fun x => ∑ j, a x j) (mem_union_left C hx),
            inf'_le (fun x => ∑ j, a x j) (mem_union_left B hcC)]
        · linarith only [inf'_le (fun x => ∑ j, a x j) (mem_union_right C hx),
            inf'_le (fun x => ∑ j, a x j) (mem_union_right A hcC)]
      simp only [sum_sub_distrib, sum_add_distrib] at sups
      linarith only [sups,infs]
    · rw [pullNeg, dif_neg hab]
      linarith only [pull_nonneg a (A ∪ C), pull_nonneg a (C ∪ B)]

section Mobius
variable [Fintype X]

/-- Moebius coefficients on the Boolean lattice of subsets. -/
def mob (δ : Finset X → ℝ) (Y : Finset X) : ℝ :=
  ∑ B, if Y ⊆ B then (-1:ℝ) ^ (B \ Y).card * δ B else 0

omit [Fintype X] in
theorem neg_one_powerset (D : Finset X) :
    (∑ m ∈ D.powerset, (-1:ℝ) ^ m.card) = if D = ∅ then 1 else 0 := by
  have h := congrArg (fun z : ℤ => (z:ℝ)) (sum_powerset_neg_one_pow_card (x := D))
  push_cast at h
  exact h

theorem alt_low (Y Z : Finset X) :
    (∑ A, if Y ⊆ A ∧ A ⊆ Z then (-1:ℝ) ^ (A \ Y).card else 0) = if Y = Z then 1 else 0 := by
  by_cases hyz : Y ⊆ Z
  · rw [← sum_filter]
    have e : ∑ A ∈ univ.filter (fun A => Y ⊆ A ∧ A ⊆ Z), (-1:ℝ) ^ (A \ Y).card =
        ∑ D ∈ (Z \ Y).powerset, (-1:ℝ) ^ D.card := by
      apply sum_nbij' (fun A => A \ Y) (fun D => D ∪ Y)
      · intro A hA
        simp only [mem_filter, mem_univ, true_and, mem_powerset] at hA ⊢
        exact Finset.sdiff_subset_sdiff hA.2 (Subset.refl Y)
      · intro D hD
        simp only [mem_filter, mem_univ, true_and, mem_powerset] at hD ⊢
        exact ⟨subset_union_right, union_subset (hD.trans sdiff_subset) hyz⟩
      · intro A hA
        simp only [mem_filter, mem_univ, true_and, mem_powerset] at hA
        exact sdiff_union_of_subset hA.1
      · intro D hD
        simp only [mem_filter, mem_univ, true_and, mem_powerset] at hD
        exact union_sdiff_cancel_right (disjoint_of_subset_left hD sdiff_disjoint)
      · intro A _
        rfl
    rw [e, neg_one_powerset]
    by_cases h : Y = Z
    · rw [if_pos h, if_pos (by rw [h, Finset.sdiff_self])]
    · rw [if_neg h, if_neg (fun k => h (subset_antisymm hyz (sdiff_eq_empty_iff_subset.mp k)))]
  · rw [if_neg (fun h' => hyz (by rw [h']))]
    apply sum_eq_zero
    intro A _
    rw [if_neg]
    rintro ⟨h1,h2⟩
    exact hyz (h1.trans h2)

theorem alt_high (Y Z : Finset X) :
    (∑ A, if Y ⊆ A ∧ A ⊆ Z then (-1:ℝ) ^ (Z \ A).card else 0) = if Y = Z then 1 else 0 := by
  by_cases hyz : Y ⊆ Z
  · rw [← sum_filter]
    have e : ∑ A ∈ univ.filter (fun A => Y ⊆ A ∧ A ⊆ Z), (-1:ℝ) ^ (Z \ A).card =
        ∑ D ∈ (Z \ Y).powerset, (-1:ℝ) ^ D.card := by
      apply sum_nbij' (fun A => Z \ A) (fun D => Z \ D)
      · intro A hA
        simp only [mem_filter, mem_univ, true_and, mem_powerset] at hA ⊢
        exact Finset.sdiff_subset_sdiff (Subset.refl Z) hA.1
      · intro D hD
        simp only [mem_filter, mem_univ, true_and, mem_powerset] at hD ⊢
        refine ⟨subset_sdiff.mpr ⟨hyz, ?_⟩, sdiff_subset⟩
        exact (disjoint_of_subset_left hD sdiff_disjoint).symm
      · intro A hA
        simp only [mem_filter, mem_univ, true_and, mem_powerset] at hA
        exact Finset.sdiff_sdiff_eq_self hA.2
      · intro D hD
        simp only [mem_filter, mem_univ, true_and, mem_powerset] at hD
        exact Finset.sdiff_sdiff_eq_self (hD.trans sdiff_subset)
      · intro A _
        rfl
    rw [e, neg_one_powerset]
    by_cases h : Y = Z
    · rw [if_pos h, if_pos (by rw [h, Finset.sdiff_self])]
    · rw [if_neg h, if_neg (fun k => h (subset_antisymm hyz (sdiff_eq_empty_iff_subset.mp k)))]
  · rw [if_neg (fun h' => hyz (by rw [h']))]
    apply sum_eq_zero
    intro A _
    rw [if_neg]
    rintro ⟨h1,h2⟩
    exact hyz (h1.trans h2)

/-- Moebius inversion: every set function is a sum of the up-set indicators. -/
theorem mob_inv (δ : Finset X → ℝ) (A : Finset X) :
    δ A = ∑ Y, if A ⊆ Y then mob δ Y else 0 := by
  have e (Y : Finset X) : (if A ⊆ Y then mob δ Y else 0) =
      ∑ B, (if A ⊆ Y ∧ Y ⊆ B then (-1:ℝ) ^ (B \ Y).card else 0) * δ B := by
    unfold mob
    by_cases h : A ⊆ Y
    · simp only [h, true_and, if_true, ite_mul, zero_mul]
    · simp only [h, false_and, if_false, zero_mul, sum_const_zero]
  simp_rw [e]
  rw [sum_comm]
  simp_rw [← sum_mul, alt_high, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]

theorem sub_sum_zero (F : Finset X → ℝ) (h : F ∅ = 0) :
    ∑ A : {A : Finset X // A.Nonempty}, F A.1 = ∑ A, F A := by
  rw [sum_sub (fun A : Finset X => A.Nonempty) F]
  apply sum_congr rfl
  intro A _
  split_ifs with hA
  · rfl
  · rw [not_nonempty_iff_eq_empty.mp hA, h]

theorem bilinear (V m : Finset X → ℝ) :
    ∑ A, ∑ B, V A * V B * (∑ Z, if A ∪ B ⊆ Z then m Z else 0) =
      ∑ Z, m Z * ((∑ A, if A ⊆ Z then V A else 0) * (∑ B, if B ⊆ Z then V B else 0)) := by
  have t (A B Z : Finset X) : V A * V B * (if A ∪ B ⊆ Z then m Z else 0) =
      m Z * ((if A ⊆ Z then V A else 0) * (if B ⊆ Z then V B else 0)) := by
    have hu : (A ∪ B ⊆ Z) ↔ (A ⊆ Z ∧ B ⊆ Z) := union_subset_iff
    by_cases ha : A ⊆ Z <;> by_cases hb : B ⊆ Z
    · rw [if_pos (hu.mpr ⟨ha,hb⟩), if_pos ha, if_pos hb]
      ring
    · rw [if_neg (fun k => hb (hu.mp k).2), if_neg hb]
      ring
    · rw [if_neg (fun k => ha (hu.mp k).1), if_neg ha]
      ring
    · rw [if_neg (fun k => ha (hu.mp k).1), if_neg ha]
      ring
  calc _ = ∑ A, ∑ B, ∑ Z, m Z * ((if A ⊆ Z then V A else 0) * (if B ⊆ Z then V B else 0)) := by
        simp only [mul_sum, t]
    _ = ∑ Z, ∑ A, ∑ B, m Z * ((if A ⊆ Z then V A else 0) * (if B ⊆ Z then V B else 0)) :=
        (sum_congr rfl fun A _ => sum_comm).trans sum_comm
    _ = _ := by
        apply sum_congr rfl
        intro Z _
        rw [sum_mul_sum, mul_sum]
        simp only [mul_sum]

theorem mob_nonpos {δ : Finset X → ℝ} (hδ : NegType δ) {Y : Finset X} (hY : Y.Nonempty)
    (hu : Y ≠ univ) : mob δ Y ≤ 0 := by
  let V : Finset X → ℝ := fun A => if Y ⊆ A then (-1:ℝ) ^ (A \ Y).card else 0
  have V0 : V ∅ = 0 := if_neg (fun h => hY.ne_empty (subset_empty.mp h))
  have hz (Z : Finset X) : (∑ A, if A ⊆ Z then V A else 0) = if Y = Z then 1 else 0 := by
    rw [← alt_low Y Z]
    apply sum_congr rfl
    intro A _
    by_cases h1 : Y ⊆ A <;> by_cases h2 : A ⊆ Z <;> simp [V, h1, h2]
  have hsum : ∑ A : {A : Finset X // A.Nonempty}, V A.1 = 0 := by
    rw [sub_sum_zero V V0]
    have h := hz univ
    simp only [subset_univ, if_true] at h
    rw [h, if_neg hu]
  have key := hδ (fun A => V A.1) hsum
  have inner (A : Finset X) : ∑ B : {A : Finset X // A.Nonempty}, V A * V B.1 * δ (A ∪ B.1) =
      ∑ B, V A * V B * δ (A ∪ B) :=
    sub_sum_zero (fun B => V A * V B * δ (A ∪ B)) (by simp [V0])
  simp only [inner] at key
  rw [sub_sum_zero (fun A => ∑ B, V A * V B * δ (A ∪ B)) (by simp [V0])] at key
  simp_rw [mob_inv δ (_ ∪ _)] at key
  rw [bilinear] at key
  simp_rw [hz, ite_mul, one_mul, zero_mul, mul_ite, mul_one, mul_zero, sum_ite_eq,
    mem_univ, if_true] at key
  exact key

/-- A set function of negative type vanishing on singletons is a pullback of `δ_neg`. -/
theorem represent {δ : Finset X → ℝ} (hn : NegType δ) (h1 : ∀ x, δ {x} = 0) :
    ∃ (k : ℕ) (a : X → Fin k → ℝ), ∀ A : Finset X, A.Nonempty → δ A = pullNeg a A := by
  rcases isEmpty_or_nonempty X with hX | hX
  · exact ⟨0, fun _ _ => 0, fun A hA => isEmptyElim hA.choose⟩
  let K := {Y : Finset X // Y.Nonempty ∧ Y ≠ univ}
  let e := Fintype.equivFin K
  let b : Finset X → ℝ := fun Y => -mob δ Y
  have hb (Y : K) : 0 ≤ b Y.1 := neg_nonneg.mpr (mob_nonpos hn Y.2.1 Y.2.2)
  let a : X → Fin (Fintype.card K) → ℝ :=
    fun x j => if x ∈ (e.symm j).1 then 0 else b (e.symm j).1
  refine ⟨_, a, fun A hA => ?_⟩
  have hne : (univ : Finset X) ≠ ∅ := univ_nonempty.ne_empty
  have split (F : Finset X → ℝ) (h0 : F ∅ = 0) :
      ∑ Z, F Z = F univ + ∑ Y : K, F Y.1 := by
    rw [sum_sub (fun Y : Finset X => Y.Nonempty ∧ Y ≠ univ) F]
    have pt (Z : Finset X) : F Z = (if Z = univ then F Z else 0) +
        (if Z.Nonempty ∧ Z ≠ univ then F Z else 0) := by
      by_cases hz : Z = univ
      · rw [if_pos hz, if_neg (fun k => k.2 hz), add_zero]
      · rw [if_neg hz, zero_add]
        by_cases hz' : Z.Nonempty
        · rw [if_pos ⟨hz',hz⟩]
        · rw [if_neg (fun k => hz' k.1), not_nonempty_iff_eq_empty.mp hz', h0]
    conv_lhs => rw [sum_congr rfl fun Z _ => pt Z]
    rw [sum_add_distrib, sum_ite_eq', if_pos (mem_univ _)]
    exact congrArg _ (sum_congr rfl fun Z _ => by split_ifs <;> rfl)
  have sing (x : X) : ∑ Y : K, (if x ∈ Y.1 then b Y.1 else 0) = mob δ univ := by
    have h := mob_inv δ {x}
    rw [h1 x, split _ (if_neg (fun k => not_mem_empty x (singleton_subset_iff.mp k))),
      if_pos (subset_univ _)] at h
    simp only [singleton_subset_iff] at h
    have e2 : ∑ Y : K, (if x ∈ Y.1 then b Y.1 else 0) =
        -∑ Y : K, (if x ∈ Y.1 then mob δ Y.1 else 0) := by
      rw [← sum_neg_distrib]
      apply sum_congr rfl
      intro Y _
      split_ifs <;> simp [b]
    linarith only [h,e2]
  have row (x : X) : ∑ j, a x j = (∑ Y : K, b Y.1) - mob δ univ := by
    have e1 : ∑ j, a x j = ∑ Y : K, (if x ∈ Y.1 then 0 else b Y.1) :=
      Equiv.sum_comp e.symm (fun Y : K => if x ∈ Y.1 then 0 else b Y.1)
    have e2 : ∑ Y : K, (if x ∈ Y.1 then 0 else b Y.1) =
        (∑ Y : K, b Y.1) - ∑ Y : K, (if x ∈ Y.1 then b Y.1 else 0) := by
      rw [← sum_sub_distrib]
      apply sum_congr rfl
      intro Y _
      split_ifs <;> ring
    rw [e1, e2, sing]
  have col (Y : K) : A.sup' hA (fun x => if x ∈ Y.1 then 0 else b Y.1) =
      if A ⊆ Y.1 then 0 else b Y.1 := by
    by_cases hs : A ⊆ Y.1
    · rw [if_pos hs]
      apply le_antisymm
      · exact sup'_le _ _ fun x hx => by rw [if_pos (hs hx)]
      · obtain ⟨x,hx⟩ := hA
        exact le_trans (by rw [if_pos (hs hx)]) (le_sup' (fun x => if x ∈ Y.1 then 0 else b Y.1) hx)
    · rw [if_neg hs]
      obtain ⟨x,hx,hy⟩ := not_subset.mp hs
      apply le_antisymm
      · apply sup'_le
        intro z _
        split_ifs
        · exact hb Y
        · exact le_rfl
      · exact le_trans (by rw [if_neg hy]) (le_sup' (fun x => if x ∈ Y.1 then 0 else b Y.1) hx)
  have top : ∑ j, A.sup' hA (fun x => a x j) = ∑ Y : K, (if A ⊆ Y.1 then 0 else b Y.1) := by
    rw [← sum_congr rfl fun Y _ => col Y]
    exact Equiv.sum_comp e.symm (fun Y : K => A.sup' hA (fun x => if x ∈ Y.1 then 0 else b Y.1))
  have bottom : A.inf' hA (fun x => ∑ j, a x j) = (∑ Y : K, b Y.1) - mob δ univ := by
    simp only [row, inf'_const]
  have dA := mob_inv δ A
  rw [split _ (if_neg (fun k => hA.ne_empty (subset_empty.mp k))), if_pos (subset_univ _)] at dA
  rw [pullNeg, dif_pos hA, top, bottom, dA]
  have e3 : ∑ Y : K, (if A ⊆ Y.1 then 0 else b Y.1) =
      (∑ Y : K, b Y.1) + ∑ Y : K, (if A ⊆ Y.1 then mob δ Y.1 else 0) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro Y _
    split_ifs <;> simp [b]
  rw [e3]
  ring

/-- Wu, Bryant and Tupper, Theorem 7 with Lemma 6: the finite diversities of negative type are
exactly the restrictions of `δ_neg` to finite subsets of some `ℝ^k`, up to isometry. -/
theorem classification (δ : Finset X → ℝ) :
    (IsDiversity δ ∧ NegType δ) ↔
      ∃ (k : ℕ) (a : X → Fin k → ℝ), Function.Injective a ∧
        ∀ A : Finset X, δ A = deltaNeg (A.image a) := by
  constructor
  · rintro ⟨hd,hn⟩
    have h1 (x : X) : δ {x} = 0 := (hd.eq_zero {x}).mpr (by simp)
    obtain ⟨k,a,ha⟩ := represent hn h1
    have hall (A : Finset X) : δ A = deltaNeg (A.image a) := by
      rw [pull_eq]
      by_cases h : A.Nonempty
      · exact ha A h
      · rw [not_nonempty_iff_eq_empty.mp h, pullNeg, dif_neg (by simp)]
        exact (hd.eq_zero ∅).mpr (by simp)
    refine ⟨k,a,fun x y hxy => ?_,hall⟩
    have hz : δ {x,y} = 0 := by
      rw [hall, image_insert, image_singleton, hxy, insert_eq_of_mem (mem_singleton_self _),
        ← image_singleton, ← hall]
      exact h1 y
    have hc := (hd.eq_zero {x,y}).mp hz
    by_contra hn
    rw [card_pair hn] at hc
    omega
  · rintro ⟨k,a,ha,hall⟩
    have e : δ = pullNeg a := funext fun A => (hall A).trans (pull_eq a A)
    rw [e]
    exact ⟨pull_diversity ha, pull_negType a⟩

end Mobius

/-! ### Subproblem costs -/
section Sub
open Budget VCC.Realization

theorem pull_two {k : ℕ} (a : X → Fin k → ℝ) (x y : X) :
    pullNeg a {x,y} = 0 ↔ a x = a y := by
  constructor
  · intro h
    have p := pull_pair a (mem_insert_self x {y}) (mem_insert_of_mem (mem_singleton_self y))
    rw [h, mul_zero] at p
    funext j
    have q : |a x j - a y j| ≤ ∑ i, |a x i - a y i| :=
      single_le_sum (f := fun i => |a x i - a y i|) (fun i _ => abs_nonneg _) (mem_univ j)
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (by linarith only [p,q]))
  · intro h
    rw [← pull_eq, image_insert, image_singleton, h, insert_eq_of_mem (mem_singleton_self _),
      ← image_singleton, pull_eq, pull_singleton]

theorem pull_univ {G : Type*} {k : ℕ} (a : G → Fin k → ℝ) {S : Finset G} (h : S.Nonempty) :
    pullNeg (fun g : S => a g.1) univ = pullNeg a S := by
  haveI := h.to_subtype
  have hu : (univ : Finset S).Nonempty := univ_nonempty
  rw [pullNeg, pullNeg, dif_pos hu, dif_pos h]
  have sp (f : G → ℝ) : (univ : Finset S).sup' hu (fun g => f g.1) = S.sup' h f :=
    le_antisymm (sup'_le _ _ fun g _ => le_sup' f g.2)
      (sup'_le _ _ fun x hx => le_sup' (fun g : S => f g.1) (mem_univ ⟨x,hx⟩))
  have ip (f : G → ℝ) : (univ : Finset S).inf' hu (fun g => f g.1) = S.inf' h f :=
    le_antisymm (le_inf' _ _ fun x hx => inf'_le (fun g : S => f g.1) (mem_univ ⟨x,hx⟩))
      (le_inf' _ _ fun g _ => inf'_le f g.2)
  rw [ip (fun x => ∑ j, a x j)]
  congr 1
  exact sum_congr rfl fun j _ => sp (fun x => a x j)

/-- The first `n+1` slope increments of a row: the paper's vector in `ℝ^k`, `k = n+1`. -/
def incr {G : Type*} (s : G → ℕ → ℝ) (n : ℕ) (g : G) (j : Fin (n+1)) : ℝ := jump (s g) n j

theorem cost_pull {G : Type*} [Fintype G] [Nonempty G] (s : G → ℕ → ℝ) (n : ℕ) :
    cost s n = pullNeg (incr s n) univ := by
  rw [jumps_sum, sum_range_succ, pull_sup _ univ_nonempty]
  congr 1
  · rw [sum_range]
    rfl
  · congr 1
    funext g
    have z := jump_zero (s g) n
    rw [sum_range_succ, sum_range] at z
    simp only [incr]
    linarith only [z]

/-- `h(S)`: the cost of the rows in `S`. By Theorem `thm:main` (formalized as
`Budget.plane_iff` and `Budget.universal_lower`) it is the least label half range of an exact
sample realizing these rows; see `subCost_least`. -/
def subCost {G : Type*} (t : ℕ → ℝ) (w : G → ℕ → ℝ) (n : ℕ) (S : Finset G) : ℝ :=
  if h : S.Nonempty then
    haveI : Nonempty S := h.to_subtype
    cost (fun g : S => slopes t w g.1) n
  else 0

theorem sub_pull {G : Type*} (t : ℕ → ℝ) (w : G → ℕ → ℝ) (n : ℕ) (S : Finset G) :
    subCost t w n S = pullNeg (incr (slopes t w) n) S := by
  by_cases h : S.Nonempty
  · haveI := h.to_subtype
    rw [subCost, dif_pos h, cost_pull, ← pull_univ _ h]
    rfl
  · rw [subCost, dif_neg h, pullNeg, dif_neg h]

/-- Theorem `thm:div`, first sentence, forward half: for a fixed grid every family of
subproblem costs is a pullback of `δ_neg` by a map into `ℝ^k` (here `k = n+1`). -/
theorem subcost_pullback {G : Type*} (t : ℕ → ℝ) (w : G → ℕ → ℝ) (n : ℕ) :
    ∃ a : G → Fin (n+1) → ℝ, (∀ S, subCost t w n S = deltaNeg (S.image a)) ∧
      ∀ g g', subCost t w n {g,g'} = 0 ↔ a g = a g' :=
  ⟨incr (slopes t w) n, fun S => by rw [sub_pull, pull_eq],
    fun g g' => by rw [sub_pull, pull_two]⟩

/-- Theorem `thm:div`, first sentence, converse half: on any strict grid every pullback of
`δ_neg` by a map into `ℝ^(n+1)` is the family of subproblem costs of one table. -/
theorem pullback_subcost {G : Type*} {n : ℕ} (t : ℕ → ℝ) (ht : ∀ i ≤ n, t i < t (i+1))
    (a : G → Fin (n+1) → ℝ) :
    ∃ w : G → ℕ → ℝ, ∀ S, subCost t w n S = deltaNeg (S.image a) := by
  let A : G → ℕ → ℝ := fun g j =>
    if h : j < n+1 then a g ⟨j,h⟩ else if j = n+1 then -∑ i, a g i else 0
  have ha (g : G) : Representation.total A n g = 0 := by
    unfold Representation.total
    rw [sum_range_succ, sum_range]
    simp only [A, Fin.is_lt, dif_pos, lt_irrefl, dif_neg, not_false_eq_true, if_true]
    simp
  refine ⟨Representation.table t A, fun S => ?_⟩
  rw [sub_pull, pull_eq]
  congr 2
  funext g j
  have r := Representation.recover t ht A ha g j (by omega)
  simp only [incr]
  rw [r]
  simp [A]

theorem pad_pull {k : ℕ} (a : X → Fin k → ℝ) :
    pullNeg (fun x => (Fin.snoc (a x) 0 : Fin (k+1) → ℝ)) = pullNeg a := by
  funext A
  by_cases h : A.Nonempty
  · rw [pullNeg, pullNeg, dif_pos h, dif_pos h]
    simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, sup'_const, add_zero]
  · rw [pullNeg, pullNeg, dif_neg h, dif_neg h]

/-- Theorem `thm:div`, second sentence. After identifying queries of zero pair cost, the
subproblem costs of any table form a finite diversity of negative type. -/
theorem subcosts_are_diversities {G : Type*} [Fintype G] (t : ℕ → ℝ) (w : G → ℕ → ℝ) (n : ℕ) :
    ∃ (Y : Type) (_ : Fintype Y) (π : G → Y) (δ : Finset Y → ℝ),
      Function.Surjective π ∧ IsDiversity δ ∧ NegType δ ∧
      (∀ g g', π g = π g' ↔ subCost t w n {g,g'} = 0) ∧
      ∀ S, subCost t w n S = δ (S.image π) := by
  obtain ⟨a,ha,hp⟩ := subcost_pullback t w n
  let F := univ.image a
  have hF (g : G) : a g ∈ F := mem_image_of_mem a (mem_univ g)
  have hδ : IsDiversity (fun T : Finset F => deltaNeg (T.image Subtype.val)) ∧
      NegType (fun T : Finset F => deltaNeg (T.image Subtype.val)) :=
    (classification _).mpr ⟨n+1, Subtype.val, Subtype.val_injective, fun _ => rfl⟩
  refine ⟨F, inferInstance, fun g => ⟨a g, hF g⟩, _, ?_, hδ.1, hδ.2, ?_, ?_⟩
  · rintro ⟨v,hv⟩
    obtain ⟨g,_,rfl⟩ := mem_image.mp hv
    exact ⟨g,rfl⟩
  · intro g g'
    rw [hp]
    exact ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩
  · intro S
    rw [ha]
    congr 1
    ext v
    simp only [mem_image, Subtype.exists, Subtype.mk.injEq, exists_and_right, exists_eq_right]
    constructor
    · rintro ⟨g,hg,rfl⟩
      exact ⟨hF g, g, hg, rfl⟩
    · rintro ⟨_, g, hg, rfl⟩
      exact ⟨g,hg,rfl⟩

/-- Theorem `thm:div`, second sentence, converse: every finite diversity of negative type is
the family of subproblem costs of one table, on any strict grid of a suitable size. -/
theorem diversities_are_subcosts [Fintype X] (δ : Finset X → ℝ) (hd : IsDiversity δ)
    (hn : NegType δ) :
    ∃ n : ℕ, ∀ t : ℕ → ℝ, (∀ i ≤ n, t i < t (i+1)) →
      ∃ w : X → ℕ → ℝ, ∀ S, subCost t w n S = δ S := by
  obtain ⟨k,a,_,hall⟩ := (classification δ).mp ⟨hd,hn⟩
  refine ⟨k, fun t ht => ?_⟩
  obtain ⟨w,hw⟩ := pullback_subcost t ht (fun x => (Fin.snoc (a x) 0 : Fin (k+1) → ℝ))
  refine ⟨w, fun S => ?_⟩
  rw [hw, hall, pull_eq, pull_eq, pad_pull]

/-- `h(S)` is the minimum label half range over finite exact samples in metric spaces
realizing the rows of `S`, listed by `f` (repetitions allowed), and a planar sample attains it.
This is Theorem `thm:main` (2)-(3) applied to each subproblem. -/
theorem subCost_least {G : Type*} {m n : ℕ} {t : ℕ → ℝ} (ht : ∀ i ≤ n, t i < t (i+1))
    (hp : ∀ i ≤ n+1, 0 < t i ∧ t i ≤ 1) (w : G → ℕ → ℝ) (f : Fin (m+1) → G) :
    IsLeast {H : ℝ | ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (Z : Type)
        (_ : PseudoMetricSpace Z) (x : I → Z) (y : I → ℝ) (q : Fin (m+1) → Z),
        (∀ a b, y b - y a ≤ 2 * H) ∧ (∀ i ≤ n+1, ∃ F, (exactData x y (t i)).Fits F) ∧
        Matches x y q t (w ∘ f) n}
      (subCost t w n (univ.image f)) := by
  have e : cost (slopes t (w ∘ f)) n = subCost t w n (univ.image f) := by
    rw [cost_pull, sub_pull, ← pull_eq, ← pull_eq, image_image]
    rfl
  constructor
  · obtain ⟨x,q,hx,_,hf,hm⟩ := (plane_iff ht hp).mp e.le
    refine ⟨Index m n, inferInstance, inferInstance, Plane, inferInstance, x, fun i => x i 0, q,
      fun a b => ?_, fun i hi => ⟨_, hf i hi⟩, hm⟩
    linarith only [(abs_le.mp (hx a)).1, (abs_le.mp (hx b)).2]
  · rintro H ⟨I,_,_,Z,_,x,y,q,hy,_,hm⟩
    rw [← e]
    exact universal_lower ht (fun i hi => (hp i hi).1) x y q hy hm

end Sub

end
end VCC.Appx
