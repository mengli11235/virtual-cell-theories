import Incidence
import Realization

/-! Integer coordinates giving the same two distance levels for sets of size 1, 2 or 3. -/
namespace IntegerSites
noncomputable section
open Finset
abbrev Space (I : Type*) := EuclideanSpace ℝ ((I × Bool) ⊕ Bool)
variable {I G : Type*} [Fintype I] [DecidableEq I]

def site (i : I) : Space I :=
  (EuclideanSpace.equiv _ ℝ).symm
    (Sum.elim (fun p : I × Bool => if p.1 = i then 6 else 0) (fun _ => 0))

def tail (n : ℕ) (b : Bool) : ℝ :=
  if n=1 then (if b then 8 else 5)
  else if n=2 then (if b then 9 else 0)
  else (if b then 8 else 3)

def query (e : Finset I) : Space I :=
  (EuclideanSpace.equiv _ ℝ).symm
    (Sum.elim (fun p : I × Bool => if p.1 ∈ e then 2 else 0) (tail e.card))

theorem height {n : ℕ} (h : 1 ≤ n ∧ n ≤ 3) :
    (tail n true)^2 + (tail n false)^2 = 97 - 8 * (n:ℝ) := by
  have hn : n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases hn with rfl|rfl|rfl <;> norm_num [tail]

theorem separated (i j : I) (h : i ≠ j) : dist (site i) (site j) = 12 := by
  rw [EuclideanSpace.dist_eq,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool]
  have aux (a : I) : (∑ b : Bool, dist (site i (.inl (a,b))) (site j (.inl (a,b))) ^ 2) =
      (if a = i then (72:ℝ) else 0) + (if a = j then 72 else 0) := by
    rw [Fintype.sum_bool]
    simp only [Real.dist_eq]
    change |(if a=i then (6:ℝ) else 0)-(if a=j then 6 else 0)|^2 +
      |(if a=i then (6:ℝ) else 0)-(if a=j then 6 else 0)|^2 = _
    by_cases ha : a = i
    · subst a
      norm_num [h]
    · by_cases hb : a = j <;> norm_num [ha,hb,Ne.symm h]
  simp_rw [aux]
  rw [sum_add_distrib]
  change Real.sqrt (_ + (dist (0:ℝ) 0 ^ 2 + dist (0:ℝ) 0 ^ 2)) = 12
  norm_num
  exact (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).2 (by norm_num)

theorem incidence (i : I) (e : Finset I) (he : 1 ≤ e.card ∧ e.card ≤ 3) :
    dist (site i) (query e) = if i ∈ e then 11 else 13 := by
  rw [EuclideanSpace.dist_eq,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool]
  have aux (a : I) : (∑ b : Bool, dist (site i (.inl (a,b))) (query e (.inl (a,b))) ^ 2) =
      (if a = i then (if i ∈ e then (24:ℝ) else 72) else 0) + (if a ∈ e then 8 else 0) := by
    simp only [Fintype.sum_bool,Real.dist_eq]
    change |(if a=i then (6:ℝ) else 0)-(if a∈e then 2 else 0)|^2 +
      |(if a=i then (6:ℝ) else 0)-(if a∈e then 2 else 0)|^2 = _
    by_cases ha : a = i
    · subst a
      by_cases hi : i ∈ e <;> norm_num [hi]
    · by_cases hb : a ∈ e <;> norm_num [ha,hb]
  simp_rw [aux]
  rw [sum_add_distrib,sum_ite_mem _ e (fun _ => (8:ℝ))]
  change Real.sqrt (_ + (dist (0:ℝ) (tail e.card true) ^ 2 +
    dist (0:ℝ) (tail e.card false) ^ 2)) = _
  simp only [Real.dist_eq,zero_sub,sq_abs,neg_sq,height he,univ_inter,sum_const,nsmul_eq_mul,
    sum_ite_eq',mem_univ,if_true]
  by_cases h : i ∈ e
  · rw [if_pos h,if_pos h,show 24 + (e.card:ℝ)*8+(97-8*e.card) = (11:ℝ)^2 by ring,
        Real.sqrt_sq (by norm_num)]
  · rw [if_neg h,if_neg h,show 72 + (e.card:ℝ)*8+(97-8*e.card) = (13:ℝ)^2 by ring,
        Real.sqrt_sq (by norm_num)]

def model (e : G → Finset I) (h : ∀ g, 1 ≤ (e g).card ∧ (e g).card ≤ 3) :
    DesignRisk.Layout (Space I) I G where
  x := site
  q g := query (e g)
  e := e
  inhabited g := card_pos.mp (h g).1
  inside g i hi := (incidence i _ (h g)).trans (if_pos hi)
  outside g i hi := by rw [incidence i _ (h g),if_neg hi]
  apart i j hij := by rw [separated i j hij]; norm_num

end
end IntegerSites
