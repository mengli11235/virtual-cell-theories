import Margin
import DimensionOne
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# How many observations are necessary?

`prop:pieces`: for `N` exact observations and two queries the sign of the radius gap
`r_L(q₁) - r_L(q₂)` changes strictly at most `2N - 2` times along any increasing sequence of
positive bounds `L`. Hence `k` reversals need `N ≥ 1 + ⌈k/2⌉`, while `4k` planar records
suffice at the optimum of `thm:margin` (`margin_attained`, `index_card`).

`prop:line`: on the real line at most two strict reversals occur over positive compatible
bounds, and two are attained.

The proof of `prop:pieces` follows the paper. With `t = 1/L`, the normalized profile of a query
is `(min_i (d_i + y_i t) + min_i (d_i - y_i t)) / 2`. Between two consecutive zeros of the
normalized gap, some of the four lower envelopes must change its active line, and the slope
of the active line of an envelope strictly decreases at every such change. Only lines with
labels on one side of the labels of the nearest observations can be active for `t > 0`.
-/
namespace VCC.Free
noncomputable section
open Finset Budget VCC Set

/-! ### Lower envelopes of finitely many lines -/

section Lines
variable {I : Type*} [Fintype I] [Nonempty I]

/-- The lower envelope `t ↦ min_i (c i + m i t)`. -/
def lmin (c m : I → ℝ) (t : ℝ) : ℝ := Finset.univ.inf' univ_nonempty (fun i => c i + m i * t)

/-- Line `i` is active at `t`. -/
def Act (c m : I → ℝ) (t : ℝ) (i : I) : Prop := c i + m i * t = lmin c m t

theorem lmin_le (c m : I → ℝ) (t : ℝ) (i : I) : lmin c m t ≤ c i + m i * t :=
  inf'_le (fun i => c i + m i * t) (Finset.mem_univ i)

theorem exists_act (c m : I → ℝ) (t : ℝ) : ∃ i, Act c m t i := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' univ_nonempty (fun i => c i + m i * t)
  exact ⟨i, hi.symm⟩

theorem lmin_continuous (c m : I → ℝ) : Continuous (lmin c m) :=
  Continuous.finset_inf'_apply _ fun _ _ => continuous_const.add (continuous_const.mul continuous_id)

omit [Fintype I] [Nonempty I] in
theorem affine_between {a b p p' s : ℝ} (h1 : 0 ≤ a + b * p) (h2 : 0 ≤ a + b * p')
    (hs : p ≤ s) (hs' : s ≤ p') : 0 ≤ a + b * s := by
  rcases le_total 0 b with hb | hb
  · nlinarith
  · nlinarith

/-- A line active at both ends of an interval is the envelope on the whole interval. -/
theorem act_affine {c m : I → ℝ} {p p' s : ℝ} {i : I} (hi : Act c m p i) (hi' : Act c m p' i)
    (hs : p ≤ s) (hs' : s ≤ p') : lmin c m s = c i + m i * s := by
  apply le_antisymm (lmin_le c m s i)
  apply le_inf'
  intro j _
  have h1 : c i + m i * p ≤ c j + m j * p := by rw [hi]; exact lmin_le c m p j
  have h2 : c i + m i * p' ≤ c j + m j * p' := by rw [hi']; exact lmin_le c m p' j
  have := affine_between (a := c j - c i) (b := m j - m i) (by linarith only [h1])
    (by linarith only [h2]) hs hs'
  linarith only [this]

/-- Active slopes do not increase, and equal active slopes belong to the same line. -/
theorem act_slope {c m : I → ℝ} {p p' : ℝ} (hpp : p < p') {i j : I} (hi : Act c m p i)
    (hj : Act c m p' j) : m j ≤ m i ∧ (m j = m i → Act c m p' i) := by
  have h1 : c i + m i * p ≤ c j + m j * p := by rw [hi]; exact lmin_le c m p j
  have h2 : c j + m j * p' ≤ c i + m i * p' := by rw [hj]; exact lmin_le c m p' i
  constructor
  · by_contra h
    push_neg at h
    nlinarith [mul_pos (sub_pos.mpr h) (sub_pos.mpr hpp)]
  · intro he
    unfold Act
    rw [← hj, he]
    rw [he] at h1 h2
    linarith only [h1, h2]

omit [Fintype I] [Nonempty I] in
theorem strict_of_succ {p : ℕ → ℝ} {r : ℕ} (hp : ∀ j < r, p j < p (j+1)) {i j : ℕ}
    (hij : i < j) (hj : j ≤ r) : p i < p j := by
  induction j, hij using Nat.le_induction with
  | base => exact hp i (by omega)
  | succ j hj' ih => exact (ih (by omega)).trans (hp j (by omega))

omit [Fintype I] [Nonempty I] in
theorem mono_of_succ {p : ℕ → ℝ} {r : ℕ} (hp : ∀ j < r, p j < p (j+1)) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ r) : p i ≤ p j := by
  rcases hij.lt_or_eq with h | h
  · exact (strict_of_succ hp h hj).le
  · rw [h]

open Classical in
/-- The intervals of an increasing sequence across which no line stays active. -/
def switches (c m : I → ℝ) (p : ℕ → ℝ) (r : ℕ) : Finset ℕ :=
  (range r).filter (fun j => ∀ i, ¬ (Act c m (p j) i ∧ Act c m (p (j+1)) i))

/-- A lower envelope switches at most `|S| - 1` times along an increasing sequence when every
active slope lies in `S`. -/
theorem switches_card (c m : I → ℝ) (p : ℕ → ℝ) (r : ℕ) (hp : ∀ j < r, p j < p (j+1))
    (S : Finset ℝ) (hS : ∀ j ≤ r, ∀ i, Act c m (p j) i → m i ∈ S) :
    (switches c m p r).card + 1 ≤ S.card := by
  classical
  choose a ha using fun j => exists_act c m (p j)
  let σ := fun j => m (a j)
  have hnot : r ∉ switches c m p r := by simp [switches]
  have hcard : (insert r (switches c m p r)).card = (switches c m p r).card + 1 :=
    card_insert_of_not_mem hnot
  have anti {j j' : ℕ} (hjj : j ≤ j') (hj' : j' ≤ r) : σ j' ≤ σ j := by
    rcases hjj.lt_or_eq with h | h
    · exact (act_slope (strict_of_succ hp h hj') (ha j) (ha j')).1
    · rw [h]
  have drop' {j : ℕ} (hj : j ∈ switches c m p r) : σ (j+1) < σ j := by
    simp only [switches, Finset.mem_filter, Finset.mem_range] at hj
    obtain ⟨hjr, hno⟩ := hj
    obtain ⟨hle, heq⟩ := act_slope (hp j hjr) (ha j) (ha (j+1))
    rcases hle.lt_or_eq with h | h
    · exact h
    · exact False.elim (hno (a j) ⟨ha j, heq h⟩)
  rw [← hcard]
  apply card_le_card_of_injOn σ
  · intro j hj
    have hjr : j ≤ r := by
      rcases Finset.mem_insert.mp hj with h | h
      · omega
      · simp only [switches, Finset.mem_filter, Finset.mem_range] at h
        omega
    exact hS j hjr (a j) (ha j)
  · intro j hj j' hj' he
    have bound {l : ℕ} (hl : l ∈ insert r (switches c m p r)) : l ≤ r := by
      rcases Finset.mem_insert.mp hl with h | h
      · omega
      · simp only [switches, Finset.mem_filter, Finset.mem_range] at h
        omega
    have mem {l l' : ℕ} (hl : l ∈ insert r (switches c m p r)) (hl' : l' ≤ r) (hlt : l < l') :
        l ∈ switches c m p r := by
      rcases Finset.mem_insert.mp hl with h | h
      · omega
      · exact h
    rcases lt_trichotomy j j' with h | h | h
    · have := (anti (by omega : j+1 ≤ j') (bound hj')).trans_lt (drop' (mem hj (bound hj') h))
      exact absurd he this.ne'
    · exact h
    · have := (anti (by omega : j'+1 ≤ j) (bound hj)).trans_lt (drop' (mem hj' (bound hj) h))
      exact absurd he this.ne
end Lines

/-! ### The normalized gap of two queries -/

section Gap
variable {I : Type*} [Fintype I] [Nonempty I]

/-- The normalized profile `t r_{1/t}(q)` in terms of distances `d` and labels `y`. -/
def prof (d y : I → ℝ) (t : ℝ) : ℝ := (lmin d y t + lmin d (fun i => -y i) t) / 2

/-- The normalized gap of two queries. -/
def gapf (d₁ d₂ y : I → ℝ) (t : ℝ) : ℝ := prof d₁ y t - prof d₂ y t

theorem gapf_continuous (d₁ d₂ y : I → ℝ) : Continuous (gapf d₁ d₂ y) := by
  unfold gapf prof
  have := lmin_continuous d₁ y
  have := lmin_continuous d₁ (fun i => -y i)
  have := lmin_continuous d₂ y
  have := lmin_continuous d₂ (fun i => -y i)
  fun_prop

/-- If all four envelopes keep a common active line on `[p, p']`, the gap is affine there. -/
theorem common_affine {d₁ d₂ y : I → ℝ} {p p' : ℝ}
    (h1 : ∃ i, Act d₁ y p i ∧ Act d₁ y p' i)
    (h2 : ∃ i, Act d₁ (fun i => -y i) p i ∧ Act d₁ (fun i => -y i) p' i)
    (h3 : ∃ i, Act d₂ y p i ∧ Act d₂ y p' i)
    (h4 : ∃ i, Act d₂ (fun i => -y i) p i ∧ Act d₂ (fun i => -y i) p' i) :
    ∃ α β : ℝ, ∀ s, p ≤ s → s ≤ p' → gapf d₁ d₂ y s = α + β * s := by
  obtain ⟨i1, a1, b1⟩ := h1
  obtain ⟨i2, a2, b2⟩ := h2
  obtain ⟨i3, a3, b3⟩ := h3
  obtain ⟨i4, a4, b4⟩ := h4
  refine ⟨(d₁ i1 + d₁ i2 - d₂ i3 - d₂ i4) / 2, (y i1 - y i2 - y i3 + y i4) / 2, ?_⟩
  intro s hs hs'
  unfold gapf prof
  rw [act_affine a1 b1 hs hs', act_affine a2 b2 hs hs', act_affine a3 b3 hs hs',
    act_affine a4 b4 hs hs']
  ring

/-- An affine function with two zeros vanishes between them. -/
theorem affine_zero {α β p p' s : ℝ} (hpp : p < p') (h0 : α + β * p = 0) (h1 : α + β * p' = 0) :
    α + β * s = 0 := by
  have hβ : β = 0 := by
    have : β * (p' - p) = 0 := by linarith only [h0, h1]
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · exact absurd h (sub_pos.mpr hpp).ne'
  subst hβ
  linarith only [h0]

/-- The index set of the nearest records. -/
def nearestSet (d : I → ℝ) : Finset I :=
  Finset.univ.filter (fun i => d i = Finset.univ.inf' univ_nonempty d)

theorem nearestSet_nonempty (d : I → ℝ) : (nearestSet d).Nonempty := by
  obtain ⟨i, _, hi⟩ := exists_mem_eq_inf' (univ_nonempty (α := I)) d
  exact ⟨i, by simp [nearestSet, hi]⟩

/-- Smallest and largest label among the nearest records. -/
def nearLo (d y : I → ℝ) : ℝ := (nearestSet d).inf' (nearestSet_nonempty d) y
def nearHi (d y : I → ℝ) : ℝ := (nearestSet d).sup' (nearestSet_nonempty d) y

theorem nearLo_le_nearHi (d y : I → ℝ) : nearLo d y ≤ nearHi d y := by
  obtain ⟨a, ha⟩ := nearestSet_nonempty d
  exact (inf'_le y ha).trans (le_sup' y ha)

theorem act_up {d y : I → ℝ} {t : ℝ} (ht : 0 < t) {i : I} (hi : Act d y t i) :
    y i ≤ nearLo d y := by
  apply le_inf'
  intro a ha
  have hda : d a = Finset.univ.inf' univ_nonempty d := (Finset.mem_filter.mp ha).2
  have hle : d a ≤ d i := hda ▸ inf'_le d (Finset.mem_univ i)
  have h := lmin_le d y t a
  rw [← hi] at h
  have : y i * t ≤ y a * t := by linarith only [h, hle]
  exact le_of_mul_le_mul_right this ht

theorem act_down {d y : I → ℝ} {t : ℝ} (ht : 0 < t) {i : I}
    (hi : Act d (fun i => -y i) t i) : nearHi d y ≤ y i := by
  apply sup'_le
  intro a ha
  have hda : d a = Finset.univ.inf' univ_nonempty d := (Finset.mem_filter.mp ha).2
  have hle : d a ≤ d i := hda ▸ inf'_le d (Finset.mem_univ i)
  have h := lmin_le d (fun i => -y i) t a
  rw [← hi] at h
  simp only at h
  have : y a * t ≤ y i * t := by linarith only [h, hle]
  exact le_of_mul_le_mul_right this ht

/-- Near `t = 0` only nearest records can be active. -/
theorem near_zero (d y : I → ℝ) : ∃ ε > 0, ∀ t, 0 < t → t < ε → ∀ i,
    (Act d y t i ∨ Act d (fun i => -y i) t i) → d i = Finset.univ.inf' univ_nonempty d := by
  classical
  set ρ := Finset.univ.inf' univ_nonempty d
  obtain ⟨a, _, ha⟩ := exists_mem_eq_inf' (univ_nonempty (α := I)) d
  let Y := ∑ i, |y i| + 1
  have hY : 0 < Y := by
    have := sum_nonneg (fun i (_ : i ∈ Finset.univ) => abs_nonneg (y i))
    show 0 < ∑ i, |y i| + 1
    linarith only [this]
  have hyY (i : I) : |y i| ≤ Y := by
    have := single_le_sum (f := fun i => |y i|) (fun i _ => abs_nonneg (y i)) (Finset.mem_univ i)
    simp only [Y]
    linarith only [this]
  let e := fun i => if ρ < d i then (d i - ρ) / (2 * Y) else 1
  have he (i : I) : 0 < e i := by
    simp only [e]
    split
    · exact div_pos (by linarith) (mul_pos two_pos hY)
    · exact one_pos
  refine ⟨Finset.univ.inf' univ_nonempty e, (lt_inf'_iff _).mpr fun i _ => he i, ?_⟩
  intro t ht hte i hi
  have hle : ρ ≤ d i := inf'_le d (Finset.mem_univ i)
  rcases eq_or_lt_of_le hle with heq | hlt
  · exact heq.symm
  exfalso
  have hti : t < (d i - ρ) / (2 * Y) := by
    have := hte.trans_le (inf'_le e (Finset.mem_univ i))
    simpa [e, hlt] using this
  have hb : 2 * Y * t < d i - ρ := by
    rw [lt_div_iff₀ (by positivity)] at hti
    linarith only [hti]
  have hya := abs_le.mp (hyY a)
  have hyi := abs_le.mp (hyY i)
  have hρa : ρ = d a := ha
  rcases hi with h | h
  · have h' := lmin_le d y t a
    rw [← h] at h'
    nlinarith only [h', hb, hya, hyi, ht, hρa]
  · have h' := lmin_le d (fun i => -y i) t a
    rw [← h] at h'
    simp only at h'
    nlinarith only [h', hb, hya, hyi, ht, hρa]

/-- The two active slope sets of a query together have at most `|V| + 1` elements, and at
most `|V|` if two nearest records carry different labels. -/
theorem slope_sets_card (d y : I → ℝ) :
    let V := Finset.univ.image y
    (V.filter (· ≤ nearLo d y)).card + ((V.filter (nearHi d y ≤ ·)).image (fun v => -v)).card
      ≤ V.card + 1 ∧
    (nearLo d y < nearHi d y →
      (V.filter (· ≤ nearLo d y)).card +
        ((V.filter (nearHi d y ≤ ·)).image (fun v => -v)).card ≤ V.card) := by
  intro V
  classical
  rw [Finset.card_image_of_injective _ neg_injective]
  have hu := card_union_add_card_inter (V.filter (· ≤ nearLo d y)) (V.filter (nearHi d y ≤ ·))
  have hU : (V.filter (· ≤ nearLo d y) ∪ V.filter (nearHi d y ≤ ·)).card ≤ V.card :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  have hI : (V.filter (· ≤ nearLo d y) ∩ V.filter (nearHi d y ≤ ·)).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    simp only [Finset.mem_inter, Finset.mem_filter] at ha hb
    have := nearLo_le_nearHi d y
    linarith only [ha.1.2, ha.2.2, hb.1.2, hb.2.2, this]
  refine ⟨by omega, fun hlt => ?_⟩
  have h0 : (V.filter (· ≤ nearLo d y) ∩ V.filter (nearHi d y ≤ ·)).card = 0 := by
    rw [card_eq_zero, Finset.eq_empty_iff_forall_not_mem]
    intro a ha
    simp only [Finset.mem_inter, Finset.mem_filter] at ha
    linarith only [ha.1.2, ha.2.2, hlt]
  omega

/-- Core of `prop:pieces` in the normalized variable `t`: along an increasing sequence of
positive points at which the normalized gap strictly alternates in sign, at most `2N - 2`
sign changes occur. -/
theorem pieces_core (d₁ d₂ y : I → ℝ) {k : ℕ} (u : ℕ → ℝ) (hu0 : 0 < u 0)
    (hu : ∀ j < k, u j < u (j+1))
    (halt : ∀ j < k, gapf d₁ d₂ y (u j) * gapf d₁ d₂ y (u (j+1)) < 0) :
    k + 2 ≤ 2 * Fintype.card I := by
  classical
  have hN := Fintype.card_pos (α := I)
  rcases Nat.eq_zero_or_pos k with hk | hk
  · omega
  set G := gapf d₁ d₂ y with hG
  have hupos (j : ℕ) (hj : j ≤ k) : 0 < u j :=
    hu0.trans_le (mono_of_succ hu (Nat.zero_le j) hj)
  -- a zero between any two consecutive points
  have hz : ∀ j, ∃ z, j < k → u j < z ∧ z < u (j+1) ∧ G z = 0 := by
    intro j
    by_cases hj : j < k
    · have hc : ContinuousOn G (Icc (u j) (u (j+1))) := (gapf_continuous d₁ d₂ y).continuousOn
      have hne0 : G (u j) ≠ 0 := fun h => by have := halt j hj; rw [h, zero_mul] at this; linarith
      have hne1 : G (u (j+1)) ≠ 0 := fun h => by
        have := halt j hj; rw [h, mul_zero] at this; linarith
      have hmem : (0:ℝ) ∈ G '' Icc (u j) (u (j+1)) := by
        rcases lt_or_gt_of_ne hne0 with h | h
        · have h' : 0 < G (u (j+1)) := by
            refine Classical.byContradiction fun hh => ?_
            push_neg at hh
            have := halt j hj
            nlinarith only [this, h, hh]
          exact intermediate_value_Icc (hu j hj).le hc ⟨h.le, h'.le⟩
        · have h' : G (u (j+1)) < 0 := by
            refine Classical.byContradiction fun hh => ?_
            push_neg at hh
            have := halt j hj
            nlinarith only [this, h, hh]
          exact intermediate_value_Icc' (hu j hj).le hc ⟨h'.le, h.le⟩
      obtain ⟨z, ⟨hz1, hz2⟩, hz⟩ := hmem
      refine ⟨z, fun _ => ⟨?_, ?_, hz⟩⟩
      · exact lt_of_le_of_ne hz1 (fun h => hne0 (h ▸ hz))
      · exact lt_of_le_of_ne hz2 (fun h => hne1 (h ▸ hz))
    · exact ⟨0, fun h => absurd h hj⟩
  choose z hz using hz
  have hnz (j : ℕ) (hj : j ≤ k) : G (u j) ≠ 0 := by
    intro h
    rcases Nat.lt_or_ge j k with hjk | hjk
    · have := halt j hjk
      rw [h, zero_mul] at this
      exact lt_irrefl _ this
    · have := halt (j-1) (by omega)
      rw [show j - 1 + 1 = j by omega, h, mul_zero] at this
      exact lt_irrefl _ this
  have zinc : ∀ j < k - 1, z j < z (j+1) := fun j hj =>
    (hz j (by omega)).2.1.trans (hz (j+1) (by omega)).1
  -- a zero-to-zero interval is never covered by four common lines
  have inner (j : ℕ) (hj : j + 1 < k) :
      ¬ ((∃ i, Act d₁ y (z j) i ∧ Act d₁ y (z (j+1)) i) ∧
        (∃ i, Act d₁ (fun i => -y i) (z j) i ∧ Act d₁ (fun i => -y i) (z (j+1)) i) ∧
        (∃ i, Act d₂ y (z j) i ∧ Act d₂ y (z (j+1)) i) ∧
        (∃ i, Act d₂ (fun i => -y i) (z j) i ∧ Act d₂ (fun i => -y i) (z (j+1)) i)) := by
    rintro ⟨h1, h2, h3, h4⟩
    obtain ⟨α, β, hab⟩ := common_affine h1 h2 h3 h4
    rw [← hG] at hab
    have hzj := hz j (by omega)
    have hzj' := hz (j+1) hj
    have e0 := hab (z j) le_rfl (zinc j (by omega)).le
    have e1 := hab (z (j+1)) (zinc j (by omega)).le le_rfl
    have eu := hab (u (j+1)) hzj.2.1.le hzj'.1.le
    rw [hzj.2.2] at e0
    rw [hzj'.2.2] at e1
    exact hnz (j+1) (by omega) (eu.trans (affine_zero (zinc j (by omega)) e0.symm e1.symm))
  -- slope sets
  let V := Finset.univ.image y
  let SA := fun d : I → ℝ => V.filter (· ≤ nearLo d y)
  let SB := fun d : I → ℝ => (V.filter (nearHi d y ≤ ·)).image (fun v => -v)
  have hV : V.card ≤ Fintype.card I := card_image_le
  have eligA (d : I → ℝ) (t : ℝ) (ht : 0 < t) (i : I) (hi : Act d y t i) : y i ∈ SA d :=
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem y (Finset.mem_univ i), act_up ht hi⟩
  have eligB (d : I → ℝ) (t : ℝ) (ht : 0 < t) (i : I) (hi : Act d (fun i => -y i) t i) :
      -y i ∈ SB d :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem y (Finset.mem_univ i), act_down ht hi⟩)
  -- counting along a positive increasing sequence on which every interval switches
  have count (p : ℕ → ℝ) (r : ℕ) (hp0 : 0 < p 0) (hp : ∀ j < r, p j < p (j+1))
      (hall : ∀ j < r, ¬ ((∃ i, Act d₁ y (p j) i ∧ Act d₁ y (p (j+1)) i) ∧
        (∃ i, Act d₁ (fun i => -y i) (p j) i ∧ Act d₁ (fun i => -y i) (p (j+1)) i) ∧
        (∃ i, Act d₂ y (p j) i ∧ Act d₂ y (p (j+1)) i) ∧
        (∃ i, Act d₂ (fun i => -y i) (p j) i ∧ Act d₂ (fun i => -y i) (p (j+1)) i))) :
      r + 4 ≤ (SA d₁).card + (SB d₁).card + (SA d₂).card + (SB d₂).card := by
    have hpos (j : ℕ) (hj : j ≤ r) : 0 < p j := hp0.trans_le (mono_of_succ hp (Nat.zero_le j) hj)
    have c1 := switches_card d₁ y p r hp (SA d₁) fun j hj i hi => eligA d₁ _ (hpos j hj) i hi
    have c2 := switches_card d₁ (fun i => -y i) p r hp (SB d₁)
      fun j hj i hi => eligB d₁ _ (hpos j hj) i hi
    have c3 := switches_card d₂ y p r hp (SA d₂) fun j hj i hi => eligA d₂ _ (hpos j hj) i hi
    have c4 := switches_card d₂ (fun i => -y i) p r hp (SB d₂)
      fun j hj i hi => eligB d₂ _ (hpos j hj) i hi
    have hsub : range r ⊆ switches d₁ y p r ∪ switches d₁ (fun i => -y i) p r ∪
        switches d₂ y p r ∪ switches d₂ (fun i => -y i) p r := by
      intro j hj
      have hjr := Finset.mem_range.mp hj
      have hn := hall j hjr
      simp only [Finset.mem_union, switches, Finset.mem_filter, Finset.mem_range]
      refine Classical.byContradiction fun hc => ?_
      push_neg at hc
      obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := hc
      obtain ⟨i1, b1⟩ := a1 hjr
      obtain ⟨i2, b2⟩ := a2 hjr
      obtain ⟨i3, b3⟩ := a3 hjr
      obtain ⟨i4, b4⟩ := a4 hjr
      exact hn ⟨⟨i1, b1⟩, ⟨i2, b2⟩, ⟨i3, b3⟩, ⟨i4, b4⟩⟩
    have hc := card_le_card hsub
    rw [card_range] at hc
    have u1 := Finset.card_union_le (switches d₁ y p r ∪ switches d₁ (fun i => -y i) p r ∪
      switches d₂ y p r) (switches d₂ (fun i => -y i) p r)
    have u2 := Finset.card_union_le (switches d₁ y p r ∪ switches d₁ (fun i => -y i) p r)
      (switches d₂ y p r)
    have u3 := Finset.card_union_le (switches d₁ y p r) (switches d₁ (fun i => -y i) p r)
    omega
  have hs1 : (SA d₁).card + (SB d₁).card ≤ V.card + 1 ∧
      (nearLo d₁ y < nearHi d₁ y → (SA d₁).card + (SB d₁).card ≤ V.card) :=
    slope_sets_card d₁ y
  have hs2 : (SA d₂).card + (SB d₂).card ≤ V.card + 1 ∧
      (nearLo d₂ y < nearHi d₂ y → (SA d₂).card + (SB d₂).card ≤ V.card) :=
    slope_sets_card d₂ y
  by_cases hcase : nearLo d₁ y < nearHi d₁ y ∨ nearLo d₂ y < nearHi d₂ y
  · -- two nearest records with different labels: zeros only
    have hc := count z (k-1) (hupos 0 (Nat.zero_le k) |>.trans (hz 0 hk).1) zinc
      fun j hj => inner j (by omega)
    rcases hcase with h | h
    · have := hs1.2 h
      omega
    · have := hs2.2 h
      omega
  · -- nearest labels agree at both queries: the gap is constant near zero
    push_neg at hcase
    have eq1 : nearLo d₁ y = nearHi d₁ y := le_antisymm (nearLo_le_nearHi d₁ y) hcase.1
    have eq2 : nearLo d₂ y = nearHi d₂ y := le_antisymm (nearLo_le_nearHi d₂ y) hcase.2
    obtain ⟨ε₁, hε₁, hn₁⟩ := near_zero d₁ y
    obtain ⟨ε₂, hε₂, hn₂⟩ := near_zero d₂ y
    let p₀ := min (min ε₁ ε₂) (u 0) / 2
    have hp₀ : 0 < p₀ := by positivity
    have hp₀u : p₀ < u 0 := by
      have := min_le_right (min ε₁ ε₂) (u 0)
      simp only [p₀]
      linarith only [this, hu0]
    have hp₀1 : p₀ < ε₁ := by
      have := (min_le_left (min ε₁ ε₂) (u 0)).trans (min_le_left ε₁ ε₂)
      have h2 : 0 < min (min ε₁ ε₂) (u 0) := by positivity
      simp only [p₀]
      linarith only [this, h2]
    have hp₀2 : p₀ < ε₂ := by
      have := (min_le_left (min ε₁ ε₂) (u 0)).trans (min_le_right ε₁ ε₂)
      have h2 : 0 < min (min ε₁ ε₂) (u 0) := by positivity
      simp only [p₀]
      linarith only [this, h2]
    -- an active line at p₀ is a nearest line with the common nearest label
    have nearA (d : I → ℝ) (ε : ℝ) (hε : p₀ < ε) (heq : nearLo d y = nearHi d y)
        (hn : ∀ t, 0 < t → t < ε → ∀ i, (Act d y t i ∨ Act d (fun i => -y i) t i) →
          d i = Finset.univ.inf' univ_nonempty d) (i : I)
        (hi : Act d y p₀ i ∨ Act d (fun i => -y i) p₀ i) :
        d i = Finset.univ.inf' univ_nonempty d ∧ y i = nearLo d y := by
      have hd := hn p₀ hp₀ hε i hi
      have hmem : i ∈ nearestSet d := by simp [nearestSet, hd]
      refine ⟨hd, ?_⟩
      rcases hi with h | h
      · exact le_antisymm (act_up hp₀ h) (inf'_le y hmem)
      · rw [heq]
        exact le_antisymm (le_sup' y hmem) (act_down hp₀ h)
    let P : ℕ → ℝ := fun j => if j = 0 then p₀ else z (j-1)
    have hP : ∀ j < k, P j < P (j+1) := by
      intro j hj
      cases j with
      | zero => simpa [P] using hp₀u.trans (hz 0 hk).1
      | succ j => simpa [P] using zinc j (by omega)
    have hall : ∀ j < k, ¬ ((∃ i, Act d₁ y (P j) i ∧ Act d₁ y (P (j+1)) i) ∧
        (∃ i, Act d₁ (fun i => -y i) (P j) i ∧ Act d₁ (fun i => -y i) (P (j+1)) i) ∧
        (∃ i, Act d₂ y (P j) i ∧ Act d₂ y (P (j+1)) i) ∧
        (∃ i, Act d₂ (fun i => -y i) (P j) i ∧ Act d₂ (fun i => -y i) (P (j+1)) i)) := by
      intro j hj
      cases j with
      | succ j => simpa [P] using inner j (by omega)
      | zero =>
        simp only [P, if_true, Nat.zero_add, one_ne_zero, if_false, Nat.sub_self]
        rintro ⟨⟨i1, a1, b1⟩, ⟨i2, a2, b2⟩, ⟨i3, a3, b3⟩, ⟨i4, a4, b4⟩⟩
        obtain ⟨e1, f1⟩ := nearA d₁ ε₁ hp₀1 eq1 hn₁ i1 (Or.inl a1)
        obtain ⟨e2, f2⟩ := nearA d₁ ε₁ hp₀1 eq1 hn₁ i2 (Or.inr a2)
        obtain ⟨e3, f3⟩ := nearA d₂ ε₂ hp₀2 eq2 hn₂ i3 (Or.inl a3)
        obtain ⟨e4, f4⟩ := nearA d₂ ε₂ hp₀2 eq2 hn₂ i4 (Or.inr a4)
        have hz0 := hz 0 hk
        have hconst (s : ℝ) (hs : p₀ ≤ s) (hs' : s ≤ z 0) :
            G s = Finset.univ.inf' univ_nonempty d₁ - Finset.univ.inf' univ_nonempty d₂ := by
          rw [hG]
          unfold gapf prof
          rw [act_affine a1 b1 hs hs', act_affine a2 b2 hs hs', act_affine a3 b3 hs hs',
            act_affine a4 b4 hs hs', e1, e2, e3, e4, f1, f2, f3, f4]
          ring
        have h0 := hconst (z 0) (hp₀u.trans hz0.1).le le_rfl
        have hu' := hconst (u 0) hp₀u.le hz0.1.le
        rw [hz0.2.2] at h0
        exact hnz 0 (Nat.zero_le k) (hu'.trans h0.symm)
    have hc := count P k (by simpa [P] using hp₀) hP hall
    omega

end Gap

/-! ### The statement in terms of the bounds `L` -/

/-- The minimax radius (formula `eq:radius`) of exact labels `y` at sites `x` for bound `L`. -/
def exactRadius {X I : Type*} [PseudoMetricSpace X] [Fintype I] [Nonempty I]
    (x : I → X) (y : I → ℝ) (L : ℝ) (q : X) : ℝ :=
  ((Finset.univ.inf' univ_nonempty fun i => y i + L * dist (x i) q) -
    (Finset.univ.sup' univ_nonempty fun i => y i - L * dist (x i) q)) / 2

theorem exactRadius_eq {X I : Type*} [PseudoMetricSpace X] [Fintype I] [Nonempty I]
    (x : I → X) (y : I → ℝ) {L : ℝ} (hL : 0 ≤ L) (q : X) :
    exactRadius x y L q = ({ x := x, lo := y, hi := y, L := L, nonneg := hL } : Panel I X).radius q :=
  rfl

theorem neg_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) :
    -(s.sup' hs f) = s.inf' hs (fun i => -f i) := by
  apply le_antisymm
  · exact le_inf' _ _ fun i hi => neg_le_neg (le_sup' f hi)
  · obtain ⟨i, hi, he⟩ := exists_mem_eq_sup' hs f
    rw [he]
    exact inf'_le (fun i => -f i) hi

theorem exactRadius_prof {X I : Type*} [PseudoMetricSpace X] [Fintype I] [Nonempty I]
    (x : I → X) (y : I → ℝ) {L : ℝ} (hL : 0 < L) (q : X) :
    exactRadius x y L q = L * prof (fun i => dist (x i) q) y (1 / L) := by
  unfold exactRadius prof lmin
  have h1 := affine_inf' (univ_nonempty (α := I)) (fun i => dist (x i) q + y i * (1 / L))
    hL.le 0
  have h2 := affine_inf' (univ_nonempty (α := I)) (fun i => dist (x i) q + -y i * (1 / L))
    hL.le 0
  have e1 : (fun i => L * (dist (x i) q + y i * (1 / L)) + 0) =
      fun i => y i + L * dist (x i) q := by
    funext i
    field_simp
    ring
  have e2 : (fun i => L * (dist (x i) q + -y i * (1 / L)) + 0) =
      fun i => -(y i - L * dist (x i) q) := by
    funext i
    field_simp
    ring
  rw [e1] at h1
  rw [e2, ← neg_sup'] at h2
  simp only
  rw [sub_eq_add_neg, h1, h2]
  ring

/-- `prop:pieces`: for `N` exact observations and two queries, the radius gap changes sign
strictly at most `2N - 2` times along any increasing sequence of positive bounds `L`. No
compatibility is needed for the formula `eq:radius`; for compatible bounds it is the minimax
radius (`Panel.guarantee_iff`, `exactRadius_eq`). -/
theorem pieces {X I : Type*} [PseudoMetricSpace X] [Fintype I] [Nonempty I]
    (x : I → X) (y : I → ℝ) (q₁ q₂ : X) {k : ℕ} (L : ℕ → ℝ) (h0 : 0 < L 0)
    (hL : ∀ j < k, L j < L (j+1))
    (halt : ∀ j < k, (exactRadius x y (L j) q₁ - exactRadius x y (L j) q₂) *
      (exactRadius x y (L (j+1)) q₁ - exactRadius x y (L (j+1)) q₂) < 0) :
    k + 2 ≤ 2 * Fintype.card I := by
  have hLpos (j : ℕ) (hj : j ≤ k) : 0 < L j := h0.trans_le (mono_of_succ hL (Nat.zero_le j) hj)
  let d₁ := fun i => dist (x i) q₁
  let d₂ := fun i => dist (x i) q₂
  have hR (j : ℕ) (hj : j ≤ k) : exactRadius x y (L j) q₁ - exactRadius x y (L j) q₂ =
      L j * gapf d₁ d₂ y (1 / L j) := by
    rw [exactRadius_prof x y (hLpos j hj), exactRadius_prof x y (hLpos j hj), gapf]
    ring
  let u := fun j => 1 / L (k - j)
  apply pieces_core d₁ d₂ y u (by simp only [u]; exact one_div_pos.mpr (hLpos _ (by omega)))
  · intro j hj
    simp only [u]
    rw [show k - j = (k - (j+1)) + 1 by omega]
    exact one_div_lt_one_div_of_lt (hLpos _ (by omega)) (hL _ (by omega))
  · intro j hj
    simp only [u]
    have hi := halt (k - (j+1)) (by omega)
    rw [show k - (j+1) + 1 = k - j by omega, hR _ (by omega), hR _ (by omega)] at hi
    have hp := mul_pos (hLpos (k - (j+1)) (by omega)) (hLpos (k - j) (by omega))
    have e : L (k - (j+1)) * gapf d₁ d₂ y (1 / L (k - (j+1))) *
        (L (k - j) * gapf d₁ d₂ y (1 / L (k - j))) =
        (L (k - (j+1)) * L (k - j)) *
          (gapf d₁ d₂ y (1 / L (k - j)) * gapf d₁ d₂ y (1 / L (k - (j+1)))) := by ring
    rw [e] at hi
    exact neg_of_mul_neg_right hi hp.le

/-- `prop:pieces`: `k` strict reversals require `N ≥ 1 + ⌈k/2⌉` observations. -/
theorem pieces_count {X I : Type*} [PseudoMetricSpace X] [Fintype I] [Nonempty I]
    (x : I → X) (y : I → ℝ) (q₁ q₂ : X) {k : ℕ} (L : ℕ → ℝ) (h0 : 0 < L 0)
    (hL : ∀ j < k, L j < L (j+1))
    (halt : ∀ j < k, (exactRadius x y (L j) q₁ - exactRadius x y (L j) q₂) *
      (exactRadius x y (L (j+1)) q₁ - exactRadius x y (L (j+1)) q₂) < 0) :
    1 + (k + 1) / 2 ≤ Fintype.card I := by
  have := pieces x y q₁ q₂ L h0 hL halt
  omega

/-- `prop:pieces`, sufficiency: `4k` planar records realize `k = n+1` strict reversals at the
optimum `γ_*` of `thm:margin`, at the bounds `L_j = 1 / t_j`. -/
theorem pieces_sufficient {n : ℕ} {t : ℕ → ℝ} {H : ℝ} (ht : ∀ i ≤ n, t i < t (i+1))
    (hp : ∀ i ≤ n+1, 0 < t i ∧ t i ≤ 1) (hH : 0 < H) :
    ∃ (x : Index 1 n → Realization.Plane) (q : Fin 2 → Realization.Plane),
      Fintype.card (Index 1 n) = 4 * (n+1) ∧ (∀ i, |x i 0| ≤ H) ∧
      (∀ i ≤ n+1, (exactData x (fun a => x a 0) (t i)).Fits (fun z => z 0)) ∧
      (∀ j ≤ n+1, (exactData x (fun a => x a 0) (t j)).radius (q 0) -
        (exactData x (fun a => x a 0) (t j)).radius (q 1) = (-1:ℝ)^j * gammaStar t n H) ∧
      ∀ j < n+1, ((-1:ℝ)^j * gammaStar t n H) * ((-1:ℝ)^(j+1) * gammaStar t n H) < 0 := by
  obtain ⟨x, q, hx, _, hf, _, hg⟩ := margin_attained ht hp hH
  have hγ : 0 < gammaStar t n H :=
    div_pos hH (denom_pos ht fun i hi => (hp i hi).1)
  refine ⟨x, q, index_card n, hx, hf, hg, fun j _ => ?_⟩
  have e : ((-1:ℝ)^j * gammaStar t n H) * ((-1:ℝ)^(j+1) * gammaStar t n H) =
      -(((-1:ℝ)^j)^2 * gammaStar t n H ^ 2) := by ring
  rw [e, ← pow_mul, mul_comm j 2, pow_mul, neg_one_sq, one_pow, one_mul, neg_lt_zero]
  positivity

/-! ### The real line -/

/-- `prop:line`: with exact labels on the real line, along increasing positive compatible
bounds two fixed queries undergo at most two strict reversals. -/
theorem line_reversals {A : Type*} [Fintype A] [Nonempty A] (x y : A → ℝ) (p q : ℝ)
    {k : ℕ} (L : ℕ → ℝ) (h0 : 0 < L 0) (hL : ∀ j < k, L j < L (j+1))
    (hc : ∀ j ≤ k, ∀ a b, y a ≤ y b + L j * dist (x a) (x b))
    (halt : ∀ j < k, (exactRadius x y (L j) p - exactRadius x y (L j) q) *
      (exactRadius x y (L (j+1)) p - exactRadius x y (L (j+1)) q) < 0) :
    k ≤ 2 := by
  refine Classical.byContradiction fun hk => ?_
  push_neg at hk
  have hLpos (j : ℕ) (hj : j ≤ k) : 0 ≤ L j :=
    (h0.trans_le (mono_of_succ hL (Nat.zero_le j) hj)).le
  have hr (a b : ℝ) (j : ℕ) (hj : j ≤ k) (F G : ℝ → ℝ)
      (hFG : ∀ L (h : 0 ≤ L), (OneDim.experiment x y L h).Compatible →
        F L = (OneDim.experiment x y L h).radius a ∧ G L = (OneDim.experiment x y L h).radius b) :
      F (L j) = exactRadius x y (L j) a ∧ G (L j) = exactRadius x y (L j) b :=
    hFG (L j) (hLpos j hj) (hc j hj)
  have s01 : (exactRadius x y (L 0) p - exactRadius x y (L 0) q) *
      (exactRadius x y (L 1) p - exactRadius x y (L 1) q) < 0 := halt 0 (by omega)
  have s12 : (exactRadius x y (L 1) p - exactRadius x y (L 1) q) *
      (exactRadius x y (L 2) p - exactRadius x y (L 2) q) < 0 := halt 1 (by omega)
  have s23 : (exactRadius x y (L 2) p - exactRadius x y (L 2) q) *
      (exactRadius x y (L 3) p - exactRadius x y (L 3) q) < 0 := halt 2 (by omega)
  have l01 : L 0 < L 1 := hL 0 (by omega)
  have l12 : L 1 < L 2 := hL 1 (by omega)
  have l23 : L 2 < L 3 := hL 2 (by omega)
  have hne : exactRadius x y (L 0) p - exactRadius x y (L 0) q ≠ 0 := fun h => by
    rw [h, zero_mul] at s01
    exact lt_irrefl _ s01
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨F, G, hFG, hno⟩ := OneDim.one_dimensional_limit x y p q
    have hR1 : 0 < exactRadius x y (L 1) p - exactRadius x y (L 1) q := by
      refine Classical.byContradiction fun hh => ?_
      push_neg at hh
      nlinarith only [s01, h, hh]
    have hR2 : exactRadius x y (L 2) p - exactRadius x y (L 2) q < 0 := by
      refine Classical.byContradiction fun hh => ?_
      push_neg at hh
      nlinarith only [s12, hR1, hh]
    have hR3 : 0 < exactRadius x y (L 3) p - exactRadius x y (L 3) q := by
      refine Classical.byContradiction fun hh => ?_
      push_neg at hh
      nlinarith only [s23, hR2, hh]
    obtain ⟨f0, g0⟩ := hr p q 0 (by omega) F G hFG
    obtain ⟨f1, g1⟩ := hr p q 1 (by omega) F G hFG
    obtain ⟨f2, g2⟩ := hr p q 2 (by omega) F G hFG
    obtain ⟨f3, g3⟩ := hr p q 3 (by omega) F G hFG
    exact hno (L 0) (L 1) (L 2) (L 3) h0 l01 l12 l23 (by linarith) (by linarith)
      (by linarith) (by linarith)
  · obtain ⟨F, G, hFG, hno⟩ := OneDim.one_dimensional_limit x y q p
    have hR1 : exactRadius x y (L 1) p - exactRadius x y (L 1) q < 0 := by
      refine Classical.byContradiction fun hh => ?_
      push_neg at hh
      nlinarith only [s01, h, hh]
    have hR2 : 0 < exactRadius x y (L 2) p - exactRadius x y (L 2) q := by
      refine Classical.byContradiction fun hh => ?_
      push_neg at hh
      nlinarith only [s12, hR1, hh]
    have hR3 : exactRadius x y (L 3) p - exactRadius x y (L 3) q < 0 := by
      refine Classical.byContradiction fun hh => ?_
      push_neg at hh
      nlinarith only [s23, hR2, hh]
    obtain ⟨f0, g0⟩ := hr q p 0 (by omega) F G hFG
    obtain ⟨f1, g1⟩ := hr q p 1 (by omega) F G hFG
    obtain ⟨f2, g2⟩ := hr q p 2 (by omega) F G hFG
    obtain ⟨f3, g3⟩ := hr q p 3 (by omega) F G hFG
    exact hno (L 0) (L 1) (L 2) (L 3) h0 l01 l12 l23 (by linarith) (by linarith)
      (by linarith) (by linarith)

/-- `prop:line`, sharpness: two strict reversals at the compatible bounds `L = 1, 2, 3`. -/
theorem line_two_attained :
    ∃ (x y : Fin 4 → ℝ) (p q : ℝ) (L : ℕ → ℝ), 0 < L 0 ∧ (∀ j < 2, L j < L (j+1)) ∧
      (∀ j ≤ 2, ∀ a b, y a ≤ y b + L j * dist (x a) (x b)) ∧
      ∀ j < 2, (exactRadius x y (L j) p - exactRadius x y (L j) q) *
        (exactRadius x y (L (j+1)) p - exactRadius x y (L (j+1)) q) < 0 := by
  refine ⟨OneDim.sx, OneDim.sy, 0, 20, fun j => (j:ℝ) + 1, by norm_num, ?_, ?_, ?_⟩
  · intro j _
    push_cast
    linarith
  · intro j _ a b
    exact OneDim.test_compatible (L := (j:ℝ)+1) (by positivity) (by simp) a b
  · obtain ⟨a1, a2, a3⟩ := OneDim.two_reversals
    have b1 : exactRadius OneDim.sx OneDim.sy 1 0 < exactRadius OneDim.sx OneDim.sy 1 20 := a1
    have b2 : exactRadius OneDim.sx OneDim.sy 2 20 < exactRadius OneDim.sx OneDim.sy 2 0 := a2
    have b3 : exactRadius OneDim.sx OneDim.sy 3 0 < exactRadius OneDim.sx OneDim.sy 3 20 := a3
    intro j hj
    interval_cases j
    · norm_num
      exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
    · norm_num
      exact mul_neg_of_pos_of_neg (by linarith) (by linarith)

end
end VCC.Free
