import Pieces

/-!
# The set of bounds at which one query is easier

Remark in Section `sec:flips` (derived from `prop:pieces`): for `N` exact observations the set
of bounds `L > 0` at which `q₁` is strictly easier than `q₂`, `r_L(q₁) < r_L(q₂)`, is a union of
at most `2N - 1` intervals. The same holds inside any interval of bounds, in particular among
the compatible bounds.

* `common_bound`: along positive increasing points, at most `2N - 2` consecutive pairs fail to
  share a common active line in all four lower envelopes;
* `sep_bound`: points of the set separated by points outside it number at most `2N - 1`;
* `easier_intervals`: the decomposition into at most `2N - 1` order-connected sets;
* `easier_intervals_pos`, `easier_intervals_compatible`: all positive bounds, and the
  compatible bounds.
-/
namespace VCC.Free
noncomputable section
open Finset Budget VCC Set

variable {I : Type*} [Fintype I] [Nonempty I]

/-- At most `2N - 2` switching intervals of the four lower envelopes along positive points. -/
theorem common_bound (d₁ d₂ y : I → ℝ) (p : ℕ → ℝ) (r : ℕ) (hp0 : 0 < p 0)
    (hp : ∀ j < r, p j < p (j+1))
    (hall : ∀ j < r, ¬ ((∃ i, Act d₁ y (p j) i ∧ Act d₁ y (p (j+1)) i) ∧
        (∃ i, Act d₁ (fun i => -y i) (p j) i ∧ Act d₁ (fun i => -y i) (p (j+1)) i) ∧
        (∃ i, Act d₂ y (p j) i ∧ Act d₂ y (p (j+1)) i) ∧
        (∃ i, Act d₂ (fun i => -y i) (p j) i ∧ Act d₂ (fun i => -y i) (p (j+1)) i))) :
    r + 2 ≤ 2 * Fintype.card I := by
  classical
  let V := Finset.univ.image y
  let SA := fun d : I → ℝ => V.filter (· ≤ nearLo d y)
  let SB := fun d : I → ℝ => (V.filter (nearHi d y ≤ ·)).image (fun v => -v)
  have hV : V.card ≤ Fintype.card I := card_image_le
  have hpos (j : ℕ) (hj : j ≤ r) : 0 < p j := hp0.trans_le (mono_of_succ hp (Nat.zero_le j) hj)
  have eligA (d : I → ℝ) (j : ℕ) (hj : j ≤ r) (i : I) (hi : Act d y (p j) i) : y i ∈ SA d :=
    Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem y (Finset.mem_univ i), act_up (hpos j hj) hi⟩
  have eligB (d : I → ℝ) (j : ℕ) (hj : j ≤ r) (i : I) (hi : Act d (fun i => -y i) (p j) i) :
      -y i ∈ SB d :=
    Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
      ⟨Finset.mem_image_of_mem y (Finset.mem_univ i), act_down (hpos j hj) hi⟩)
  have c1 := switches_card d₁ y p r hp (SA d₁) fun j hj i hi => eligA d₁ j hj i hi
  have c2 := switches_card d₁ (fun i => -y i) p r hp (SB d₁) fun j hj i hi => eligB d₁ j hj i hi
  have c3 := switches_card d₂ y p r hp (SA d₂) fun j hj i hi => eligA d₂ j hj i hi
  have c4 := switches_card d₂ (fun i => -y i) p r hp (SB d₂) fun j hj i hi => eligB d₂ j hj i hi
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
  have hs1 : (SA d₁).card + (SB d₁).card ≤ V.card + 1 := (slope_sets_card d₁ y).1
  have hs2 : (SA d₂).card + (SB d₂).card ≤ V.card + 1 := (slope_sets_card d₂ y).1
  omega

/-- The bounds in `C` at which `q₁` is strictly easier than `q₂`. -/
def easierSet {X : Type*} [PseudoMetricSpace X] (x : I → X) (y : I → ℝ) (q₁ q₂ : X)
    (C : Set ℝ) : Set ℝ :=
  {L | L ∈ C ∧ 0 < L ∧ exactRadius x y L q₁ < exactRadius x y L q₂}

theorem affine_neg {α β a b s : ℝ} (h1 : α + β * a < 0) (h2 : α + β * b < 0) (hs : a ≤ s)
    (hs' : s ≤ b) : α + β * s < 0 := by
  rcases le_total 0 β with hb | hb
  · nlinarith
  · nlinarith

/-- Points of the set that are pairwise separated by points outside it number at most
`2N - 1`. -/
theorem sep_bound {X : Type*} [PseudoMetricSpace X] (x : I → X) (y : I → ℝ) (q₁ q₂ : X)
    {C : Set ℝ} (hC : C.OrdConnected) {r : ℕ} (s : ℕ → ℝ) (hs : ∀ j < r, s j < s (j+1))
    (hE : ∀ j ≤ r, s j ∈ easierSet x y q₁ q₂ C)
    (hsep : ∀ j < r, ∃ p, s j < p ∧ p < s (j+1) ∧ p ∉ easierSet x y q₁ q₂ C) :
    r + 2 ≤ 2 * Fintype.card I := by
  let d₁ := fun i => dist (x i) q₁
  let d₂ := fun i => dist (x i) q₂
  have hf (L : ℝ) (hL : 0 < L) : exactRadius x y L q₁ - exactRadius x y L q₂ =
      L * gapf d₁ d₂ y (1 / L) := by
    rw [exactRadius_prof x y hL, exactRadius_prof x y hL, gapf]
    ring
  have neg (L : ℝ) (hL : 0 < L) (h : exactRadius x y L q₁ < exactRadius x y L q₂) :
      gapf d₁ d₂ y (1 / L) < 0 := by
    have := hf L hL
    have h' : L * gapf d₁ d₂ y (1 / L) < 0 := by linarith
    exact neg_of_mul_neg_right h' hL.le
  have sp (j : ℕ) (hj : j ≤ r) : 0 < s j := (hE j hj).2.1
  let u := fun j => 1 / s (r - j)
  apply common_bound d₁ d₂ y u r (one_div_pos.mpr (sp _ (by omega)))
  · intro j hj
    simp only [u]
    rw [show r - j = (r - (j+1)) + 1 by omega]
    exact one_div_lt_one_div_of_lt (sp _ (by omega)) (hs _ (by omega))
  · intro j hj hcom
    obtain ⟨h1, h2, h3, h4⟩ := hcom
    obtain ⟨α, β, hab⟩ := common_affine h1 h2 h3 h4
    set i := r - (j+1) with hi
    have hi1 : i + 1 = r - j := by omega
    obtain ⟨p, hp1, hp2, hpE⟩ := hsep i (by omega)
    rw [hi1] at hp2
    have hpos : 0 < p := (sp i (by omega)).trans hp1
    have hpC : p ∈ C :=
      hC.out (hE i (by omega)).1 (hE (r - j) (by omega)).1 ⟨hp1.le, hp2.le⟩
    have hge : 0 ≤ gapf d₁ d₂ y (1 / p) := by
      have hnot : ¬ exactRadius x y p q₁ < exactRadius x y p q₂ := fun h => hpE ⟨hpC, hpos, h⟩
      have := hf p hpos
      have h' : 0 ≤ p * gapf d₁ d₂ y (1 / p) := by linarith [not_lt.mp hnot]
      rcases le_or_lt 0 (gapf d₁ d₂ y (1 / p)) with h'' | h''
      · exact h''
      · nlinarith
    have hu0 : u j = 1 / s (r - j) := rfl
    have hu1 : u (j+1) = 1 / s i := by simp only [u, hi]
    have hlo : u j ≤ 1 / p := by
      rw [hu0]
      exact (one_div_le_one_div_of_le hpos hp2.le)
    have hhi : 1 / p ≤ u (j+1) := by
      rw [hu1]
      exact one_div_le_one_div_of_le (sp i (by omega)) hp1.le
    have e0 := hab (u j) le_rfl (hlo.trans hhi)
    have e1 := hab (u (j+1)) (hlo.trans hhi) le_rfl
    have ep := hab (1 / p) hlo hhi
    have n0 : gapf d₁ d₂ y (u j) < 0 := by
      rw [hu0]
      exact neg _ (sp _ (by omega)) (hE (r - j) (by omega)).2.2
    have n1 : gapf d₁ d₂ y (u (j+1)) < 0 := by
      rw [hu1]
      exact neg _ (sp i (by omega)) (hE i (by omega)).2.2
    rw [e0] at n0
    rw [e1] at n1
    have := affine_neg n0 n1 hlo hhi
    rw [← ep] at this
    linarith

/-- The remark of Section `sec:flips`: inside any interval `C` of bounds, the set of positive
bounds at which `q₁` is strictly easier than `q₂` is a union of at most `2N - 1` intervals
(order-connected subsets of `ℝ`). -/
theorem easier_intervals {X : Type*} [PseudoMetricSpace X] (x : I → X) (y : I → ℝ)
    (q₁ q₂ : X) {C : Set ℝ} (hC : C.OrdConnected) :
    ∃ (k : ℕ) (S : Fin k → Set ℝ), k ≤ 2 * Fintype.card I - 1 ∧ (∀ i, (S i).OrdConnected) ∧
      easierSet x y q₁ q₂ C = ⋃ i, S i := by
  classical
  set E := easierSet x y q₁ q₂ C with hEdef
  let comp := fun e : ℝ => {z | z ∈ E ∧ uIcc e z ⊆ E}
  have comp_ord (e : ℝ) : (comp e).OrdConnected := by
    refine ⟨fun a ha b hb c hc => ?_⟩
    have hsub : uIcc e c ⊆ E := by
      intro z hz
      rw [Set.mem_uIcc] at hz
      rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hb.2 (Set.mem_uIcc.mpr (Or.inl ⟨h1, h2.trans hc.2⟩))
      · exact ha.2 (Set.mem_uIcc.mpr (Or.inr ⟨hc.1.trans h1, h2⟩))
    exact ⟨hsub Set.right_mem_uIcc, hsub⟩
  let Sep := fun F : Finset ℝ => (∀ z ∈ F, z ∈ E) ∧ ∀ a ∈ F, ∀ b ∈ F, a ≠ b → ¬ uIcc a b ⊆ E
  have hbound (F : Finset ℝ) (hF : Sep F) : F.card ≤ 2 * Fintype.card I - 1 := by
    rcases Nat.eq_zero_or_pos F.card with h0 | h0
    · omega
    set k := F.card with hk
    let f := F.orderEmbOfFin hk.symm
    let s : ℕ → ℝ := fun j => if h : j < k then f ⟨j, h⟩ else 0
    have sf (j : ℕ) (h : j < k) : s j = f ⟨j, h⟩ := dif_pos h
    have smem (j : ℕ) (h : j < k) : s j ∈ F := by rw [sf j h]; exact F.orderEmbOfFin_mem hk.symm _
    have hs : ∀ j < k - 1, s j < s (j+1) := by
      intro j hj
      rw [sf j (by omega), sf (j+1) (by omega)]
      exact f.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j))
    have hb := sep_bound x y q₁ q₂ hC (r := k - 1) s hs
      (fun j hj => hF.1 _ (smem j (by omega))) (fun j hj => by
        have hne : s j ≠ s (j+1) := (hs j hj).ne
        have hns := hF.2 _ (smem j (by omega)) _ (smem (j+1) (by omega)) hne
        obtain ⟨p, hp, hpE⟩ := Set.not_subset.mp hns
        rw [Set.uIcc_of_le (hs j hj).le] at hp
        refine ⟨p, lt_of_le_of_ne hp.1 ?_, lt_of_le_of_ne hp.2 ?_, hpE⟩
        · rintro rfl
          exact hpE (hF.1 _ (smem j (by omega)))
        · rintro rfl
          exact hpE (hF.1 _ (smem (j+1) (by omega))))
    omega
  have hex : ∃ n, ∀ F, Sep F → F.card ≤ n := ⟨_, hbound⟩
  set n0 := Nat.find hex with hn0
  have hmax : ∀ F, Sep F → F.card ≤ n0 := Nat.find_spec hex
  obtain ⟨Fs, hFs, hcard⟩ : ∃ F, Sep F ∧ F.card = n0 := by
    rcases Nat.eq_zero_or_pos n0 with h | h
    · exact ⟨∅, ⟨by simp, by simp⟩, by simp [h]⟩
    · have := Nat.find_min hex (show n0 - 1 < n0 by omega)
      push_neg at this
      obtain ⟨F, hF, hc⟩ := this
      exact ⟨F, hF, le_antisymm (hmax F hF) (by omega)⟩
  have cover : ∀ z ∈ E, ∃ e ∈ Fs, uIcc e z ⊆ E := by
    intro z hz
    refine Classical.byContradiction fun hno => ?_
    push_neg at hno
    have hzF : z ∉ Fs := fun h => hno z h (by rw [Set.uIcc_self]; exact Set.singleton_subset_iff.mpr hz)
    have hsep : Sep (insert z Fs) := by
      refine ⟨fun w hw => ?_, fun a ha b hb hab => ?_⟩
      · rcases Finset.mem_insert.mp hw with rfl | hw
        · exact hz
        · exact hFs.1 w hw
      · rcases Finset.mem_insert.mp ha with ha' | ha' <;>
          rcases Finset.mem_insert.mp hb with hb' | hb'
        · exact absurd (ha'.trans hb'.symm) hab
        · rw [ha', Set.uIcc_comm]
          exact hno b hb'
        · rw [hb']
          exact hno a ha'
        · exact hFs.2 a ha' b hb' hab
    have := hmax _ hsep
    rw [Finset.card_insert_of_not_mem hzF] at this
    omega
  refine ⟨Fs.card, fun i => comp (Fs.equivFin.symm i), hbound Fs hFs,
    fun i => comp_ord _, ?_⟩
  ext z
  simp only [Set.mem_iUnion]
  constructor
  · intro hz
    obtain ⟨e, he, hsub⟩ := cover z hz
    exact ⟨Fs.equivFin ⟨e, he⟩, by simp only [Equiv.symm_apply_apply]; exact ⟨hz, hsub⟩⟩
  · rintro ⟨i, hi⟩
    exact hi.1

/-- All positive bounds: `{L > 0 | r_L(q₁) < r_L(q₂)}` is a union of at most `2N - 1`
intervals. -/
theorem easier_intervals_pos {X : Type*} [PseudoMetricSpace X] (x : I → X) (y : I → ℝ)
    (q₁ q₂ : X) :
    ∃ (k : ℕ) (S : Fin k → Set ℝ), k ≤ 2 * Fintype.card I - 1 ∧ (∀ i, (S i).OrdConnected) ∧
      {L | 0 < L ∧ exactRadius x y L q₁ < exactRadius x y L q₂} = ⋃ i, S i := by
  obtain ⟨k, S, hk, hS, he⟩ := easier_intervals x y q₁ q₂ (C := Set.univ) Set.ordConnected_univ
  refine ⟨k, S, hk, hS, ?_⟩
  rw [← he]
  ext L
  simp [easierSet]

/-- The compatible bounds form an interval, so among them, where `exactRadius` is the minimax
radius, the set where `q₁` is strictly easier is again a union of at most `2N - 1`
intervals. -/
theorem easier_intervals_compatible {X : Type*} [PseudoMetricSpace X] (x : I → X)
    (y : I → ℝ) (q₁ q₂ : X) :
    ∃ (k : ℕ) (S : Fin k → Set ℝ), k ≤ 2 * Fintype.card I - 1 ∧ (∀ i, (S i).OrdConnected) ∧
      {L | 0 < L ∧ (∀ a b, y a ≤ y b + L * dist (x a) (x b)) ∧
        exactRadius x y L q₁ < exactRadius x y L q₂} = ⋃ i, S i := by
  let C := {L : ℝ | 0 ≤ L ∧ ∀ a b, y a ≤ y b + L * dist (x a) (x b)}
  have hC : C.OrdConnected := by
    refine ⟨fun a ha b _ c hc => ⟨ha.1.trans hc.1, fun i j => ?_⟩⟩
    have := ha.2 i j
    nlinarith [hc.1, dist_nonneg (x := x i) (y := x j)]
  obtain ⟨k, S, hk, hS, he⟩ := easier_intervals x y q₁ q₂ hC
  refine ⟨k, S, hk, hS, ?_⟩
  rw [← he]
  ext L
  simp only [easierSet, Set.mem_setOf_eq, C]
  constructor
  · rintro ⟨h0, hc, hr⟩
    exact ⟨⟨h0.le, hc⟩, h0, hr⟩
  · rintro ⟨⟨_, hc⟩, h0, hr⟩
    exact ⟨h0, hc, hr⟩

end
end VCC.Free
