import AppBFit
import Example

/-!
# Example `ex:order`: the order of quantifiers

Records are `(x, s, t) ∈ ℝ³` with readout and side map `Π (x, s, t) = x`, target
`T (x, s, t) = t`, `d = 1`, `𝒦 = {x = 0}` and `k = 1`. The nominal records `(1, 0, 0)` and
`(1, 1, 0)` are complete and observed at level `0` (`𝒦_0 = 0`); the last level has
`𝒦_1 = 𝒦` and no records. `ℝ³` carries the sup norm, so `dist < ε` is an error box of
radius `ε` on every coordinate, readouts included.

`Q ε` is the set of records at readout one that lie in some model `W` with `h(W) ≤ 1` that fits
the panel at tolerance `ε` in the paper's sense (`Ceiling.AppB.Fit.Within`). Then

* `iInter_Q`: `⋂_{ε>0} Q ε = {x = 1, t = 0}`, by Corollary `cor:point` for the paper's
  definition (`Ceiling.AppB.Fit.paper_point_iff`) on this panel;
* `order_identity`: `T (⋂_{ε>0} Q ε) = {0}` and `⋂_{ε>0} T (Q ε) = ℝ`;
* `order_ssubset`: hence `T (⋂_{ε>0} Q ε) ⊊ ⋂_{ε>0} T (Q ε)`.

The models used for the second identity are the planes through `(1, 0, a)` and `(1, 1, b)` of
`Noise.Illustration`, whose target at side value `s` is `answer a b s = (1 - s) a + s b`;
`unbounded` supplies them. `family_identity` states the same identity for the family alone,
by `arbitrarily_small_iff` and `unbounded`, and `Qfam_subset` shows the family consists of
fitting models.
-/

namespace Ceiling.AppB.Order
open Module StateInfo StateInfo.Panel Noise Noise.Illustration Ceiling.AppB.Fit
  Ceiling.AppB.Fit.Records

/-- Complete records `(x, s, t)` with the sup norm. -/
abbrev V3 := Fin 3 → ℝ

/-- The readout and side map `Π (x, s, t) = x`. -/
def side (v : V3) : ℝ := v 0

/-- The target `T (x, s, t) = t`. -/
def target (v : V3) : ℝ := v 2

/-- `𝒦 = {0} × Y`, the records with zero readout. -/
noncomputable def K3 : Submodule ℝ V3 := LinearMap.ker (LinearMap.proj 0 : V3 →ₗ[ℝ] ℝ)

/-- The nominal records `(1, 0, 0)` and `(1, 1, 0)`. -/
def nominal : Fin 2 → V3 := ![![1, 0, 0], ![1, 1, 0]]

/-- Level `0`: both nominal records, kernel `0`. Level `1`: no records, kernel `𝒦`. -/
noncomputable def panel : Records V3 := .step (.step .nil 2 nominal K3) 0 ![] K3

/-- `Q ε`: records at readout one lying in a model with hidden dimension at most `1` that
fits the panel at tolerance `ε`. -/
def Q (ε : ℝ) : Set V3 :=
  {v | side v = 1 ∧ ∃ W : Submodule ℝ V3, load W panel.blind ≤ 1 ∧ Within W ε panel ∧ v ∈ W}

/-- The model through `(1, 0, a)` and `(1, 1, b)`. -/
noncomputable def plane (a b : ℝ) : Submodule ℝ V3 :=
  Submodule.span ℝ (Set.range ![![1, 0, a], ![1, 1, b]])

/-- The family of `Noise.Illustration`: the target values of the two records move by less
than `ε`, and the model through them is read at side value `s`. -/
def Qfam (ε : ℝ) : Set V3 :=
  {v | ∃ a b s : ℝ, |a| < ε ∧ |b| < ε ∧ v = ![1, s, answer a b s]}

theorem panel_legal : (toPanel panel).Legal :=
  (legal_iff panel).mpr ⟨⟨trivial, bot_le⟩, le_rfl⟩

theorem finrank_K3 : finrank ℝ K3 = 2 := by
  have h := (LinearMap.proj 0 : V3 →ₗ[ℝ] ℝ).finrank_range_add_finrank_ker
  have r : LinearMap.range (LinearMap.proj 0 : V3 →ₗ[ℝ] ℝ) = ⊤ :=
    LinearMap.range_eq_top.mpr fun r => ⟨fun _ => r, rfl⟩
  rw [r, finrank_top, finrank_self, finrank_fin_fun] at h
  have h' : 1 + finrank ℝ K3 = 3 := h
  omega

theorem controls_K3 : controls K3 = 1 := by
  unfold controls
  rw [finrank_fin_fun, finrank_K3]

theorem nominal_indep : LinearIndependent ℝ nominal := by
  rw [nominal, LinearIndependent.pair_iff]
  intro s t h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp at h0 h1
  constructor <;> linarith

theorem finrank_span_nominal : finrank ℝ (Submodule.span ℝ (Set.range nominal)) = 2 := by
  rw [finrank_span_eq_card nominal_indep, Fintype.card_fin]

theorem frontier_step_le (b : ℕ) (p : Panel ℝ V3) (E J : Submodule ℝ V3) :
    Noise.frontier b (.step p E J) ≤ Noise.frontier b p := by
  rw [Noise.frontier]
  split
  · exact inf_le_left
  · exact le_rfl

/-- The frontier of Corollary `cor:point` on this panel lies in the nominal plane. -/
theorem frontier_le :
    Noise.frontier (controls panel.blind + 1) (toPanel panel) ≤
      Submodule.span ℝ (Set.range nominal) := by
  refine (frontier_step_le _ _ _ _).trans ?_
  change Noise.frontier (controls K3 + 1)
    (.step .nil ((⊥ : Submodule ℝ V3) ⊔ ⊥ ⊔ Submodule.span ℝ (Set.range nominal)) K3) ≤ _
  rw [controls_K3, Noise.frontier, bot_sup_eq, bot_sup_eq, finrank_span_nominal]
  rw [if_pos (by rw [Panel.blind, finrank_bot])]
  exact inf_le_right

theorem target_eq_zero {v : V3} (h : v ∈ Submodule.span ℝ (Set.range nominal)) : target v = 0 := by
  have s : Submodule.span ℝ (Set.range nominal) ≤ LinearMap.ker (LinearMap.proj 2 : V3 →ₗ[ℝ] ℝ) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i <;> simp [nominal]
  exact LinearMap.mem_ker.mp (s h)

/-- A model of dimension at most two with a record of nonzero readout has `h(W) ≤ 1`. -/
theorem load_le_one {W : Submodule ℝ V3} (hW : finrank ℝ W ≤ 2) {u : V3} (hu : u ∈ W)
    (h0 : u 0 ≠ 0) : load W K3 ≤ 1 := by
  have lt : W ⊓ K3 < W := by
    refine lt_of_le_of_ne inf_le_left fun e => h0 ?_
    have m : u ∈ W ⊓ K3 := e.symm ▸ hu
    exact LinearMap.mem_ker.mp m.2
  have := Submodule.finrank_lt_finrank_of_lt lt
  unfold load
  omega

theorem plane_mem (a b s : ℝ) : (![1, s, answer a b s] : V3) ∈ plane a b := by
  have e : (![1, s, answer a b s] : V3) = (1 - s) • ![1, 0, a] + s • ![1, 1, b] := by
    funext i
    fin_cases i <;> simp [answer]
  rw [e]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

theorem plane_load (a b : ℝ) : load (plane a b) K3 ≤ 1 := by
  refine load_le_one (u := ![1, 0, a]) ?_ (Submodule.subset_span ⟨0, rfl⟩) (by simp)
  have := finrank_range_le_card (R := ℝ) ![(![1, 0, a] : V3), ![1, 1, b]]
  rw [Fintype.card_fin] at this
  exact this

/-- A model fits the panel at tolerance `ε` when it has points within `ε` of both records. -/
theorem within_of {W : Submodule ℝ V3} {ε : ℝ}
    (h0 : ∃ w ∈ W, dist (nominal 0) w < ε) (h1 : ∃ w ∈ W, dist (nominal 1) w < ε) :
    Within W ε panel := by
  refine ⟨⟨trivial, fun j => ?_⟩, fun j => j.elim0⟩
  change Metric.infDist (nominal j) ((W ⊔ ⊥ : Submodule ℝ V3) : Set V3) < ε
  rw [sup_bot_eq]
  fin_cases j
  · obtain ⟨w, hw, d⟩ := h0
    exact (Metric.infDist_le_dist_of_mem hw).trans_lt d
  · obtain ⟨w, hw, d⟩ := h1
    exact (Metric.infDist_le_dist_of_mem hw).trans_lt d

/-- The family consists of fitting models with hidden dimension at most one. -/
theorem Qfam_subset (ε : ℝ) : Qfam ε ⊆ Q ε := by
  rintro _ ⟨a, b, s, ha, hb, rfl⟩
  have hε : 0 < ε := (abs_nonneg a).trans_lt ha
  refine ⟨by simp [side], plane a b, plane_load a b, within_of ⟨_, Submodule.subset_span ⟨0, rfl⟩, ?_⟩
    ⟨_, Submodule.subset_span ⟨1, rfl⟩, ?_⟩, plane_mem a b s⟩
  · rw [dist_pi_lt_iff hε]
    intro i
    fin_cases i <;> simp [nominal, Real.dist_eq, hε, abs_neg, ha]
  · rw [dist_pi_lt_iff hε]
    intro i
    fin_cases i <;> simp [nominal, Real.dist_eq, hε, abs_neg, hb]

theorem mem_iInter_Qfam {v : V3} (h0 : side v = 1) (h2 : target v = 0) :
    v ∈ ⋂ ε > 0, Qfam ε := by
  simp only [Set.mem_iInter]
  intro ε hε
  refine ⟨0, 0, v 1, by simpa using hε, by simpa using hε, ?_⟩
  funext i
  fin_cases i
  · simpa [side] using h0
  · simp
  · simpa [answer, target] using h2

/-- `⋂_{ε>0} Q ε = {x = 1, t = 0}`. -/
theorem iInter_Q : ⋂ ε > 0, Q ε = {v | side v = 1 ∧ target v = 0} := by
  ext v
  constructor
  · intro h
    simp only [Set.mem_iInter] at h
    have h0 : side v = 1 := (h 1 one_pos).1
    have fit : PaperFit panel (Submodule.span ℝ {v}) 1 := by
      intro ε hε
      obtain ⟨_, W, l, w, m⟩ := h ε hε
      exact ⟨W, (Submodule.span_singleton_le_iff_mem v W).mpr m, l, w⟩
    have nb : v ∉ panel.blind := by
      intro m
      have : v 0 = 0 := LinearMap.mem_ker.mp m
      rw [side] at h0
      rw [h0] at this
      exact one_ne_zero this
    have fr := ((paper_point_iff panel panel_legal 1 v nb).mp fit).2
    exact ⟨h0, target_eq_zero (frontier_le fr)⟩
  · rintro ⟨h0, h2⟩
    have m := mem_iInter_Qfam h0 h2
    simp only [Set.mem_iInter] at m ⊢
    exact fun ε hε => Qfam_subset ε (m ε hε)

/-- The target at the new context is bounded by any fixed tolerance only along one order of
quantifiers. -/
theorem order_identity :
    target '' (⋂ ε > 0, Q ε) = {0} ∧ ⋂ ε > 0, target '' Q ε = Set.univ := by
  constructor
  · rw [iInter_Q]
    ext t
    constructor
    · rintro ⟨v, ⟨_, h2⟩, rfl⟩
      exact h2
    · rintro rfl
      exact ⟨![1, 0, 0], ⟨by simp [side], by simp [target]⟩, by simp [target]⟩
  · ext t
    simp only [Set.mem_iInter, Set.mem_univ, iff_true]
    intro ε hε
    obtain ⟨a, b, s, ha, hb, e⟩ := unbounded hε t
    exact ⟨_, Qfam_subset ε ⟨a, b, s, ha, hb, rfl⟩, by simp [target, e]⟩

/-- `T (⋂_{ε>0} Q ε) = {0} ⊊ ⋂_{ε>0} T (Q ε) = ℝ`. -/
theorem order_ssubset : target '' (⋂ ε > 0, Q ε) ⊂ ⋂ ε > 0, target '' Q ε := by
  rw [order_identity.1, order_identity.2]
  refine ⟨Set.subset_univ _, fun h => ?_⟩
  have : (1 : ℝ) ∈ ({0} : Set ℝ) := h (Set.mem_univ 1)
  norm_num at this

/-- The same identity for the family `t = (1 - s) a + s b` alone. -/
theorem family_identity :
    target '' (⋂ ε > 0, Qfam ε) = {0} ∧ ⋂ ε > 0, target '' Qfam ε = Set.univ := by
  constructor
  · ext t
    constructor
    · rintro ⟨v, h, rfl⟩
      simp only [Set.mem_iInter] at h
      have small : ∀ ε : ℝ, 0 < ε → ∃ a b, |a| < ε ∧ |b| < ε ∧ answer a b (v 1) = v 2 := by
        intro ε hε
        obtain ⟨a, b, s, ha, hb, e⟩ := h ε hε
        have e1 : v 1 = s := by rw [e]; simp
        have e2 : v 2 = answer a b s := by rw [e]; simp
        exact ⟨a, b, ha, hb, by rw [e1, e2]⟩
      exact (arbitrarily_small_iff (v 1) (v 2)).mp small
    · rintro rfl
      exact ⟨![1, 0, 0], mem_iInter_Qfam (by simp [side]) (by simp [target]), by simp [target]⟩
  · ext t
    simp only [Set.mem_iInter, Set.mem_univ, iff_true]
    intro ε hε
    obtain ⟨a, b, s, ha, hb, e⟩ := unbounded hε t
    exact ⟨_, ⟨a, b, s, ha, hb, rfl⟩, by simp [target, e]⟩

end Ceiling.AppB.Order
