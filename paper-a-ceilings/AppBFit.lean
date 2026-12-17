import Projection
import Frozen

/-!
# Fits by records and by test sets (Appendix B, first paragraph)

The paper defines `𝓛_k(U)` through the lifts `a_ij` of the training records: for every
`ε > 0` some model `W ⊇ U` with `h(W) ≤ k` has `dist(a_ij, W + 𝒦_i) < ε` for all `i, j`.
The Lean modules of Section 8 (`Closure`, `Frozen`, `Projection`) instead define
`Noise.LimitFit p U k`: every finite test set in `E_i + U` is approximated modulo `𝒦_i` at
every positive tolerance. This file states the paper's definition on top of the existing
objects and proves the two definitions equivalent, so `frozen_iff`, `panel_iff`,
`point_iff`, `extra_room` and `limit_coverage_iff` hold for the paper's definition.

* `Records V`: a panel given by its records. Each level lists finitely many lifts
  `a : Fin n → V` of the records first observed there, and the next kernel `J`. The kernel
  of a level is the `J` of the previous level, and `⊥` at level `0`. In the paper's setting
  the last `J` is `𝒦 = 𝒦_s`, so `R.blind = 𝒦` and `h(W) = load W R.blind`;
* `toPanel R`: the `StateInfo.Panel` with `E_i = E_{i-1} + 𝒦_i + span {a_ij}`;
* `Within W ε R`: `Metric.infDist (a_ij) (W ⊔ 𝒦_i) < ε` for all lifts;
* `PaperFit R U k`: the paper's `𝓛_k(U)`;
* `fit_iff`: for any extra condition on the model, approximating the lifts at every
  tolerance is equivalent to approximating every finite test set;
* `paperFit_iff`: `PaperFit R U k ↔ Noise.LimitFit (toPanel R) U k`;
* `paper_frozen_iff`, `paper_panel_iff`, `paper_point_iff`, `paper_extra_room`,
  `paper_coverage_iff`: Theorems `thm:frozen`, `thm:coverage` and Corollary `cor:point` for the
  paper's definition;
* `legal_iff`: `toPanel R` is legal exactly when the kernels increase;
* `infDist_lift`: the distance does not depend on which lift of a record is used.
-/

namespace Ceiling.AppB.Fit
open Module StateInfo StateInfo.Panel Noise Filter Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "S" => Submodule ℝ V

/-- A panel given by its records: at each level the lifts `a j` of the records first observed
there, and the next kernel `J`. -/
inductive Records (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] where
  | nil
  | step (past : Records V) (n : ℕ) (a : Fin n → V) (J : Submodule ℝ V)

namespace Records

/-- The last kernel; `𝒦` in the paper's setting. -/
def blind : Records V → S
  | .nil => ⊥
  | .step _ _ _ J => J

/-- The lifts of all records. -/
def lifts : Records V → Set V
  | .nil => ∅
  | .step q _ a _ => lifts q ∪ Set.range a

/-- The panel of spans: `E_i = E_{i-1} + 𝒦_i + span {a_ij}` with `𝒦_i = q.blind`. -/
noncomputable def toPanel : Records V → Panel ℝ V
  | .nil => .nil
  | .step q _ a J => .step (toPanel q) ((toPanel q).data ⊔ q.blind ⊔ Submodule.span ℝ (Set.range a)) J

/-- The kernels increase. -/
def Chain : Records V → Prop
  | .nil => True
  | .step q _ _ J => Chain q ∧ q.blind ≤ J

/-- `dist(a_ij, W + 𝒦_i) < ε` for every lift. -/
def Within (W : S) (ε : ℝ) : Records V → Prop
  | .nil => True
  | .step q _ a _ => Within W ε q ∧ ∀ j, Metric.infDist (a j) (W ⊔ q.blind : S) < ε

end Records

open Records

/-- The paper's `𝓛_k(U)`: for every `ε > 0` some model `W ⊇ U` with `h(W) ≤ k` has
`dist(a_ij, W + 𝒦_i) < ε` for all `i, j`. -/
def PaperFit (R : Records V) (U : S) (k : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ W : S, U ≤ W ∧ load W R.blind ≤ k ∧ Within W ε R

theorem toPanel_blind (R : Records V) : (toPanel R).blind = R.blind := by
  cases R <;> rfl

theorem legal_iff (R : Records V) : (toPanel R).Legal ↔ R.Chain := by
  induction R with
  | nil => exact Iff.rfl
  | step q n a J ih =>
    simp only [toPanel, Legal, Chain, ih, toPanel_blind]
    exact ⟨fun h => ⟨h.1, h.2.2.2⟩, fun h =>
      ⟨h.1, le_sup_left.trans le_sup_left, le_sup_right.trans le_sup_left, h.2⟩⟩

theorem lifts_finite (R : Records V) : R.lifts.Finite := by
  induction R with
  | nil => exact Set.finite_empty
  | step q n a J ih => exact ih.union (Set.finite_range a)

theorem data_le (R : Records V) (l : (toPanel R).Legal) :
    (toPanel R).data ≤ Submodule.span ℝ R.lifts ⊔ R.blind := by
  induction R with
  | nil => exact bot_le
  | step q n a J ih =>
    have b : q.blind ≤ J := by
      have := l.2.2.2
      rwa [toPanel_blind] at this
    change (toPanel q).data ⊔ q.blind ⊔ Submodule.span ℝ (Set.range a) ≤
      Submodule.span ℝ (q.lifts ∪ Set.range a) ⊔ J
    have s1 : Submodule.span ℝ q.lifts ≤ Submodule.span ℝ (q.lifts ∪ Set.range a) :=
      Submodule.span_mono Set.subset_union_left
    have s2 : Submodule.span ℝ (Set.range a) ≤ Submodule.span ℝ (q.lifts ∪ Set.range a) :=
      Submodule.span_mono Set.subset_union_right
    refine sup_le (sup_le ((ih l.1).trans (sup_le_sup s1 b)) (b.trans le_sup_right))
      (s2.trans le_sup_left)

/-- The span of the current level, together with `U`, lies in the span of all lifts plus
`𝒦_i + U`. -/
theorem level_le (q : Records V) (l : (toPanel q).Legal) (n : ℕ) (a : Fin n → V) (U : S) :
    (toPanel q).data ⊔ q.blind ⊔ Submodule.span ℝ (Set.range a) ⊔ U ≤
      Submodule.span ℝ (q.lifts ∪ Set.range a) ⊔ (q.blind ⊔ U) := by
  have s1 : Submodule.span ℝ q.lifts ≤ Submodule.span ℝ (q.lifts ∪ Set.range a) :=
    Submodule.span_mono Set.subset_union_left
  have s2 : Submodule.span ℝ (Set.range a) ≤ Submodule.span ℝ (q.lifts ∪ Set.range a) :=
    Submodule.span_mono Set.subset_union_right
  refine sup_le (sup_le (sup_le ((data_le q l).trans (sup_le_sup s1 le_sup_left)) ?_)
    (s2.trans le_sup_left)) (le_sup_right.trans le_sup_right)
  exact le_sup_left.trans le_sup_right

theorem exists_near {x : V} {M : S} {ε : ℝ} (h : Metric.infDist x (M : Set V) < ε) :
    ∃ w ∈ M, dist x w < ε :=
  (Metric.infDist_lt_iff ⟨0, M.zero_mem⟩).mp h

/-- Every lift is within `ε` of `W + 𝒦` for the last kernel `𝒦`. -/
theorem within_lifts (R : Records V) (l : (toPanel R).Legal) {W : S} {ε : ℝ}
    (h : Within W ε R) : ∀ v ∈ R.lifts, ∃ w ∈ W ⊔ R.blind, dist v w < ε := by
  induction R with
  | nil => exact fun _ m => False.elim m
  | step q n a J ih =>
    have b : q.blind ≤ J := by
      have := l.2.2.2
      rwa [toPanel_blind] at this
    rintro v (m | ⟨j, rfl⟩)
    · obtain ⟨w, hw, d⟩ := ih l.1 h.1 v m
      exact ⟨w, sup_le_sup_left b W hw, d⟩
    · obtain ⟨w, hw, d⟩ := exists_near (h.2 j)
      exact ⟨w, sup_le_sup_left b W hw, d⟩

/-- A combination of lifts is approximated with a constant depending only on the
combination. -/
theorem approx {L : Set V} {N : S} {v : V} (hv : v ∈ Submodule.span ℝ L ⊔ N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : S) (ε : ℝ), N ≤ M →
      (∀ l ∈ L, ∃ w ∈ M, dist l w < ε) → ∃ w ∈ M, dist v w ≤ C * ε := by
  obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨n, f, g, rfl⟩ := Submodule.mem_span_set'.mp hs
  refine ⟨∑ i, |f i|, Finset.sum_nonneg fun i _ => abs_nonneg _, fun M ε hN near => ?_⟩
  choose w hw hd using fun i => near (g i) (g i).2
  refine ⟨∑ i, f i • w i + t, M.add_mem (M.sum_mem fun i _ => M.smul_mem _ (hw i)) (hN ht), ?_⟩
  rw [dist_add_right, dist_eq_norm, ← Finset.sum_sub_distrib]
  calc ‖∑ i, (f i • (g i : V) - f i • w i)‖ ≤ ∑ i, ‖f i • (g i : V) - f i • w i‖ :=
        norm_sum_le _ _
    _ = ∑ i, |f i| * dist (g i : V) (w i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← smul_sub, norm_smul, Real.norm_eq_abs, dist_eq_norm]
    _ ≤ ∑ i, |f i| * ε :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hd i).le (abs_nonneg _)
    _ = (∑ i, |f i|) * ε := by rw [Finset.sum_mul]

/-- Approximating the lifts at a small enough tolerance approximates any finite test set. -/
theorem eventually_close (R : Records V) (l : (toPanel R).Legal) (U : S)
    {F : Set V} (hf : F.Finite) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ W : S, U ≤ W → Within W ε R → Close F δ U W (toPanel R) := by
  induction R with
  | nil => exact Eventually.of_forall fun _ _ _ _ => trivial
  | step q n a J ih =>
    have key : ∀ v ∈ F, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ W : S, U ≤ W →
        Within W ε (.step q n a J) →
        v ∈ (toPanel q).data ⊔ q.blind ⊔ Submodule.span ℝ (Set.range a) ⊔ U →
        ∃ w ∈ W ⊔ q.blind, dist w v < δ := by
      intro v _
      by_cases hv : v ∈ (toPanel q).data ⊔ q.blind ⊔ Submodule.span ℝ (Set.range a) ⊔ U
      · obtain ⟨C, C0, hC⟩ := approx (level_le q l.1 n a U hv)
        have t : Tendsto (fun ε : ℝ => C * ε) (𝓝 0) (𝓝 0) := by
          simpa using (continuous_const.mul continuous_id : Continuous fun ε : ℝ => C * ε).tendsto 0
        have small : ∀ᶠ ε in 𝓝[>] (0 : ℝ), C * ε < δ :=
          (t.eventually_lt_const hδ).filter_mono nhdsWithin_le_nhds
        filter_upwards [small] with ε hε W u w _
        have near : ∀ x ∈ q.lifts ∪ Set.range a, ∃ y ∈ W ⊔ q.blind, dist x y < ε := by
          rintro x (m | ⟨j, rfl⟩)
          · exact within_lifts q l.1 w.1 x m
          · exact exists_near (w.2 j)
        obtain ⟨y, hy, d⟩ := hC (W ⊔ q.blind) ε (sup_le (le_sup_right) (u.trans le_sup_left)) near
        exact ⟨y, hy, by rw [dist_comm]; exact d.trans_lt hε⟩
      · exact Eventually.of_forall fun _ _ _ _ m => absurd m hv
    filter_upwards [ih l.1, (eventually_all_finite hf).mpr key] with ε h1 h2 W u w
    refine ⟨h1 W u w.1, ?_⟩
    rw [toPanel_blind]
    exact fun v hvF hvE => h2 v hvF W u w hvE

/-- Approximating a test set that contains the lifts approximates the lifts. -/
theorem within_of_close (R : Records V) {F : Set V} (hF : R.lifts ⊆ F) {U W : S} {ε : ℝ}
    (h : Close F ε U W (toPanel R)) : Within W ε R := by
  induction R with
  | nil => trivial
  | step q n a J ih =>
    refine ⟨ih (Set.subset_union_left.trans hF) h.1, fun j => ?_⟩
    have m : a j ∈ (toPanel q).data ⊔ q.blind ⊔ Submodule.span ℝ (Set.range a) ⊔ U :=
      (le_sup_right.trans le_sup_left :
        Submodule.span ℝ (Set.range a) ≤ (toPanel q).data ⊔ q.blind ⊔
          Submodule.span ℝ (Set.range a) ⊔ U) (Submodule.subset_span ⟨j, rfl⟩)
    obtain ⟨w, hw, d⟩ := h.2 (a j) (hF (Set.subset_union_right ⟨j, rfl⟩)) m
    rw [toPanel_blind] at hw
    exact (Metric.infDist_le_dist_of_mem hw).trans_lt (by rwa [dist_comm])

/-- Fits by records and by test sets agree, for any extra condition `P` on the model. -/
theorem fit_iff (R : Records V) (l : (toPanel R).Legal) (U : S) (P : S → Prop) :
    (∀ ε : ℝ, 0 < ε → ∃ W : S, U ≤ W ∧ P W ∧ Within W ε R) ↔
    (∀ F : Set V, F.Finite → ∀ δ : ℝ, 0 < δ →
      ∃ W : S, U ≤ W ∧ P W ∧ Close F δ U W (toPanel R)) := by
  constructor
  · intro h F hf δ hδ
    obtain ⟨ε, hε, ε0⟩ :=
      ((eventually_close R l U hf hδ).and (self_mem_nhdsWithin : Set.Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
    obtain ⟨W, u, p, w⟩ := h ε ε0
    exact ⟨W, u, p, hε W u w⟩
  · intro h ε ε0
    obtain ⟨W, u, p, c⟩ := h R.lifts (lifts_finite R) ε ε0
    exact ⟨W, u, p, within_of_close R subset_rfl c⟩

/-- The paper's definition is the one used by the Lean modules of Section 8. -/
theorem paperFit_iff (R : Records V) (l : (toPanel R).Legal) (U : S) (k : ℕ) :
    PaperFit R U k ↔ LimitFit (toPanel R) U k := by
  unfold PaperFit LimitFit
  rw [toPanel_blind]
  exact fit_iff R l U (fun W => load W R.blind ≤ k)

variable [FiniteDimensional ℝ V]

/-- Theorem `thm:frozen` for the paper's definition: `h(U) ≤ k` and, at every level,
`dim (E_i + U) + h_i(U) ≤ d + k + dim 𝒦_i`, where `d = controls R.blind`. -/
theorem paper_frozen_iff (R : Records V) (l : (toPanel R).Legal) (U : S) (k : ℕ) :
    PaperFit R U k ↔ load U R.blind ≤ k ∧ Checks U (controls R.blind + k) (toPanel R) := by
  rw [paperFit_iff R l, frozen_iff _ l, toPanel_blind]

/-- With `U = 0`: the panel fits with hidden dimension `k` exactly when
`dim E_i ≤ d + k + dim 𝒦_i` at every level. -/
theorem paper_panel_iff (R : Records V) (l : (toPanel R).Legal) (k : ℕ) :
    PaperFit R ⊥ k ↔ Corners (controls R.blind + k) (toPanel R) := by
  rw [paperFit_iff R l, panel_iff _ l, toPanel_blind]

/-- Corollary `cor:point` for the paper's definition. -/
theorem paper_point_iff (R : Records V) (l : (toPanel R).Legal) (k : ℕ) (v : V)
    (h : v ∉ R.blind) :
    PaperFit R (Submodule.span ℝ {v}) k ↔
      PaperFit R ⊥ k ∧ v ∈ frontier (controls R.blind + k) (toPanel R) := by
  rw [paperFit_iff R l, paperFit_iff R l, point_iff _ l k v (by rwa [toPanel_blind]),
    toPanel_blind]

/-- Corollary `cor:point`, second sentence, for the paper's definition. -/
theorem paper_extra_room (R : Records V) (l : (toPanel R).Legal) (k : ℕ)
    (fit : PaperFit R ⊥ k) (v : V) (h : v ∉ R.blind) :
    PaperFit R (Submodule.span ℝ {v}) (k + 1) := by
  rw [paperFit_iff R l] at fit ⊢
  exact extra_room _ l k fit v (by rwa [toPanel_blind])

/-- Theorem `thm:coverage` at every positive precision for the paper's definition: fitting
models with full coverage `W + J = 𝒱` exist at every tolerance exactly when the conditions of
Theorem `thm:frozen` hold and `rk Q + dim (U ∩ J) ≤ d + k` (`controls J = rk Q`). -/
theorem paper_coverage_iff (R : Records V) (l : (toPanel R).Legal) (U J : S)
    (j : J ≤ R.blind) (k : ℕ) :
    (∀ ε : ℝ, 0 < ε → ∃ W : S, U ≤ W ∧ load W R.blind ≤ k ∧ W ⊔ J = ⊤ ∧ Within W ε R) ↔
    (load U R.blind ≤ k ∧ Checks U (controls R.blind + k) (toPanel R)) ∧
      controls J + load U J ≤ controls R.blind + k := by
  have e := fit_iff R l U (fun W => load W R.blind ≤ k ∧ W ⊔ J = ⊤)
  simp only [and_assoc] at e
  have c := limit_coverage_iff (toPanel R) l U J (by rwa [toPanel_blind]) k
  rw [toPanel_blind] at c
  rw [e, ← c]
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => exists_congr fun _ => and_congr_right fun _ =>
      and_congr_right fun _ => and_comm

omit [FiniteDimensional ℝ V] in
/-- Two lifts of the same record differ by an element of `𝒦_i`, so they have the same
distance to `W + 𝒦_i`. -/
theorem infDist_lift (M : S) {a a' : V} (h : a' - a ∈ M) :
    Metric.infDist a' (M : Set V) = Metric.infDist a (M : Set V) := by
  have ne : (M : Set V).Nonempty := ⟨0, M.zero_mem⟩
  have one : ∀ x y : V, x - y ∈ M → ∀ r, Metric.infDist y (M : Set V) < r →
      Metric.infDist x (M : Set V) < r := by
    intro x y hxy r hr
    obtain ⟨w, hw, d⟩ := (Metric.infDist_lt_iff ne).mp hr
    refine (Metric.infDist_lt_iff ne).mpr ⟨w + (x - y), M.add_mem hw hxy, ?_⟩
    have e : dist x (w + (x - y)) = dist y w := by
      rw [dist_eq_norm, dist_eq_norm]; congr 1; abel
    rwa [e]
  have h' : a - a' ∈ M := by rw [← neg_sub]; exact M.neg_mem h
  exact le_antisymm (le_of_forall_lt' fun r hr => one a' a h r hr)
    (le_of_forall_lt' fun r hr => one a a' h' r hr)

end Ceiling.AppB.Fit
