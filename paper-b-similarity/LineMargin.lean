import Margin
import Intervals

/-!
# Intervals on the line, and rankings at arbitrary bounds

* `alternate_lower`, `alternate_plane_iff`, `alternate_line_iff`: the first half of
  `thm:margin`. For strictly alternating ordinary gaps the minimum label half range is
  `H_* = ∑ (t_i |D_i| + t_{i+1} |D_{i+1}|) / (t_{i+1} - t_i)`, attained by exact planar
  records, and the same formula holds for intervals on the line of common half width `H`,
  all containing zero.
* `margin_line_lower`, `margin_line_attained`: the second half of `thm:margin` for intervals on
  the line: the optimal margin is `γ_*(t, H)`.
* `planar_orders`, `interval_orders`: `cor:orders` on a grid of bounds `L_j ≥ 1`;
  `orders_bounds`, `interval_orders_bounds`: the same at arbitrary distinct positive bounds,
  after changing distance units.
-/
namespace VCC.Free
noncomputable section
open Finset Budget VCC VCC.Realization

/-- The radius formula `eq:radius` for interval data `[lo i, hi i]` at sites `x` and bound `L`. -/
def panelRadius {X I : Type*} [PseudoMetricSpace X] [Fintype I] [Nonempty I]
    (x : I → X) (lo hi : I → ℝ) (L : ℝ) (q : X) : ℝ :=
  ((Finset.univ.inf' univ_nonempty fun i => hi i + L * dist (x i) q) -
    (Finset.univ.sup' univ_nonempty fun i => lo i - L * dist (x i) q)) / 2

theorem panelRadius_eq {X I : Type*} [PseudoMetricSpace X] [Fintype I] [Nonempty I]
    (x : I → X) (lo hi : I → ℝ) {L : ℝ} (hL : 0 ≤ L) (q : X) :
    panelRadius x lo hi L q = ({ x := x, lo := lo, hi := hi, L := L, nonneg := hL } : Panel I X).radius q :=
  rfl

/-- Changing distance units: scaling all positions by `c > 0` turns bound `L` into `L c`. -/
theorem panelRadius_scale {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]
    [Nonempty I] (x : I → E) (lo hi : I → ℝ) (L : ℝ) (q : E) {c : ℝ} (hc : 0 < c) :
    panelRadius (fun i => c • x i) lo hi L (c • q) = panelRadius x lo hi (L * c) q := by
  unfold panelRadius
  have e (i : I) : dist (c • x i) (c • q) = c * dist (x i) q := by
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hc]
  simp only [e, mul_assoc]

/-- Interval radii on the line are exact radii of the centers plus the half width. -/
theorem measured_radius {I : Type*} [Fintype I] [Nonempty I] (x y : I → ℝ) (q H : ℝ) {t : ℝ}
    (ht : 0 < t) : (measured x y H t).radius q = (exactData x y t).radius q + H := by
  have h := measured_eq x y q H t
  unfold profile at h
  have e : t * (measured x y H t).radius q = t * ((exactData x y t).radius q + H) := by
    rw [h]
    ring
  exact mul_left_cancel₀ ht.ne' e

/-! ### The minimum label half range for alternating gaps -/

/-- `H_*` of `eq:alternate`. -/
def Hstar (t d : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range (n+1), (t i * |d i| + t (i+1) * |d (i+1)|) / (t (i+1) - t i)

/-- `thm:margin`: every exact sample in any pseudometric space realizing strictly alternating
gaps has label half range at least `H_*`. -/
theorem alternate_lower {X I : Type*} [PseudoMetricSpace X] [Fintype I] [Nonempty I]
    {n : ℕ} {t d : ℕ → ℝ} {H : ℝ} (ht : ∀ i ≤ n, t i < t (i+1)) (hp : ∀ i ≤ n+1, 0 < t i)
    (x : I → X) (y : I → ℝ) (q : Fin 2 → X) (hy : ∀ a b, y b - y a ≤ 2 * H)
    (hgap : ∀ j ≤ n+1, (exactData x y (t j)).radius (q 0) -
      (exactData x y (t j)).radius (q 1) = d j)
    (hd : changes d n) : Hstar t d n ≤ H := by
  rw [Hstar, ← exact_alternation ht hp hd]
  exact universal_lower ht hp x y q hy (gap_matches x y q hgap)

/-- `thm:margin`, exact planar labels: strictly alternating gaps are realizable with labels in
`[-H, H]` exactly when `H_* ≤ H`; the minimum label half range is `H_*`. -/
theorem alternate_plane_iff {n : ℕ} {t d : ℕ → ℝ} {H : ℝ} (ht : ∀ i ≤ n, t i < t (i+1))
    (hp : ∀ i ≤ n+1, 0 < t i ∧ t i ≤ 1) (hd : changes d n) :
    Hstar t d n ≤ H ↔ ∃ (x : Index 1 n → Plane) (q : Fin 2 → Plane),
      (∀ i, |x i 0| ≤ H) ∧
      (∀ i ≤ n+1, (exactData x (fun a => x a 0) (t i)).Fits (fun z => z 0)) ∧
      ∀ j ≤ n+1, (exactData x (fun a => x a 0) (t j)).radius (q 0) -
        (exactData x (fun a => x a 0) (t j)).radius (q 1) = d j := by
  have hp' : ∀ i ≤ n+1, 0 < t i := fun i hi => (hp i hi).1
  constructor
  · intro h
    rw [Hstar, ← exact_alternation ht hp' hd] at h
    obtain ⟨x, q, hx, _, hf, hm⟩ := (plane_iff ht hp).mp h
    exact ⟨x, q, hx, hf, matches_gap hp' x _ q hm⟩
  · rintro ⟨x, q, hx, _, hg⟩
    apply alternate_lower ht hp' x (fun a => x a 0) q _ hg hd
    intro a b
    linarith [(abs_le.mp (hx a)).1, (abs_le.mp (hx b)).2]

/-- Gaps of interval radii on the line from a relative table of two rows. -/
theorem line_gap {I : Type*} [Fintype I] [Nonempty I] {n : ℕ} {t d : ℕ → ℝ} {H : ℝ}
    (hp : ∀ i ≤ n+1, 0 < t i) (x y : I → ℝ) (q : Fin 2 → ℝ) (b : ℕ → ℝ)
    (hb : ∀ g j, j ≤ n+1 → t j * (measured x y H (t j)).radius (q g) = two (raw t d) g j - b j) :
    ∀ j ≤ n+1, (measured x y H (t j)).radius (q 0) - (measured x y H (t j)).radius (q 1) = d j := by
  intro j hj
  have h0 := hb 0 j hj
  have h1 := hb 1 j hj
  simp only [two, raw, Fin.val_zero, Fin.val_one, if_true, one_ne_zero, if_false] at h0 h1
  have e : t j * ((measured x y H (t j)).radius (q 0) - (measured x y H (t j)).radius (q 1)) =
      t j * d j := by
    rw [mul_sub]
    linarith only [h0, h1]
  exact mul_left_cancel₀ (hp j hj).ne' e

/-- `thm:margin`, intervals on the line: strictly alternating gaps are realizable by intervals of
common half width `H` on the line, all containing zero, exactly when `H_* ≤ H`. -/
theorem alternate_line_iff {n : ℕ} {t d : ℕ → ℝ} {H : ℝ} (ht : ∀ i ≤ n, t i < t (i+1))
    (hp : ∀ i ≤ n+1, 0 < t i ∧ t i ≤ 1) (hd : changes d n) :
    Hstar t d n ≤ H ↔ ∃ (x y : Index 1 n → ℝ) (q : Fin 2 → ℝ),
      (∀ i, |y i| ≤ H) ∧ (∀ z, (measured x y H z).Fits (fun _ => 0)) ∧
      ∀ j ≤ n+1, (measured x y H (t j)).radius (q 0) -
        (measured x y H (t j)).radius (q 1) = d j := by
  have hp' : ∀ i ≤ n+1, 0 < t i := fun i hi => (hp i hi).1
  constructor
  · intro h
    rw [Hstar, ← exact_alternation ht hp' hd] at h
    obtain ⟨x, y, q, b, hy, hf, hb⟩ := (line_iff ht hp).mp h
    exact ⟨x, y, q, hy, hf, line_gap hp' x y q b hb⟩
  · rintro ⟨x, y, q, hy, _, hg⟩
    apply alternate_lower ht hp' x y q _ _ hd
    · intro a b
      linarith [(abs_le.mp (hy a)).1, (abs_le.mp (hy b)).2]
    · intro j hj
      have := hg j hj
      rw [measured_radius x y (q 0) H (hp' j hj), measured_radius x y (q 1) H (hp' j hj)] at this
      linarith

/-- `thm:margin`, margin for intervals on the line: intervals of common half width `H`, all
containing zero, realizing strictly alternating gaps of magnitude at least `γ` force
`γ ∑ (t_{i+1} + t_i) / (t_{i+1} - t_i) ≤ H`. -/
theorem margin_line_lower {I : Type*} [Fintype I] [Nonempty I] {n : ℕ} {t d : ℕ → ℝ} {H γ : ℝ}
    (ht : ∀ i ≤ n, t i < t (i+1)) (hp : ∀ i ≤ n+1, 0 < t i) (x y : I → ℝ) (q : Fin 2 → ℝ)
    (hy : ∀ i, |y i| ≤ H)
    (hgap : ∀ j ≤ n+1, (measured x y H (t j)).radius (q 0) -
      (measured x y H (t j)).radius (q 1) = d j)
    (hd : changes d n) (hγ : ∀ j ≤ n+1, γ ≤ |d j|) : γ * denom t n ≤ H := by
  apply margin_lower ht hp x y q _ _ hd hγ
  · intro a b
    linarith [(abs_le.mp (hy a)).1, (abs_le.mp (hy b)).2]
  · intro j hj
    have := hgap j hj
    rw [measured_radius x y (q 0) H (hp j hj), measured_radius x y (q 1) H (hp j hj)] at this
    linarith

/-- `thm:margin`, margin for intervals on the line: `γ_*(t, H)` is attained by `4 (n+1)` interval
records of common half width `H`, all containing zero. -/
theorem margin_line_attained {n : ℕ} {t : ℕ → ℝ} {H : ℝ} (ht : ∀ i ≤ n, t i < t (i+1))
    (hp : ∀ i ≤ n+1, 0 < t i ∧ t i ≤ 1) (hH : 0 < H) :
    ∃ (x y : Index 1 n → ℝ) (q : Fin 2 → ℝ),
      (∀ i, |y i| ≤ H) ∧ (∀ z, (measured x y H z).Fits (fun _ => 0)) ∧
      changes (fun j => (-1:ℝ)^j * gammaStar t n H) n ∧
      ∀ j ≤ n+1, (measured x y H (t j)).radius (q 0) -
        (measured x y H (t j)).radius (q 1) = (-1:ℝ)^j * gammaStar t n H := by
  have hp' : ∀ i ≤ n+1, 0 < t i := fun i hi => (hp i hi).1
  have hD := denom_pos ht hp'
  have hγ : 0 < gammaStar t n H := div_pos hH hD
  have hd := alternating_changes hγ n
  have hS : Hstar t (fun j => (-1:ℝ)^j * gammaStar t n H) n ≤ H := by
    rw [Hstar, ← exact_alternation ht hp' hd, alternating_cost ht hp' hγ, gammaStar,
      div_mul_cancel₀ _ hD.ne']
  obtain ⟨x, y, q, hy, hf, hg⟩ := (alternate_line_iff ht hp hd).mp hS
  exact ⟨x, y, q, hy, hf, hd, hg⟩

/-! ### Rankings at prescribed bounds (`cor:orders`) -/

theorem scale_cost {m n : ℕ} (t : ℕ → ℝ) (σ : Fin (m+1) → ℕ → ℝ) {l : ℝ} (hl : 0 ≤ l) :
    cost (slopes t (fun g j => l * σ g j)) n = l * cost (slopes t σ) n := by
  have e : slopes t (fun g j => l * σ g j) = fun g i => l * slopes t σ g i + (fun _ => (0:ℝ)) i := by
    funext g i
    simp only [slopes, slope, add_zero]
    ring
  rw [e, cost_affine _ hl]

theorem small_scale {m n : ℕ} (t : ℕ → ℝ) (σ : Fin (m+1) → ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ l : ℝ, 0 < l ∧ cost (slopes t (fun g j => l * σ g j)) n ≤ ε := by
  have hC : 0 ≤ cost (slopes t σ) n := by
    have h := shift_bounds (slopes t σ) 0 (le_refl n)
    exact h.1.trans h.2
  refine ⟨ε / (cost (slopes t σ) n + 1), div_pos hε (by linarith), ?_⟩
  rw [scale_cost t σ (div_pos hε (by linarith)).le, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
  nlinarith

theorem order_of_table {r r' a a' b t l : ℝ} (ht : 0 < t) (hl : 0 < l)
    (h : t * r = l * a - b) (h' : t * r' = l * a' - b) : r ≤ r' ↔ a ≤ a' := by
  constructor
  · intro hr
    have := mul_le_mul_of_nonneg_left hr ht.le
    have : l * a ≤ l * a' := by linarith
    exact le_of_mul_le_mul_left this hl
  · intro ha
    have := mul_le_mul_of_nonneg_left ha hl.le
    have : t * r ≤ t * r' := by linarith
    exact le_of_mul_le_mul_left this ht

/-- `cor:orders` on a grid of bounds `L_j = 1 / t_j ≥ 1`: any table of scores, hence any list
of weak rankings, is realized by exact planar labels of arbitrarily small half range `ε`. -/
theorem planar_orders {m n : ℕ} {t : ℕ → ℝ} (ht : ∀ i ≤ n, t i < t (i+1))
    (hp : ∀ i ≤ n+1, 0 < t i ∧ t i ≤ 1) (σ : Fin (m+1) → ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (x : Index m n → Plane) (q : Fin (m+1) → Plane), (∀ i, |x i 0| ≤ ε) ∧
      (∀ i ≤ n+1, (exactData x (fun a => x a 0) (t i)).Fits (fun z => z 0)) ∧
      ∀ g h j, j ≤ n+1 → ((exactData x (fun a => x a 0) (t j)).radius (q g) ≤
        (exactData x (fun a => x a 0) (t j)).radius (q h) ↔ σ g j ≤ σ h j) := by
  obtain ⟨l, hl, hc⟩ := small_scale (n := n) t σ hε
  obtain ⟨x, q, hx, _, hf, b, hb⟩ := (plane_iff ht hp).mp hc
  exact ⟨x, q, hx, hf, fun g h j hj => order_of_table (hp j hj).1 hl (hb g j hj) (hb h j hj)⟩

/-- `cor:orders` for intervals on a grid of bounds `L_j = 1 / t_j ≥ 1`: intervals of any
prescribed common half width `W > 0` on the line, all containing zero, realize any table of
scores. -/
theorem interval_orders {m n : ℕ} {t : ℕ → ℝ} (ht : ∀ i ≤ n, t i < t (i+1))
    (hp : ∀ i ≤ n+1, 0 < t i ∧ t i ≤ 1) (σ : Fin (m+1) → ℕ → ℝ) {W : ℝ} (hW : 0 < W) :
    ∃ (x y : Index m n → ℝ) (q : Fin (m+1) → ℝ), (∀ i, |y i| ≤ W) ∧
      (∀ z, (measured x y W z).Fits (fun _ => 0)) ∧
      ∀ g h j, j ≤ n+1 → ((measured x y W (t j)).radius (q g) ≤
        (measured x y W (t j)).radius (q h) ↔ σ g j ≤ σ h j) := by
  obtain ⟨l, hl, hc⟩ := small_scale (n := n) t σ hW
  obtain ⟨x, y, q, b, hy, hf, hb⟩ := (line_iff ht hp).mp hc
  exact ⟨x, y, q, hy, hf, fun g h j hj => order_of_table (hp j hj).1 hl (hb g j hj) (hb h j hj)⟩

theorem bounds_grid {n : ℕ} {L : ℕ → ℝ} (hL : ∀ i ≤ n, L (i+1) < L i) (hpos : 0 < L (n+1)) :
    (∀ j ≤ n+1, L (n+1) ≤ L j) ∧
    (∀ i ≤ n, L (n+1) / L i < L (n+1) / L (i+1)) ∧
    (∀ j ≤ n+1, 0 < L (n+1) / L j ∧ L (n+1) / L j ≤ 1) := by
  have hle (j : ℕ) (hj : j ≤ n+1) : L (n+1) ≤ L j := by
    have := grid_mono (t := fun i => -L i) (fun i hi => neg_lt_neg (hL i hi)) hj le_rfl
    simpa using this
  have hLp (j : ℕ) (hj : j ≤ n+1) : 0 < L j := hpos.trans_le (hle j hj)
  refine ⟨hle, fun i hi => ?_, fun j hj => ⟨div_pos hpos (hLp j hj), ?_⟩⟩
  · exact div_lt_div_of_pos_left hpos (hLp (i+1) (by omega)) (hL i hi)
  · rw [div_le_one (hLp j hj)]
    exact hle j hj

/-- `cor:orders` at arbitrary distinct positive bounds `L 0 > L 1 > ⋯ > L (n+1) > 0`: any table
of scores is realized by exact planar labels of half range at most `ε`, compatible at every
prescribed bound, after changing distance units. -/
theorem orders_bounds {m n : ℕ} (L : ℕ → ℝ) (hL : ∀ i ≤ n, L (i+1) < L i) (hpos : 0 < L (n+1))
    (σ : Fin (m+1) → ℕ → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (x : Index m n → Plane) (y : Index m n → ℝ) (q : Fin (m+1) → Plane),
      (∀ i, |y i| ≤ ε) ∧ (∀ j ≤ n+1, ∀ a b, y a ≤ y b + L j * dist (x a) (x b)) ∧
      ∀ g h j, j ≤ n+1 → (panelRadius x y y (L j) (q g) ≤ panelRadius x y y (L j) (q h) ↔
        σ g j ≤ σ h j) := by
  obtain ⟨hle, hinc, hgrid⟩ := bounds_grid hL hpos
  obtain ⟨x, q, hx, hf, hord⟩ := planar_orders hinc hgrid σ hε
  set c := 1 / L (n+1) with hcdef
  have hc : 0 < c := one_div_pos.mpr hpos
  have hLc (j : ℕ) (hj : j ≤ n+1) : L j * c = (max (L (n+1) / L j) 0)⁻¹ := by
    rw [max_eq_left (hgrid j hj).1.le, inv_div, hcdef]
    ring
  refine ⟨fun i => c • x i, fun i => x i 0, fun g => c • q g, hx, fun j hj a b => ?_,
    fun g h j hj => ?_⟩
  · have hcomp := Panel.necessary _ (hf j hj) a b
    change x a 0 ≤ x b 0 + (max (L (n+1) / L j) 0)⁻¹ * dist (x a) (x b) at hcomp
    rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hc, ← mul_assoc, hLc j hj]
    exact hcomp
  · rw [panelRadius_scale _ _ _ _ _ hc, panelRadius_scale _ _ _ _ _ hc, hLc j hj]
    exact hord g h j hj

/-- `cor:orders` for intervals at arbitrary distinct positive bounds: intervals on the line of
any prescribed common half width `W > 0`, all containing zero, realize any table of scores,
after changing distance units. -/
theorem interval_orders_bounds {m n : ℕ} (L : ℕ → ℝ) (hL : ∀ i ≤ n, L (i+1) < L i)
    (hpos : 0 < L (n+1)) (σ : Fin (m+1) → ℕ → ℝ) {W : ℝ} (hW : 0 < W) :
    ∃ (x y : Index m n → ℝ) (q : Fin (m+1) → ℝ),
      (∀ i, y i - W ≤ 0 ∧ 0 ≤ y i + W) ∧
      ∀ g h j, j ≤ n+1 →
        (panelRadius x (fun i => y i - W) (fun i => y i + W) (L j) (q g) ≤
          panelRadius x (fun i => y i - W) (fun i => y i + W) (L j) (q h) ↔ σ g j ≤ σ h j) := by
  obtain ⟨_, hinc, hgrid⟩ := bounds_grid hL hpos
  obtain ⟨x, y, q, hy, _, hord⟩ := interval_orders hinc hgrid σ hW
  set c := 1 / L (n+1) with hcdef
  have hc : 0 < c := one_div_pos.mpr hpos
  have hLc (j : ℕ) (hj : j ≤ n+1) : L j * c = (max (L (n+1) / L j) 0)⁻¹ := by
    rw [max_eq_left (hgrid j hj).1.le, inv_div, hcdef]
    ring
  refine ⟨fun i => c • x i, y, fun g => c • q g, fun i => ?_, fun g h j hj => ?_⟩
  · obtain ⟨h1, h2⟩ := abs_le.mp (hy i)
    constructor <;> linarith
  · rw [panelRadius_scale _ _ _ _ _ hc, panelRadius_scale _ _ _ _ _ hc, hLc j hj]
    exact hord g h j hj

end
end VCC.Free
