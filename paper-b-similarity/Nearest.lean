import Steps

/-!
# Prescribed nearest distances

Theorem `thm:nearest` of the paper. Besides a relative table `w` on the grid
`t 0 < ⋯ < t (n+1) = 1` we prescribe, for every query, the distance `ρ g` to its
nearest record. The grid is extended by `τ 0 = 0` and the table by the column `ρ`.
An exact sample with these nearest distances, this relative table and label half range
at most `H` exists exactly when the extended cost is at most `H` and every drop `E_g` of
the least corrected profile is at most `ρ g`.

* `nearest_lower`: necessity, for exact samples in any pseudometric space;
* `anchored_lift`: supporting lines without vertical translation;
* `nearest_iff`: the equivalence, with `2 (m+1) (n+2)` planar records;
* `equal_rankings`: equal nearest distances still allow every list of weak rankings;
* `fixed_gap_*`: the two-row example with constant normalized scores `0, A`.
-/
namespace VCC.Free
noncomputable section
open Finset Budget VCC VCC.Realization

variable {G : Type*}

/-- The grid with `0` prepended: `τ = (0, t 0, t 1, …)`. -/
def ext (t : ℕ → ℝ) (j : ℕ) : ℝ := if j = 0 then 0 else t (j-1)

/-- The table with the prescribed nearest distances as a new first column. -/
def anchored (ρ : G → ℝ) (w : G → ℕ → ℝ) (g : G) (j : ℕ) : ℝ :=
  if j = 0 then ρ g else w g (j-1)

/-- Row slopes on the extended grid. -/
def eslopes (t : ℕ → ℝ) (ρ : G → ℝ) (w : G → ℕ → ℝ) : G → ℕ → ℝ :=
  slopes (ext t) (anchored ρ w)

/-- A query `q` has nearest record at distance exactly `r`. -/
def IsNearest {X I : Type*} [PseudoMetricSpace X] (x : I → X) (q : X) (r : ℝ) : Prop :=
  (∀ a, r ≤ dist (x a) q) ∧ ∃ a, dist (x a) q = r

theorem ext_zero (t : ℕ → ℝ) : ext t 0 = 0 := rfl

theorem ext_succ (t : ℕ → ℝ) (j : ℕ) : ext t (j+1) = t j := by simp [ext]

theorem anchored_zero (ρ : G → ℝ) (w : G → ℕ → ℝ) (g : G) : anchored ρ w g 0 = ρ g := rfl

theorem anchored_succ (ρ : G → ℝ) (w : G → ℕ → ℝ) (g : G) (j : ℕ) :
    anchored ρ w g (j+1) = w g j := by simp [anchored]

theorem ext_strict {n : ℕ} {t : ℕ → ℝ} (ht : ∀ i ≤ n, t i < t (i+1)) (hp : 0 < t 0) :
    ∀ i ≤ n+1, ext t i < ext t (i+1) := by
  intro i hi
  cases i with
  | zero => simpa [ext_succ, ext_zero] using hp
  | succ i => rw [ext_succ, ext_succ]; exact ht i (by omega)

theorem grid_mono {n : ℕ} {t : ℕ → ℝ} (ht : ∀ i ≤ n, t i < t (i+1)) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ n+1) : t i ≤ t j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ih (by omega)).trans (ht j (by omega)).le

theorem grid_bounds {n : ℕ} {t : ℕ → ℝ} (ht : ∀ i ≤ n, t i < t (i+1)) (hp : 0 < t 0)
    (h1 : t (n+1) = 1) {j : ℕ} (hj : j ≤ n+1) : 0 < t j ∧ t j ≤ 1 :=
  ⟨hp.trans_le (grid_mono ht (Nat.zero_le j) hj), h1 ▸ grid_mono ht hj le_rfl⟩

theorem slope_mul {τ f : ℕ → ℝ} {i : ℕ} (h : τ i < τ (i+1)) :
    slope τ f i * (τ (i+1) - τ i) = f (i+1) - f i :=
  div_mul_cancel₀ _ (sub_pos.mpr h).ne'

variable [Fintype G] [Nonempty G]

/-- The extended cost `Cst_τ(U)`. -/
def acost (t : ℕ → ℝ) (ρ : G → ℝ) (w : G → ℕ → ℝ) (n : ℕ) : ℝ :=
  cost (eslopes t ρ w) (n+1)

/-- The drop `E_g = ∑ c_{gi} (τ_{i+1} - τ_i)` of the least corrected profile. -/
def drop (t : ℕ → ℝ) (ρ : G → ℝ) (w : G → ℕ → ℝ) (n : ℕ) (g : G) : ℝ :=
  ∑ i ∈ range (n+2), (shift (eslopes t ρ w) i - eslopes t ρ w g i) * (ext t (i+1) - ext t i)

/-- Necessity in `thm:nearest`, for exact samples in any pseudometric space. Compatibility
is only used at the smallest bound `1 / t (n+1)`. -/
theorem nearest_lower {X I : Type*} [PseudoMetricSpace X] [Fintype I] [Nonempty I]
    {n : ℕ} {t : ℕ → ℝ} {w : G → ℕ → ℝ} {ρ : G → ℝ} {H : ℝ}
    (ht : ∀ i ≤ n, t i < t (i+1)) (hp : 0 < t 0)
    (x : I → X) (y : I → ℝ) (q : G → X) (hy : ∀ a b, y b - y a ≤ 2 * H)
    (hc : (exactData x y (t (n+1))).Compatible)
    (hρ : ∀ g, IsNearest x (q g) (ρ g)) (h : Matches x y q t w n) :
    acost t ρ w n ≤ H ∧ ∀ g, drop t ρ w n g ≤ ρ g := by
  obtain ⟨b, hb⟩ := h
  have hτ := ext_strict ht hp
  have hpos (j : ℕ) (hj : j ≤ n+1) : 0 < t j := hp.trans_le (grid_mono ht (Nat.zero_le j) hj)
  let β : ℕ → ℝ := fun j => if j = 0 then 0 else b (j-1)
  let v : G → ℕ → ℝ := fun g j => anchored ρ w g j - β j
  have v0 (g : G) : v g 0 = ρ g := by simp [v, β, anchored_zero]
  have vs (g : G) (j : ℕ) (hj : j ≤ n+1) : v g (j+1) = profile x y (q g) (t j) := by
    simp only [v, β, anchored_succ, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    rw [hb g j hj]
  have hs (g : G) : Supported (ext t) (v g) (n+1) H := by
    obtain ⟨hlow, a₀, ha₀⟩ := hρ g
    intro i hi
    cases i with
    | zero =>
      refine ⟨0, le_rfl, ?_, ?_⟩
      · linarith only [hy a₀ a₀]
      · intro j hj
        cases j with
        | zero => simp
        | succ j =>
          rw [vs g j (by omega), v0, zero_mul, sub_zero]
          have h := pair (hpos j (by omega)) x y (q g) a₀ a₀
          rw [ha₀, sub_self, zero_div, zero_mul, sub_zero] at h
          linarith only [h]
    | succ i =>
      obtain ⟨a, c, he⟩ := active (hpos i (by omega)) x y (q g)
      refine ⟨(y c - y a)/2, ?_, by linarith only [hy a c], ?_⟩
      · have h₂ : 0 ≤ (y c - y a) * t i := by
          linarith only [he, pair (hpos i (by omega)) x y (q g) c a]
        exact div_nonneg (nonneg_of_mul_nonneg_left h₂ (hpos i (by omega))) (by norm_num)
      · intro j hj
        rw [vs g i (by omega), ext_succ]
        cases j with
        | zero =>
          rw [v0, ext_zero, he]
          linarith only [hlow a, hlow c]
        | succ j =>
          rw [vs g j (by omega), ext_succ, he]
          linarith only [pair (hpos j (by omega)) x y (q g) a c]
  refine ⟨necessary hτ β hs, fun g => ?_⟩
  have e (g : G) (i : ℕ) :
      slope (ext t) β i - eslopes t ρ w g i = -slope (ext t) (v g) i := by
    simp only [eslopes, slopes, slope, v]
    ring
  have hv : Valid (eslopes t ρ w) (n+1) H (slope (ext t) β) := by
    refine ⟨fun g i hi => ?_, fun g i hi => ?_⟩
    · rw [e]
      exact (support_slopes hτ (hs g)).1 i hi
    · rw [e, e]
      exact (support_slopes hτ (hs g)).2 i hi
  have hle : drop t ρ w n g ≤
      ∑ i ∈ range (n+2), (slope (ext t) β i - eslopes t ρ w g i) * (ext t (i+1) - ext t i) := by
    apply sum_le_sum
    intro i hi
    have hi' : i ≤ n+1 := Nat.le_of_lt_succ (mem_range.mp hi)
    exact mul_le_mul_of_nonneg_right (by linarith only [minimal_shift hv i hi'])
      (sub_pos.mpr (hτ i hi')).le
  have hsum : ∑ i ∈ range (n+2), (slope (ext t) β i - eslopes t ρ w g i) *
      (ext t (i+1) - ext t i) = v g 0 - v g (n+2) := by
    rw [← neg_sub, ← sum_range_sub (v g) (n+2), ← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    rw [e, neg_mul, slope_mul (hτ i (Nat.le_of_lt_succ (mem_range.mp hi)))]
  have hend : 0 ≤ v g (n+2) := by
    rw [vs g (n+1) le_rfl]
    exact mul_nonneg (hpos (n+1) le_rfl).le ((exactData x y (t (n+1))).radius_nonneg hc _)
  rw [hsum, v0] at hle
  linarith only [hle, hend]

/-- Supporting lines for the least correction, integrated from zero at `τ 0 = 0` and
without any vertical translation. -/
theorem anchored_lift {τ : ℕ → ℝ} {U : G → ℕ → ℝ} {N : ℕ} {H : ℝ}
    (hτ : ∀ i ≤ N, τ i < τ (i+1)) (h0 : τ 0 = 0) (h1 : τ (N+1) = 1)
    (hc : cost (slopes τ U) N ≤ H)
    (hd : ∀ g, ∑ i ∈ range (N+1),
      (shift (slopes τ U) i - slopes τ U g i) * (τ (i+1) - τ i) ≤ U g 0) :
    ∃ (d c : G → Fin (N+1) → ℝ),
      (∀ g k, 0 ≤ c g k ∧ c g k ≤ H ∧ c g k ≤ d g k ∧ U g 0 ≤ d g k) ∧
      (∀ g, d g 0 = U g 0) ∧
      ∀ g j, j ≤ N+1 →
        (∀ k, U g j - integral τ (shift (slopes τ U)) j ≤ d g k - c g k * τ j) ∧
        (∃ k, U g j - integral τ (shift (slopes τ U)) j = d g k - c g k * τ j) := by
  let s := slopes τ U
  let p := shift s
  let v := fun g j => U g j - integral τ p j
  let z := fun g i => p i - s g i
  have hm (g : G) : Monotone (z g) := shift_mono s g
  have inc (g : G) (i : ℕ) (hi : i ≤ N) :
      v g (i+1) - v g i = -z g i * (τ (i+1) - τ i) := by
    have eq : s g i * (τ (i+1) - τ i) = U g (i+1) - U g i := slope_mul (hτ i hi)
    simp only [v, integral, z]
    rw [sum_range_succ]
    linarith only [eq]
  have v0 (g : G) : v g 0 = U g 0 := by simp [v, integral]
  have vend (g : G) : v g (N+1) = U g 0 - ∑ i ∈ range (N+1), z g i * (τ (i+1) - τ i) := by
    have ht := sum_range_sub (v g) (N+1)
    have : ∑ i ∈ range (N+1), (v g (i+1) - v g i) =
        ∑ i ∈ range (N+1), -(z g i * (τ (i+1) - τ i)) := by
      apply sum_congr rfl
      intro i hi
      rw [inc g i (Nat.le_of_lt_succ (mem_range.mp hi)), neg_mul]
    rw [this, sum_neg_distrib, v0] at ht
    linarith only [ht]
  let a := fun g (k : Fin (N+1)) => v g k.val + z g k.val * τ k.val
  refine ⟨a, fun g k => z g k.val, ?_, ?_, ?_⟩
  · intro g k
    have he := shift_bounds s g (show k.val ≤ N by omega)
    have hb : z g k.val ≤ H := he.2.trans hc
    have hend : v g (N+1) ≤ a g k - z g k.val * τ (N+1) :=
      chord_bound τ (v g) (z g) N hτ (hm g) (inc g) k.val (by omega) (N+1) le_rfl
    have hstart : v g 0 ≤ a g k - z g k.val * τ 0 :=
      chord_bound τ (v g) (z g) N hτ (hm g) (inc g) k.val (by omega) 0 (Nat.zero_le _)
    rw [vend, h1, mul_one] at hend
    rw [v0, h0, mul_zero, sub_zero] at hstart
    refine ⟨he.1, hb, ?_, hstart⟩
    linarith only [hend, hd g]
  · intro g
    simp only [a, v0, Fin.val_zero, h0, mul_zero, add_zero]
  · intro g j hj
    constructor
    · intro k
      exact chord_bound τ (v g) (z g) N hτ (hm g) (inc g) k.val (by omega) j hj
    · obtain ⟨k, hk⟩ := knots (inc g) j hj
      exact ⟨k, hk⟩

/-- `thm:nearest`: the exact characterization, with at most `2 (m+1) (n+2)` planar records
labeled by the first coordinate. The converse holds for samples in any pseudometric space,
see `nearest_lower`. -/
theorem nearest_iff {m n : ℕ} {t : ℕ → ℝ} {w : Fin (m+1) → ℕ → ℝ} {ρ : Fin (m+1) → ℝ}
    {H : ℝ} (ht : ∀ i ≤ n, t i < t (i+1)) (hp : 0 < t 0) (h1 : t (n+1) = 1) :
    (acost t ρ w n ≤ H ∧ ∀ g, drop t ρ w n g ≤ ρ g) ↔
      ∃ (x : Index m (n+1) → Plane) (q : Fin (m+1) → Plane),
        (∀ i, |x i 0| ≤ H) ∧ (∀ g, q g 0 = 0) ∧
        (∀ i ≤ n+1, (exactData x (fun a => x a 0) (t i)).Fits (fun z => z 0)) ∧
        (∀ g, IsNearest x (q g) (ρ g)) ∧
        Matches x (fun i => x i 0) q t w n := by
  constructor
  · rintro ⟨hc, hd⟩
    have hτ := ext_strict ht hp
    obtain ⟨d, c, hok, hd0, hw⟩ := anchored_lift (U := anchored ρ w) hτ (ext_zero t)
      (by rw [ext_succ]; exact h1) hc (fun g => by rw [anchored_zero]; exact hd g)
    let R := univ.sup' univ_nonempty (fun p : Fin (m+1) × Fin (n+2) => d p.1 p.2)
    have ub (g k) : d g k ≤ R :=
      le_sup' (fun p : Fin (m+1) × Fin (n+2) => d p.1 p.2) (mem_univ (g,k))
    have hR : 0 < R + 1 := by linarith only [(hok 0 0).1, (hok 0 0).2.2.1, ub 0 0]
    let A : Layout m (n+1) H := ⟨c, d, R+1, hR, fun g k => ⟨(hok g k).1, (hok g k).2.1,
      (hok g k).2.2.1⟩, fun g k => by linarith only [ub g k]⟩
    refine ⟨A.site, A.target, fun i => (A.bound i).trans (A.ok _ _).2.1, fun _ => rfl,
      fun i hi => projection_fits A.site (grid_bounds ht hp h1 hi).1
        (grid_bounds ht hp h1 hi).2, fun g => ⟨?_, ⟨(g, 0, false), ?_⟩⟩, ?_⟩
    · rintro ⟨l, k, e⟩
      by_cases hgl : g = l
      · subst hgl
        rw [A.local_dist]
        have := (hok g k).2.2.2
        rwa [anchored_zero] at this
      · have hr := A.remote hgl k e
        have h₀ := hd0 g
        rw [anchored_zero] at h₀
        have hpos : 0 ≤ d g 0 := (hok g 0).1.trans (hok g 0).2.2.1
        change 2 * (R+1) ≤ _ at hr
        linarith only [hr, h₀, ub g 0, hpos]
    · rw [A.local_dist]
      have := hd0 g
      rwa [anchored_zero] at this
    · refine ⟨fun j => integral (ext t) (shift (eslopes t ρ w)) (j+1), ?_⟩
      intro g j hj
      have hb := grid_bounds ht hp h1 hj
      obtain ⟨hall, heq⟩ := hw g (j+1) (by omega)
      rw [anchored_succ, ext_succ] at hall heq
      exact A.match_value g hb.1 hb.2 hall heq
  · rintro ⟨x, q, hx, _, hf, hn, h⟩
    apply nearest_lower ht hp x (fun i => x i 0) q _ (Panel.necessary _ (hf (n+1) le_rfl)) hn h
    intro a b
    linarith only [(abs_le.mp (hx a)).1, (abs_le.mp (hx b)).2]

/-! ### Equal nearest distances still allow arbitrary rankings -/

theorem affine_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) {l : ℝ}
    (hl : 0 ≤ l) (κ : ℝ) : s.sup' hs (fun g => l * f g + κ) = l * s.sup' hs f + κ := by
  have hm : Monotone (fun x : ℝ => l * x + κ) := fun a b h => by
    dsimp only
    nlinarith
  exact (comp_sup'_eq_sup'_comp hs (fun x => l * x + κ) (fun _ _ => hm.map_max)).symm

theorem affine_inf' {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f : ι → ℝ) {l : ℝ}
    (hl : 0 ≤ l) (κ : ℝ) : s.inf' hs (fun g => l * f g + κ) = l * s.inf' hs f + κ := by
  have hm : Monotone (fun x : ℝ => l * x + κ) := fun a b h => by
    dsimp only
    nlinarith
  exact (comp_inf'_eq_inf'_comp hs (fun x => l * x + κ) (fun _ _ => hm.map_min)).symm

/-- The least correction is equivariant under positive scaling and common additive vectors. -/
theorem shift_affine (s : G → ℕ → ℝ) {l : ℝ} (hl : 0 ≤ l) (κ : ℕ → ℝ) (i : ℕ) :
    shift (fun g j => l * s g j + κ j) i = l * shift s i + κ i := by
  induction i with
  | zero =>
    simp only [shift, range_zero, sum_empty, add_zero]
    exact affine_sup' univ_nonempty (fun g => s g 0) hl (κ 0)
  | succ i ih =>
    rw [shift_succ, shift_succ, ih]
    have e : (fun g => (l * s g (i+1) + κ (i+1)) - (l * s g i + κ i)) =
        fun g => l * (s g (i+1) - s g i) + (κ (i+1) - κ i) := by
      funext g
      ring
    rw [e, affine_sup' univ_nonempty (fun g => s g (i+1) - s g i) hl]
    ring

theorem cost_affine (s : G → ℕ → ℝ) {l : ℝ} (hl : 0 ≤ l) (κ : ℕ → ℝ) (n : ℕ) :
    cost (fun g j => l * s g j + κ j) n = l * cost s n := by
  unfold cost
  rw [shift_affine s hl κ, affine_inf' univ_nonempty (fun g => s g n) hl]
  ring

theorem slope_affine (τ f c : ℕ → ℝ) (l : ℝ) (i : ℕ) :
    slope τ (fun j => l * f j + c j) i = l * slope τ f i + slope τ c i := by
  unfold slope
  ring

omit [Fintype G] [Nonempty G] in
theorem eslopes_scale (t : ℕ → ℝ) (σ : G → ℕ → ℝ) (ρ l : ℝ) :
    eslopes t (fun _ => ρ) (fun g j => l * σ g j) = fun g i =>
      l * eslopes t (fun _ => (0:ℝ)) σ g i +
        slope (ext t) (fun j => if j = 0 then ρ else 0) i := by
  funext g i
  have e : anchored (fun _ => ρ) (fun g j => l * σ g j) g = fun j =>
      l * anchored (fun _ => (0:ℝ)) σ g j + (if j = 0 then ρ else 0) := by
    funext j
    cases j <;> simp [anchored]
  simp only [eslopes, slopes]
  rw [e, slope_affine]

theorem acost_scale (t : ℕ → ℝ) (σ : G → ℕ → ℝ) (ρ : ℝ) {l : ℝ} (hl : 0 ≤ l) (n : ℕ) :
    acost t (fun _ => ρ) (fun g j => l * σ g j) n = l * acost t (fun _ => (0:ℝ)) σ n := by
  unfold acost
  rw [eslopes_scale]
  exact cost_affine _ hl _ _

theorem drop_scale (t : ℕ → ℝ) (σ : G → ℕ → ℝ) (ρ : ℝ) {l : ℝ} (hl : 0 ≤ l) (n : ℕ) (g : G) :
    drop t (fun _ => ρ) (fun g j => l * σ g j) n g = l * drop t (fun _ => (0:ℝ)) σ n g := by
  unfold drop
  rw [eslopes_scale, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [shift_affine _ hl]
  ring

theorem drop_nonneg (t : ℕ → ℝ) (ρ : G → ℝ) (w : G → ℕ → ℝ) {n : ℕ}
    (ht : ∀ i ≤ n, t i < t (i+1)) (hp : 0 < t 0) (g : G) : 0 ≤ drop t ρ w n g := by
  apply sum_nonneg
  intro i hi
  have hi' : i ≤ n+1 := Nat.le_of_lt_succ (mem_range.mp hi)
  exact mul_nonneg (shift_bounds _ g (le_refl i)).1 (sub_pos.mpr (ext_strict ht hp i hi')).le

theorem acost_nonneg (t : ℕ → ℝ) (ρ : G → ℝ) (w : G → ℕ → ℝ) (n : ℕ) :
    0 ≤ acost t ρ w n := by
  have h := shift_bounds (eslopes t ρ w) (Classical.arbitrary G) (le_refl (n+1))
  exact h.1.trans h.2

/-- Section "Equal distances still allow arbitrary rankings": for every common nearest
distance `ρ > 0` and every `H > 0`, any table of scores `σ` is realized up to a positive
factor `l`, so every list of weak rankings at the grid bounds is realized. -/
theorem equal_rankings {m n : ℕ} {t : ℕ → ℝ} (σ : Fin (m+1) → ℕ → ℝ) {ρ H : ℝ}
    (ht : ∀ i ≤ n, t i < t (i+1)) (hp : 0 < t 0) (h1 : t (n+1) = 1)
    (hρ : 0 < ρ) (hH : 0 < H) :
    ∃ (l : ℝ) (x : Index m (n+1) → Plane) (q : Fin (m+1) → Plane), 0 < l ∧
      (∀ i, |x i 0| ≤ H) ∧ (∀ g, q g 0 = 0) ∧
      (∀ i ≤ n+1, (exactData x (fun a => x a 0) (t i)).Fits (fun z => z 0)) ∧
      (∀ g, IsNearest x (q g) ρ) ∧
      ∀ g h j, j ≤ n+1 →
        profile x (fun a => x a 0) (q g) (t j) - profile x (fun a => x a 0) (q h) (t j) =
          l * (σ g j - σ h j) := by
  let C := acost t (fun _ => (0:ℝ)) σ n
  let E := ∑ g, drop t (fun _ => (0:ℝ)) σ n g
  have hC : 0 ≤ C := acost_nonneg _ _ _ _
  have hE (g : Fin (m+1)) : drop t (fun _ => (0:ℝ)) σ n g ≤ E :=
    single_le_sum (f := fun g => drop t (fun _ => (0:ℝ)) σ n g)
      (fun g _ => drop_nonneg _ _ _ ht hp g) (mem_univ g)
  have hE0 : 0 ≤ E := (drop_nonneg _ _ _ ht hp 0).trans (hE 0)
  let M := C + E + 1
  have hMd : M = C + E + 1 := rfl
  have hM : 0 < M := by linarith only [hC, hE0, hMd]
  let l := min H ρ / M
  have hl : 0 < l := div_pos (lt_min hH hρ) hM
  have hmin : l * M = min H ρ := div_mul_cancel₀ _ hM.ne'
  have hlo (z : ℝ) (hz : 0 ≤ z) (hzM : z ≤ M) : l * z ≤ min H ρ := by
    rw [← hmin]
    exact mul_le_mul_of_nonneg_left hzM hl.le
  have key : acost t (fun _ => ρ) (fun g j => l * σ g j) n ≤ H ∧
      ∀ g, drop t (fun _ => ρ) (fun g j => l * σ g j) n g ≤ ρ := by
    refine ⟨?_, fun g => ?_⟩
    · rw [acost_scale _ _ _ hl.le]
      exact (hlo C hC (by linarith only [hE0, hMd])).trans (min_le_left _ _)
    · rw [drop_scale _ _ _ hl.le]
      exact (hlo _ (drop_nonneg _ _ _ ht hp g) (by linarith only [hE g, hC, hMd])).trans
        (min_le_right _ _)
  obtain ⟨x, q, hx, hq, hf, hn, b, hb⟩ := (nearest_iff ht hp h1).mp key
  refine ⟨l, x, q, hl, hx, hq, hf, hn, fun g h j hj => ?_⟩
  rw [hb g j hj, hb h j hj]
  ring

/-- The realized rankings of the ordinary radii are the prescribed weak rankings. -/
theorem equal_rankings_order {m n : ℕ} {t : ℕ → ℝ} (σ : Fin (m+1) → ℕ → ℝ) {ρ H : ℝ}
    (ht : ∀ i ≤ n, t i < t (i+1)) (hp : 0 < t 0) (h1 : t (n+1) = 1)
    (hρ : 0 < ρ) (hH : 0 < H) :
    ∃ (x : Index m (n+1) → Plane) (q : Fin (m+1) → Plane),
      (∀ i, |x i 0| ≤ H) ∧
      (∀ i ≤ n+1, (exactData x (fun a => x a 0) (t i)).Fits (fun z => z 0)) ∧
      (∀ g, IsNearest x (q g) ρ) ∧
      ∀ g h j, j ≤ n+1 →
        ((exactData x (fun a => x a 0) (t j)).radius (q g) ≤
          (exactData x (fun a => x a 0) (t j)).radius (q h) ↔ σ g j ≤ σ h j) := by
  obtain ⟨l, x, q, hl, hx, _, hf, hn, hd⟩ := equal_rankings σ ht hp h1 hρ hH
  refine ⟨x, q, hx, hf, hn, fun g h j hj => ?_⟩
  have e := hd g h j hj
  have htj := (grid_bounds ht hp h1 hj).1
  unfold profile at e
  constructor
  · intro hr
    have h₂ : l * (σ g j - σ h j) ≤ 0 := by
      rw [← e]
      nlinarith only [hr, htj]
    nlinarith only [h₂, hl]
  · intro hs
    have h₂ : t j * ((exactData x (fun a => x a 0) (t j)).radius (q g) -
        (exactData x (fun a => x a 0) (t j)).radius (q h)) ≤ 0 := by
      rw [mul_sub, e]
      nlinarith only [hs, hl]
    nlinarith only [h₂, htj]

/-! ### A fixed gap behaves differently -/

/-- Two rows of constant normalized scores `0` and `A`. -/
def gapTable (A : ℝ) (g : Fin 2) (_ : ℕ) : ℝ := if g.val = 0 then 0 else A

theorem fin2_sup' (f : Fin 2 → ℝ) : univ.sup' univ_nonempty f = max (f 0) (f 1) := by
  apply le_antisymm
  · apply sup'_le
    intro g _
    fin_cases g
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (le_sup' f (mem_univ 0)) (le_sup' f (mem_univ 1))

theorem fin2_inf' (f : Fin 2 → ℝ) : univ.inf' univ_nonempty f = min (f 0) (f 1) := by
  apply le_antisymm
  · exact le_min (inf'_le f (mem_univ 0)) (inf'_le f (mem_univ 1))
  · apply le_inf'
    intro g _
    fin_cases g
    · exact min_le_left _ _
    · exact min_le_right _ _

/-- Without nearest distances the constant gap is free. -/
theorem fixed_gap_free (A : ℝ) (t : ℕ → ℝ) (n : ℕ) : cost (slopes t (gapTable A)) n = 0 := by
  have e : slopes t (gapTable A) = fun _ _ => 0 := by
    funext g i
    simp [slopes, slope, gapTable]
  rw [e]
  unfold cost shift
  simp

theorem gap_slopes (A ρ : ℝ) (t : ℕ → ℝ) (g : Fin 2) (i : ℕ) :
    eslopes t (fun _ => ρ) (gapTable A) g i =
      if i = 0 then (gapTable A g 0 - ρ) / t 0 else 0 := by
  cases i with
  | zero => simp [eslopes, slopes, slope, ext, anchored]
  | succ i => simp [eslopes, slopes, slope, ext, anchored, gapTable]

theorem gap_shift {A : ℝ} (hA : 0 < A) (ρ : ℝ) (t : ℕ → ℝ) (hp : 0 < t 0) (i : ℕ) :
    shift (eslopes t (fun _ => ρ) (gapTable A)) (i+1) = A / t 0 ∧
    shift (eslopes t (fun _ => ρ) (gapTable A)) 0 = (A - ρ) / t 0 := by
  have h0 : shift (eslopes t (fun _ => ρ) (gapTable A)) 0 = (A - ρ) / t 0 := by
    simp only [shift, range_zero, sum_empty, add_zero]
    rw [fin2_sup']
    simp only [gap_slopes, if_true, gapTable]
    norm_num
    exact div_le_div_of_nonneg_right (by linarith only [hA]) hp.le
  refine ⟨?_, h0⟩
  induction i with
  | zero =>
    rw [shift_succ, h0, fin2_sup']
    simp only [gap_slopes, gapTable]
    norm_num
    have hle : -((A - ρ) / t 0) ≤ -(-ρ / t 0) := by
      rw [neg_le_neg_iff]
      exact div_le_div_of_nonneg_right (by linarith only [hA]) hp.le
    rw [max_eq_left hle]
    field_simp
  | succ i ih =>
    rw [shift_succ, ih, fin2_sup']
    simp [gap_slopes]

/-- With equal nearest distances the extended cost of the constant gap is `A / t₀`. -/
theorem fixed_gap_cost {A : ℝ} (hA : 0 < A) (ρ : ℝ) (t : ℕ → ℝ) (hp : 0 < t 0) (n : ℕ) :
    acost t (fun _ => ρ) (gapTable A) n = A / t 0 := by
  unfold acost cost
  rw [(gap_shift hA ρ t hp n).1, fin2_inf']
  simp [gap_slopes]

/-- The two drops are `A / t₀` and `A / t₀ - A`. -/
theorem fixed_gap_drop {A : ℝ} (hA : 0 < A) (ρ : ℝ) {n : ℕ} {t : ℕ → ℝ}
    (hp : 0 < t 0) (h1 : t (n+1) = 1) :
    drop t (fun _ => ρ) (gapTable A) n 0 = A / t 0 ∧
    drop t (fun _ => ρ) (gapTable A) n 1 = A / t 0 - A := by
  have tail (g : Fin 2) : ∑ i ∈ range (n+1),
      (shift (eslopes t (fun _ => ρ) (gapTable A)) (i+1) -
        eslopes t (fun _ => ρ) (gapTable A) g (i+1)) * (ext t (i+1+1) - ext t (i+1)) =
      A / t 0 * (1 - t 0) := by
    have e : ∀ i ∈ range (n+1), (shift (eslopes t (fun _ => ρ) (gapTable A)) (i+1) -
        eslopes t (fun _ => ρ) (gapTable A) g (i+1)) * (ext t (i+1+1) - ext t (i+1)) =
        A / t 0 * (t (i+1) - t i) := by
      intro i _
      rw [(gap_shift hA ρ t hp i).1, gap_slopes, ext_succ, ext_succ]
      simp
    rw [sum_congr rfl e, ← mul_sum, sum_range_sub t (n+1), h1]
  have hne : t 0 ≠ 0 := hp.ne'
  constructor
  · unfold drop
    rw [sum_range_succ', tail, (gap_shift hA ρ t hp 0).2, gap_slopes, ext_succ, ext_zero]
    simp only [if_true, gapTable]
    field_simp
    ring
  · unfold drop
    rw [sum_range_succ', tail, (gap_shift hA ρ t hp 0).2, gap_slopes, ext_succ, ext_zero]
    simp only [if_true, gapTable]
    field_simp
    ring

/-- Even unlimited label spread cannot realize the constant gap `A` with equal nearest
distances `ρ < A / t₀`, in any pseudometric space. -/
theorem fixed_gap_infeasible {A ρ : ℝ} (hA : 0 < A) {n : ℕ} {t : ℕ → ℝ}
    (ht : ∀ i ≤ n, t i < t (i+1)) (hp : 0 < t 0) (h1 : t (n+1) = 1) (hρ : ρ < A / t 0)
    {X I : Type*} [PseudoMetricSpace X] [Fintype I] [Nonempty I]
    (x : I → X) (y : I → ℝ) (q : Fin 2 → X)
    (hc : (exactData x y (t (n+1))).Compatible)
    (hn : ∀ g, IsNearest x (q g) ρ) : ¬ Matches x y q t (gapTable A) n := by
  intro h
  let H := ∑ a, |y a|
  have hy : ∀ a b, y b - y a ≤ 2 * H := by
    intro a b
    have ha := single_le_sum (f := fun a => |y a|) (fun a _ => abs_nonneg (y a)) (mem_univ a)
    have hb := single_le_sum (f := fun a => |y a|) (fun a _ => abs_nonneg (y a)) (mem_univ b)
    linarith only [ha, hb, le_abs_self (y b), neg_abs_le (y a)]
  have hd := (nearest_lower (ρ := fun _ => ρ) ht hp x y q hy hc hn h).2 0
  rw [(fixed_gap_drop hA ρ hp h1).1] at hd
  linarith only [hd, hρ]

end
end VCC.Free
