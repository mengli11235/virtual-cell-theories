import Nearest
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The optimal alternating margin and its parameter optimization

* `margin_lower`, `margin_attained`: the margin part of `thm:margin`. On a strict grid the
  largest common magnitude of strictly alternating ordinary radius gaps under label half range
  `H` is `γ_* = H / ∑ (t_{i+1} + t_i) / (t_{i+1} - t_i)`, attained by `4 (n+1)` planar records;
* `spacing`, `optimal_spacing`, `gammaOpt_tendsto`, `gammaOpt_equivalent`: `cor:spacing`;
  for a fixed endpoint ratio `B` the geometric grid is the unique maximizer and
  `γ_opt = (H / k) tanh (log B / (2k)) ∼ H log B / (2 k²)`;
* `jointmargin_upper`, `jointmargin_attained`: `prop:jointmargin`, the optimal alternating
  margin with equal prescribed nearest distances is `min {H / ∑ b_i, ρ / Q}`.
-/
namespace VCC.Free
noncomputable section
open Finset Budget VCC VCC.Realization Filter Topology Asymptotics

/-- The weight `(t_{i+1} + t_i) / (t_{i+1} - t_i)` of segment `i`. -/
def weight (t : ℕ → ℝ) (i : ℕ) : ℝ := (t (i+1) + t i) / (t (i+1) - t i)

/-- The denominator of `γ_*` on a grid with `n+1` segments. -/
def denom (t : ℕ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ range (n+1), weight t i

/-- The optimal margin `γ_*(t, H)` of Theorem `thm:margin`. -/
def gammaStar (t : ℕ → ℝ) (n : ℕ) (H : ℝ) : ℝ := H / denom t n

theorem weight_pos {n : ℕ} {t : ℕ → ℝ} (ht : ∀ i ≤ n, t i < t (i+1))
    (hp : ∀ i ≤ n+1, 0 < t i) {i : ℕ} (hi : i ≤ n) : 0 < weight t i :=
  div_pos (add_pos (hp (i+1) (by omega)) (hp i (by omega))) (sub_pos.mpr (ht i hi))

theorem denom_pos {n : ℕ} {t : ℕ → ℝ} (ht : ∀ i ≤ n, t i < t (i+1))
    (hp : ∀ i ≤ n+1, 0 < t i) : 0 < denom t n :=
  sum_pos (fun _ hi => weight_pos ht hp (Nat.le_of_lt_succ (mem_range.mp hi))) nonempty_range_succ

/-- Prescribed ordinary radius gaps of two queries form a relative table. -/
theorem gap_matches {X I : Type*} [PseudoMetricSpace X] [Fintype I] [Nonempty I]
    {n : ℕ} {t d : ℕ → ℝ} (x : I → X) (y : I → ℝ) (q : Fin 2 → X)
    (hgap : ∀ j ≤ n+1, (exactData x y (t j)).radius (q 0) -
      (exactData x y (t j)).radius (q 1) = d j) :
    Matches x y q t (two (raw t d)) n := by
  refine ⟨fun j => -profile x y (q 1) (t j), fun g j hj => ?_⟩
  fin_cases g
  · simp only [two, raw, profile, Fin.zero_eta, Fin.val_zero, if_true, sub_neg_eq_add]
    rw [← hgap j hj]
    ring
  · simp [two, profile]

theorem matches_gap {X I : Type*} [PseudoMetricSpace X] [Fintype I] [Nonempty I]
    {n : ℕ} {t d : ℕ → ℝ} (hp : ∀ i ≤ n+1, 0 < t i) (x : I → X) (y : I → ℝ) (q : Fin 2 → X)
    (h : Matches x y q t (two (raw t d)) n) :
    ∀ j ≤ n+1, (exactData x y (t j)).radius (q 0) -
      (exactData x y (t j)).radius (q 1) = d j := by
  obtain ⟨b, hb⟩ := h
  intro j hj
  have h0 := hb 0 j hj
  have h1 := hb 1 j hj
  simp only [two, raw, profile, Fin.val_zero, Fin.val_one, if_true, one_ne_zero,
    if_false] at h0 h1
  have e : t j * ((exactData x y (t j)).radius (q 0) - (exactData x y (t j)).radius (q 1)) =
      t j * d j := by
    rw [mul_sub]
    linarith only [h0, h1]
  exact mul_left_cancel₀ (hp j hj).ne' e

theorem alternation_cost_ge {n : ℕ} {t d : ℕ → ℝ} {γ : ℝ} (ht : ∀ i ≤ n, t i < t (i+1))
    (hp : ∀ i ≤ n+1, 0 < t i) (hd : changes d n) (hγ : ∀ j ≤ n+1, γ ≤ |d j|) :
    γ * denom t n ≤ cost (slopes t (two (raw t d))) n := by
  rw [exact_alternation ht hp hd, denom, mul_sum]
  apply sum_le_sum
  intro i hi
  have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  unfold weight
  rw [mul_div_assoc']
  apply div_le_div_of_nonneg_right _ (sub_pos.mpr (ht i hi')).le
  nlinarith only [mul_le_mul_of_nonneg_left (hγ i (by omega)) (hp i (by omega)).le,
    mul_le_mul_of_nonneg_left (hγ (i+1) (by omega)) (hp (i+1) (by omega)).le]

/-- `thm:margin`, upper bound on the margin: any exact sample in any pseudometric space with
label half range at most `H` realizing strictly alternating ordinary gaps of magnitude at least
`γ` satisfies `γ ∑ (t_{i+1} + t_i) / (t_{i+1} - t_i) ≤ H`. -/
theorem margin_lower {X I : Type*} [PseudoMetricSpace X] [Fintype I] [Nonempty I]
    {n : ℕ} {t d : ℕ → ℝ} {H γ : ℝ} (ht : ∀ i ≤ n, t i < t (i+1))
    (hp : ∀ i ≤ n+1, 0 < t i) (x : I → X) (y : I → ℝ) (q : Fin 2 → X)
    (hy : ∀ a b, y b - y a ≤ 2 * H)
    (hgap : ∀ j ≤ n+1, (exactData x y (t j)).radius (q 0) -
      (exactData x y (t j)).radius (q 1) = d j)
    (hd : changes d n) (hγ : ∀ j ≤ n+1, γ ≤ |d j|) : γ * denom t n ≤ H :=
  (alternation_cost_ge ht hp hd hγ).trans
    (universal_lower ht hp x y q hy (gap_matches x y q hgap))

theorem alternating_changes {γ : ℝ} (hγ : 0 < γ) (n : ℕ) :
    changes (fun j => (-1:ℝ)^j * γ) n := by
  intro i _
  rcases neg_one_pow_eq_or ℝ i with h | h <;> simp only [pow_succ, h]
  · right
    constructor <;> linarith only [hγ]
  · left
    constructor <;> linarith only [hγ]

theorem alternating_abs (γ : ℝ) (hγ : 0 ≤ γ) (j : ℕ) : |(-1:ℝ)^j * γ| = γ := by
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hγ]

theorem alternating_cost {n : ℕ} {t : ℕ → ℝ} {γ : ℝ} (ht : ∀ i ≤ n, t i < t (i+1))
    (hp : ∀ i ≤ n+1, 0 < t i) (hγ : 0 < γ) :
    cost (slopes t (two (raw t (fun j => (-1:ℝ)^j * γ)))) n = γ * denom t n := by
  rw [exact_alternation ht hp (alternating_changes hγ n), denom, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [alternating_abs γ hγ.le, alternating_abs γ hγ.le, weight]
  ring

/-- `thm:margin`, attainment: `γ_*` is attained by `4 (n+1)` exact planar records with labels
in `[-H, H]`, compatible at every bound of the grid. -/
theorem margin_attained {n : ℕ} {t : ℕ → ℝ} {H : ℝ} (ht : ∀ i ≤ n, t i < t (i+1))
    (hp : ∀ i ≤ n+1, 0 < t i ∧ t i ≤ 1) (hH : 0 < H) :
    ∃ (x : Index 1 n → Plane) (q : Fin 2 → Plane),
      (∀ i, |x i 0| ≤ H) ∧ (∀ g, q g 0 = 0) ∧
      (∀ i ≤ n+1, (exactData x (fun a => x a 0) (t i)).Fits (fun z => z 0)) ∧
      changes (fun j => (-1:ℝ)^j * gammaStar t n H) n ∧
      ∀ j ≤ n+1, (exactData x (fun a => x a 0) (t j)).radius (q 0) -
        (exactData x (fun a => x a 0) (t j)).radius (q 1) = (-1:ℝ)^j * gammaStar t n H := by
  have hp' : ∀ i ≤ n+1, 0 < t i := fun i hi => (hp i hi).1
  have hD := denom_pos ht hp'
  have hγ : 0 < gammaStar t n H := div_pos hH hD
  have hc : cost (slopes t (two (raw t (fun j => (-1:ℝ)^j * gammaStar t n H)))) n ≤ H := by
    rw [alternating_cost ht hp' hγ, gammaStar, div_mul_cancel₀ _ hD.ne']
  obtain ⟨x, q, hx, hq, hf, hm⟩ := (plane_iff ht hp).mp hc
  exact ⟨x, q, hx, hq, hf, alternating_changes hγ n, matches_gap hp' x _ q hm⟩

theorem index_card (n : ℕ) : Fintype.card (Index 1 n) = 4 * (n+1) := by
  simp only [Index, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-! ### Optimal spacing -/

/-- The weight as a function of the ratio `r = t_{i+1} / t_i`, that is `coth (log r / 2)`. -/
def ratioWeight (r : ℝ) : ℝ := (r + 1) / (r - 1)

theorem weight_eq_ratio {t : ℕ → ℝ} {i : ℕ} (hp : 0 < t i) (hlt : t i < t (i+1)) :
    weight t i = ratioWeight (t (i+1) / t i) := by
  have h₁ : t (i+1) - t i ≠ 0 := (sub_pos.mpr hlt).ne'
  have h₂ : t (i+1) / t i - 1 ≠ 0 := by
    rw [sub_ne_zero, ne_eq, div_eq_one_iff_eq hp.ne']
    exact hlt.ne'
  unfold weight ratioWeight
  field_simp

/-- The tangent line of `x ↦ coth (x / 2)` at `log c`, in the ratio variable. -/
theorem tangent_aux {r c : ℝ} (hr : 1 < r) (hc : 1 < c) :
    ratioWeight r - (ratioWeight c - 2 * c / (c - 1)^2 * Real.log (r / c)) =
      (2 * c * (r - 1) * (Real.log (r / c) - (1 - c / r)) + 2 * (r - c)^2 / r) /
        ((r - 1) * (c - 1)^2) := by
  have h₁ : r - 1 ≠ 0 := by linarith only [hr]
  have h₂ : c - 1 ≠ 0 := by linarith only [hc]
  have h₃ : r ≠ 0 := by linarith only [hr]
  unfold ratioWeight
  field_simp
  ring

theorem tangent_le {r c : ℝ} (hr : 1 < r) (hc : 1 < c) :
    ratioWeight c - 2 * c / (c - 1)^2 * Real.log (r / c) ≤ ratioWeight r := by
  have hu : 0 < r / c := div_pos (by linarith only [hr]) (by linarith only [hc])
  have hL : 1 - c / r ≤ Real.log (r / c) := by
    have := Real.one_sub_inv_le_log_of_pos hu
    rwa [inv_div] at this
  have hpos : 0 < (r - 1) * (c - 1)^2 :=
    mul_pos (by linarith only [hr]) (pow_pos (by linarith only [hc]) 2)
  have key := tangent_aux hr hc
  have hnum : 0 ≤ 2 * c * (r - 1) * (Real.log (r / c) - (1 - c / r)) + 2 * (r - c)^2 / r :=
    add_nonneg (mul_nonneg (mul_nonneg (by linarith only [hc]) (by linarith only [hr]))
      (by linarith only [hL])) (div_nonneg (by positivity) (by linarith only [hr]))
  have := div_nonneg hnum hpos.le
  linarith only [key, this]

theorem tangent_lt {r c : ℝ} (hr : 1 < r) (hc : 1 < c) (hne : r ≠ c) :
    ratioWeight c - 2 * c / (c - 1)^2 * Real.log (r / c) < ratioWeight r := by
  have hpos : 0 < (r - 1) * (c - 1)^2 :=
    mul_pos (by linarith only [hr]) (pow_pos (by linarith only [hc]) 2)
  have hL : 1 - c / r ≤ Real.log (r / c) := by
    have := Real.one_sub_inv_le_log_of_pos (div_pos (by linarith only [hr]) (by linarith only [hc]))
    rwa [inv_div] at this
  have hsq : 0 < 2 * (r - c)^2 / r :=
    div_pos (mul_pos (by norm_num) (lt_of_le_of_ne (sq_nonneg _)
      (Ne.symm (pow_ne_zero 2 (sub_ne_zero.mpr hne))))) (by linarith)
  have hnum : 0 < 2 * c * (r - 1) * (Real.log (r / c) - (1 - c / r)) + 2 * (r - c)^2 / r :=
    add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (by linarith only [hc])
      (by linarith only [hr])) (by linarith only [hL])) hsq
  have := div_pos hnum hpos
  linarith only [tangent_aux hr hc, this]

/-- The ratio of the geometric grid. -/
def geoRatio (B : ℝ) (n : ℕ) : ℝ := B ^ ((n:ℝ)+1)⁻¹

theorem geoRatio_pow {B : ℝ} (hB : 0 ≤ B) (n : ℕ) : geoRatio B n ^ (n+1) = B := by
  have := Real.rpow_inv_natCast_pow hB (Nat.succ_ne_zero n)
  simpa [geoRatio] using this

theorem geoRatio_gt {B : ℝ} (hB : 1 < B) (n : ℕ) : 1 < geoRatio B n :=
  Real.one_lt_rpow hB (inv_pos.mpr (by positivity))

theorem geoRatio_log {B : ℝ} (hB : 0 < B) (n : ℕ) :
    ((n:ℝ)+1) * Real.log (geoRatio B n) = Real.log B := by
  rw [geoRatio, Real.log_rpow hB, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-- `cor:spacing`, first half: among strict grids with endpoint ratio `t (n+1) / t 0 = B`,
the denominator of `γ_*` is at least `(n+1) coth (log B / (2 (n+1)))`, with equality exactly
for the geometric grid. -/
theorem spacing {n : ℕ} {t : ℕ → ℝ} {B : ℝ} (ht : ∀ i ≤ n, t i < t (i+1)) (hp : 0 < t 0)
    (hB : t (n+1) = B * t 0) :
    ((n:ℝ)+1) * ratioWeight (geoRatio B n) ≤ denom t n ∧
    (denom t n = ((n:ℝ)+1) * ratioWeight (geoRatio B n) ↔
      ∀ i ≤ n, t (i+1) = geoRatio B n * t i) := by
  have hpos (j : ℕ) (hj : j ≤ n+1) : 0 < t j := hp.trans_le (grid_mono ht (Nat.zero_le j) hj)
  have hB1 : 1 < B := by
    have h := grid_mono ht (Nat.zero_le (n+1)) le_rfl
    have hlt : t 0 < t (n+1) := lt_of_lt_of_le (ht 0 (Nat.zero_le n)) (grid_mono ht (by omega) le_rfl)
    rw [hB] at hlt
    nlinarith only [hlt, hp]
  set c := geoRatio B n with hc
  have hc1 := geoRatio_gt hB1 n
  have hr (i : ℕ) (hi : i ≤ n) : 1 < t (i+1) / t i :=
    (one_lt_div (hpos i (by omega))).mpr (ht i hi)
  let κ := 2 * c / (c - 1)^2
  have hlog : ∑ i ∈ range (n+1), Real.log (t (i+1) / t i / c) = 0 := by
    have e : ∀ i ∈ range (n+1), Real.log (t (i+1) / t i / c) =
        (Real.log (t (i+1)) - Real.log (t i)) - Real.log c := by
      intro i hi
      have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [Real.log_div (div_pos (hpos (i+1) (by omega)) (hpos i (by omega))).ne'
        (by linarith only [hc1]), Real.log_div (hpos (i+1) (by omega)).ne' (hpos i (by omega)).ne']
    rw [sum_congr rfl e, sum_sub_distrib, sum_range_sub (fun i => Real.log (t i)), sum_const,
      card_range, nsmul_eq_mul, hB, Real.log_mul (by linarith only [hB1]) hp.ne']
    push_cast
    rw [geoRatio_log (by linarith only [hB1])]
    ring
  have hw : ∀ i ∈ range (n+1), ratioWeight c - κ * Real.log (t (i+1) / t i / c) ≤ weight t i := by
    intro i hi
    have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [weight_eq_ratio (hpos i (by omega)) (ht i hi')]
    exact tangent_le (hr i hi') hc1
  have hsum : ∑ i ∈ range (n+1), (ratioWeight c - κ * Real.log (t (i+1) / t i / c)) =
      ((n:ℝ)+1) * ratioWeight c := by
    rw [sum_sub_distrib, ← mul_sum, hlog, mul_zero, sub_zero, sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring
  have hle : ((n:ℝ)+1) * ratioWeight c ≤ denom t n := by
    rw [← hsum]
    exact sum_le_sum hw
  refine ⟨hle, ⟨fun heq => ?_, fun hgeo => ?_⟩⟩
  · by_contra hne
    push_neg at hne
    obtain ⟨j, hj, hjne⟩ := hne
    have hlt : ((n:ℝ)+1) * ratioWeight c < denom t n := by
      rw [← hsum]
      apply sum_lt_sum hw
      refine ⟨j, mem_range.mpr (Nat.lt_succ_of_le hj), ?_⟩
      rw [weight_eq_ratio (hpos j (by omega)) (ht j hj)]
      apply tangent_lt (hr j hj) hc1
      intro he
      apply hjne
      rw [← hc] at he
      rw [← he]
      field_simp [(hpos j (by omega)).ne']
    linarith only [hlt, heq]
  · unfold denom
    rw [sum_congr rfl (g := fun _ => ratioWeight c), sum_const, card_range, nsmul_eq_mul]
    · push_cast
      ring
    · intro i hi
      have hi' : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [weight_eq_ratio (hpos i (by omega)) (ht i hi'), hgeo i hi',
        mul_div_cancel_right₀ _ (hpos i (by omega)).ne']

/-- `γ_opt = (H / k) tanh (log B / (2k))`. -/
def gammaOpt (H B : ℝ) (k : ℕ) : ℝ := H / k * Real.tanh (Real.log B / (2 * k))

theorem tanh_log {B : ℝ} (hB : 0 < B) {k : ℝ} (hk : k ≠ 0) :
    Real.tanh (Real.log B / (2 * k)) = (B ^ k⁻¹ - 1) / (B ^ k⁻¹ + 1) := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.rpow_def_of_pos hB]
  have e : Real.log B * k⁻¹ = Real.log B / (2 * k) + Real.log B / (2 * k) := by
    field_simp
    ring
  rw [e, Real.exp_add, Real.exp_neg]
  have hx := Real.exp_pos (Real.log B / (2 * k))
  field_simp

theorem gammaOpt_eq {H B : ℝ} (hB : 1 < B) (n : ℕ) :
    gammaOpt H B (n+1) = H / (((n:ℝ)+1) * ratioWeight (geoRatio B n)) := by
  have hc := geoRatio_gt hB n
  unfold gammaOpt ratioWeight
  push_cast
  rw [tanh_log (by linarith only [hB]) (by positivity : ((n:ℝ)+1) ≠ 0)]
  have h₁ : geoRatio B n - 1 ≠ 0 := by linarith only [hc]
  have h₂ : geoRatio B n + 1 ≠ 0 := by linarith only [hc]
  have h₃ : ((n:ℝ)+1) ≠ 0 := by positivity
  simp only [geoRatio] at h₁ h₂ ⊢
  field_simp

/-- `cor:spacing`: for `H > 0` and endpoint ratio `B`, every strict grid has
`γ_*(t, H) ≤ γ_opt`, with equality exactly for the geometric grid. -/
theorem optimal_spacing {n : ℕ} {t : ℕ → ℝ} {B H : ℝ} (hH : 0 < H)
    (ht : ∀ i ≤ n, t i < t (i+1)) (hp : 0 < t 0) (hB : t (n+1) = B * t 0) :
    gammaStar t n H ≤ gammaOpt H B (n+1) ∧
    (gammaStar t n H = gammaOpt H B (n+1) ↔ ∀ i ≤ n, t (i+1) = geoRatio B n * t i) := by
  have hpos (j : ℕ) (hj : j ≤ n+1) : 0 < t j := hp.trans_le (grid_mono ht (Nat.zero_le j) hj)
  have hB1 : 1 < B := by
    have hlt : t 0 < t (n+1) :=
      lt_of_lt_of_le (ht 0 (Nat.zero_le n)) (grid_mono ht (by omega) le_rfl)
    rw [hB] at hlt
    nlinarith only [hlt, hp]
  obtain ⟨hle, hiff⟩ := spacing ht hp hB
  have hc1 := geoRatio_gt hB1 n
  have hm : 0 < ((n:ℝ)+1) * ratioWeight (geoRatio B n) :=
    mul_pos (by positivity) (div_pos (by linarith only [hc1]) (by linarith only [hc1]))
  rw [gammaOpt_eq hB1, gammaStar]
  refine ⟨div_le_div_of_nonneg_left hH.le hm hle, ?_⟩
  rw [← hiff]
  constructor
  · intro h
    have hD := denom_pos ht hpos
    rw [div_eq_div_iff hD.ne' hm.ne'] at h
    exact (mul_left_cancel₀ hH.ne' h).symm
  · intro h
    rw [h]

/-- The geometric grid exists and attains `γ_opt`. -/
theorem geometric_attains {B H a : ℝ} (hB : 1 < B) (ha : 0 < a) (n : ℕ) :
    let t := fun i : ℕ => a * geoRatio B n ^ i
    (∀ i ≤ n, t i < t (i+1)) ∧ t 0 = a ∧ t (n+1) = B * a ∧ gammaStar t n H = gammaOpt H B (n+1) := by
  intro t
  have hc := geoRatio_gt hB n
  have ht : ∀ i ≤ n, t i < t (i+1) := by
    intro i _
    simp only [t, pow_succ]
    have : 0 < a * geoRatio B n ^ i := mul_pos ha (pow_pos (by linarith only [hc]) i)
    nlinarith only [this, hc]
  have hend : t (n+1) = B * a := by
    simp only [t]
    rw [geoRatio_pow (by linarith only [hB])]
    ring
  have h0 : t 0 = a := by simp [t]
  refine ⟨ht, h0, hend, ?_⟩
  obtain ⟨_, hiff⟩ := spacing ht (h0 ▸ ha) (by rw [hend, h0])
  have hgeo : ∀ i ≤ n, t (i+1) = geoRatio B n * t i := fun i _ => by
    simp only [t, pow_succ]
    ring
  rw [gammaStar, gammaOpt_eq hB, hiff.mpr hgeo]

theorem exp_div_tendsto {b : ℝ} (hb : 0 < b) :
    Tendsto (fun k : ℕ => (k:ℝ) * (Real.exp (b / k) - 1)) atTop (𝓝 b) := by
  have hev : ∀ᶠ k : ℕ in atTop, b < (k:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop b
  have hup : Tendsto (fun k : ℕ => b / (1 - b / k)) atTop (𝓝 b) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat b)
    rw [sub_zero] at h
    simpa using (tendsto_const_nhds (x := b)).div h one_ne_zero
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup
  · filter_upwards [hev] with k hk
    have hk0 : (0:ℝ) < k := hb.trans hk
    have h := Real.add_one_le_exp (b / k)
    have e : (k:ℝ) * (b / k) = b := mul_div_cancel₀ b hk0.ne'
    nlinarith only [h, e, hk0]
  · filter_upwards [hev] with k hk
    have hk0 : (0:ℝ) < k := hb.trans hk
    have hq : b / k < 1 := (div_lt_one hk0).mpr hk
    have h := Real.add_one_le_exp (-(b / k))
    rw [Real.exp_neg] at h
    have hE := Real.exp_pos (b / k)
    have hE' : Real.exp (b / k) ≤ 1 / (1 - b / k) := by
      rw [le_div_iff₀ (by linarith only [hq])]
      have := mul_le_mul_of_nonneg_left h hE.le
      rw [mul_inv_cancel₀ hE.ne'] at this
      linarith only [this]
    have hkb : (k:ℝ) - b ≠ 0 := by linarith only [hk]
    have e : (k:ℝ) * (1 / (1 - b / k) - 1) = b / (1 - b / k) := by
      field_simp
      ring
    rw [← e]
    exact mul_le_mul_of_nonneg_left (by linarith only [hE']) hk0.le

theorem gammaOpt_scaled {H B : ℝ} (hB : 0 < B) {k : ℕ} (hk : 1 ≤ k) :
    (k:ℝ)^2 * gammaOpt H B k =
      H * ((k:ℝ) * (Real.exp (Real.log B / k) - 1)) / (Real.exp (Real.log B / k) + 1) := by
  have hk0 : (k:ℝ) ≠ 0 := by positivity
  unfold gammaOpt
  rw [tanh_log hB hk0, Real.rpow_def_of_pos hB, ← div_eq_mul_inv]
  have hE := Real.exp_pos (Real.log B / k)
  field_simp
  ring

/-- `cor:spacing`, asymptotics: `k² γ_opt → H log B / 2` as `k → ∞` with `B` fixed. -/
theorem gammaOpt_tendsto {H B : ℝ} (hB : 1 < B) :
    Tendsto (fun k : ℕ => (k:ℝ)^2 * gammaOpt H B k) atTop (𝓝 (H * Real.log B / 2)) := by
  have hb : 0 < Real.log B := Real.log_pos hB
  have hexp : Tendsto (fun k : ℕ => Real.exp (Real.log B / k)) atTop (𝓝 1) := by
    have := (Real.continuous_exp.tendsto 0).comp (tendsto_const_div_atTop_nhds_zero_nat (Real.log B))
    rwa [Real.exp_zero] at this
  have hlim : Tendsto (fun k : ℕ => H * ((k:ℝ) * (Real.exp (Real.log B / k) - 1)) /
      (Real.exp (Real.log B / k) + 1)) atTop (𝓝 (H * Real.log B / 2)) := by
    have h := ((tendsto_const_nhds (x := H)).mul (exp_div_tendsto hb)).div
      (hexp.add (tendsto_const_nhds (x := (1:ℝ)))) (by norm_num)
    convert h using 2
    norm_num
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  exact (gammaOpt_scaled (by linarith only [hB]) hk).symm

/-- `cor:spacing`, asymptotic equivalence `γ_opt ∼ H log B / (2 k²)`. -/
theorem gammaOpt_equivalent {H B : ℝ} (hH : 0 < H) (hB : 1 < B) :
    (fun k : ℕ => gammaOpt H B k) ~[atTop] (fun k : ℕ => H * Real.log B / (2 * (k:ℝ)^2)) := by
  have hb : 0 < Real.log B := Real.log_pos hB
  have hc : H * Real.log B / 2 ≠ 0 := by positivity
  apply Asymptotics.isEquivalent_of_tendsto_one
  · filter_upwards [eventually_ge_atTop 1] with k hk hv
    have hk0 : (0:ℝ) < k := by exact_mod_cast hk
    exfalso
    have : 0 < H * Real.log B / (2 * (k:ℝ)^2) := by positivity
    linarith only [this, hv]
  · have h := (gammaOpt_tendsto (H := H) hB).div_const (H * Real.log B / 2)
    rw [div_self hc] at h
    apply h.congr'
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (k:ℝ) ≠ 0 := by positivity
    simp only [Pi.div_apply]
    field_simp
    ring

/-! ### Two equal nearest distances -/

/-- `b_0 = 1` and `b_{i+1} = (t_{i+1} + t_i) / (t_{i+1} - t_i)`. -/
def bcoef (t : ℕ → ℝ) (j : ℕ) : ℝ := if j = 0 then 1 else weight t (j-1)

/-- `b_{j-1}`, with `b_{-1} = 0`. -/
def bprev (t : ℕ → ℝ) (j : ℕ) : ℝ := if j = 0 then 0 else bcoef t (j-1)

/-- `∑_{i=0}^{k} b_i`. -/
def bsum (t : ℕ → ℝ) (n : ℕ) : ℝ := ∑ j ∈ range (n+2), bcoef t j

/-- `Q = (1 + ∑_{i=0}^{k} (1 - τ_i) (b_i + b_{i-1})) / 2`. -/
def Qc (t : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 + ∑ j ∈ range (n+2), (1 - ext t j) * (bcoef t j + bprev t j)) / 2

/-- The optimal alternating margin with equal nearest distances `ρ`. -/
def jointOpt (t : ℕ → ℝ) (n : ℕ) (H ρ : ℝ) : ℝ := min (H / bsum t n) (ρ / Qc t n)

theorem bsum_eq (t : ℕ → ℝ) (n : ℕ) : bsum t n = 1 + denom t n := by
  rw [bsum, sum_range_succ', denom]
  simp [bcoef, add_comm]

/-- The normalized gap on the extended grid, which vanishes at `τ 0 = 0`. -/
def jv (t d : ℕ → ℝ) (j : ℕ) : ℝ := if j = 0 then 0 else raw t d (j-1)

/-- The slope differences `u = (D_0, v_0, …, v_{k-1})` on the extended grid. -/
def ju (t d : ℕ → ℝ) : ℕ → ℝ := slope (ext t) (jv t d)

theorem ju_zero {t : ℕ → ℝ} (d : ℕ → ℝ) (hp : 0 < t 0) : ju t d 0 = d 0 := by
  simp [ju, slope, jv, ext, raw, hp.ne']

theorem ju_succ (t d : ℕ → ℝ) (i : ℕ) : ju t d (i+1) = slope t (raw t d) i := by
  simp [ju, slope, jv, ext]

theorem anchored_two (t d : ℕ → ℝ) :
    eslopes t (fun _ => (0:ℝ)) (two (raw t d)) = two (ju t d) := by
  have e : anchored (fun _ => (0:ℝ)) (two (raw t d)) = two (jv t d) := by
    funext g j
    fin_cases g <;> cases j <;> simp [anchored, two, jv]
  funext g i
  simp only [eslopes, slopes, e]
  fin_cases g <;> simp [two, ju, slope]

theorem acost_rho (t : ℕ → ℝ) (σ : Fin 2 → ℕ → ℝ) (ρ : ℝ) (n : ℕ) :
    acost t (fun _ => ρ) σ n = acost t (fun _ => (0:ℝ)) σ n := by
  have h := acost_scale t σ ρ zero_le_one n
  simp only [one_mul] at h
  exact h

theorem drop_rho (t : ℕ → ℝ) (σ : Fin 2 → ℕ → ℝ) (ρ : ℝ) (n : ℕ) (g : Fin 2) :
    drop t (fun _ => ρ) σ n g = drop t (fun _ => (0:ℝ)) σ n g := by
  have h := drop_scale t σ ρ zero_le_one n g
  simp only [one_mul] at h
  exact h

theorem two_max (x : ℝ) : 2 * max x 0 - x = |x| := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, abs_of_nonneg h]
    ring
  · rw [max_eq_right h, abs_of_nonpos h]
    ring

theorem two_shift_sum (u : ℕ → ℝ) (i : ℕ) :
    2 * shift (two u) i - u i = |u 0| + ∑ j ∈ range i, |u (j+1) - u j| := by
  induction i with
  | zero =>
    simp only [shift, range_zero, sum_empty, add_zero]
    rw [two_sup, two_max]
  | succ i ih =>
    rw [shift_succ, two_jump, sum_range_succ]
    linarith only [ih, two_max (u (i+1) - u i)]

theorem abel_sum (e τ : ℕ → ℝ) (N : ℕ) :
    ∑ i ∈ range N, (∑ j ∈ range (i+1), e j) * (τ (i+1) - τ i) =
      ∑ j ∈ range N, e j * (τ N - τ j) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, ih, sum_range_succ (fun j => e j * (τ (N+1) - τ j))]
    have h : ∑ j ∈ range N, e j * (τ (N+1) - τ j) =
        ∑ j ∈ range N, e j * (τ N - τ j) + (∑ j ∈ range N, e j) * (τ (N+1) - τ N) := by
      rw [sum_mul, ← sum_add_distrib]
      apply sum_congr rfl
      intro j _
      ring
    rw [h, sum_range_succ]
    ring

/-- The increments `|u_j - u_{j-1}|` with `u_{-1} = 0`. -/
def jinc (u : ℕ → ℝ) (j : ℕ) : ℝ := if j = 0 then |u 0| else |u j - u (j-1)|

/-- The extended cost and the two drops for the two-row table of ordinary gaps `d`. -/
theorem joint_formulas {n : ℕ} {t d : ℕ → ℝ} (ht : ∀ i ≤ n, t i < t (i+1)) (hp : 0 < t 0)
    (h1 : t (n+1) = 1) (hd : changes d n) (ρ : ℝ) :
    acost t (fun _ => ρ) (two (raw t d)) n = ∑ j ∈ range (n+2), |ju t d j| ∧
    drop t (fun _ => ρ) (two (raw t d)) n 0 + drop t (fun _ => ρ) (two (raw t d)) n 1 =
      ∑ j ∈ range (n+2), jinc (ju t d) j * (1 - ext t j) ∧
    drop t (fun _ => ρ) (two (raw t d)) n 1 - drop t (fun _ => ρ) (two (raw t d)) n 0 =
      d (n+1) := by
  have hpos (j : ℕ) (hj : j ≤ n+1) : 0 < t j := hp.trans_le (grid_mono ht (Nat.zero_le j) hj)
  have hτ := ext_strict ht hp
  set u := ju t d with hu
  have halt : ∀ i < n+1, (u i ≤ 0 ∧ 0 ≤ u (i+1)) ∨ (0 ≤ u i ∧ u (i+1) ≤ 0) := by
    intro i hi
    cases i with
    | zero =>
      rw [hu, ju_zero d hp, ju_succ]
      rcases (sec_sign ht hpos hd 0 (Nat.zero_le n)).1 with ⟨a, _, c⟩ | ⟨a, _, c⟩
      · exact Or.inl ⟨a.le, c⟩
      · exact Or.inr ⟨a.le, c⟩
    | succ i =>
      rw [hu, ju_succ, ju_succ]
      rcases (sec_sign ht hpos hd i (by omega)).1 with ⟨_, a, b⟩ | ⟨_, a, b⟩ <;>
        rcases (sec_sign ht hpos hd (i+1) (by omega)).1 with ⟨c, _, e⟩ | ⟨c, _, e⟩
      · exact False.elim (not_lt.mpr a.le c)
      · exact Or.inr ⟨b, e⟩
      · exact Or.inl ⟨b, e⟩
      · exact False.elim (not_lt.mpr a.le c)
  have hdrop (g : Fin 2) : drop t (fun _ => ρ) (two (raw t d)) n g =
      ∑ i ∈ range (n+2), (shift (two u) i - two u g i) * (ext t (i+1) - ext t i) := by
    rw [drop_rho, drop, anchored_two]
  refine ⟨?_, ?_, ?_⟩
  · rw [acost_rho, acost, anchored_two, two_alternating u (n+1) halt]
  · rw [hdrop, hdrop, ← sum_add_distrib]
    have e : ∀ i ∈ range (n+2), (shift (two u) i - two u 0 i) * (ext t (i+1) - ext t i) +
        (shift (two u) i - two u 1 i) * (ext t (i+1) - ext t i) =
        (∑ j ∈ range (i+1), jinc u j) * (ext t (i+1) - ext t i) := by
      intro i _
      have hs := two_shift_sum u i
      have hj : ∑ j ∈ range (i+1), jinc u j = |u 0| + ∑ j ∈ range i, |u (j+1) - u j| := by
        rw [sum_range_succ']
        simp [jinc, add_comm]
      rw [hj, ← hs]
      simp only [two, Fin.val_zero, Fin.val_one, if_true, one_ne_zero, if_false]
      ring
    rw [sum_congr rfl e, abel_sum, ext_succ, h1]
  · rw [hdrop, hdrop, ← sum_sub_distrib]
    have e : ∀ i ∈ range (n+2), (shift (two u) i - two u 1 i) * (ext t (i+1) - ext t i) -
        (shift (two u) i - two u 0 i) * (ext t (i+1) - ext t i) =
        jv t d (i+1) - jv t d i := by
      intro i hi
      have hs := slope_mul (f := jv t d) (hτ i (Nat.le_of_lt_succ (mem_range.mp hi)))
      simp only [two, Fin.val_zero, Fin.val_one, if_true, one_ne_zero, if_false, hu, ju]
      linarith only [hs]
    rw [sum_congr rfl e, sum_range_sub]
    simp [jv, raw, h1]

theorem ju_abs {n : ℕ} {t d : ℕ → ℝ} (ht : ∀ i ≤ n, t i < t (i+1)) (hp : 0 < t 0)
    (hd : changes d n) {j : ℕ} (hj : j ≤ n+1) :
    |ju t d j| = if j = 0 then |d 0| else
      (t (j-1) * |d (j-1)| + t j * |d j|) / (t j - t (j-1)) := by
  have hpos (j : ℕ) (hj : j ≤ n+1) : 0 < t j := hp.trans_le (grid_mono ht (Nat.zero_le j) hj)
  cases j with
  | zero => simp [ju_zero d hp]
  | succ i =>
    rw [ju_succ]
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    exact (sec_sign ht hpos hd i (by omega)).2

/-- Under alternation every increment is the sum of the adjacent magnitudes. -/
theorem jinc_eq {n : ℕ} {t d : ℕ → ℝ} (ht : ∀ i ≤ n, t i < t (i+1)) (hp : 0 < t 0)
    (hd : changes d n) {j : ℕ} (hj : j ≤ n+1) :
    jinc (ju t d) j = |ju t d j| + (if j = 0 then 0 else |ju t d (j-1)|) := by
  have hpos (j : ℕ) (hj : j ≤ n+1) : 0 < t j := hp.trans_le (grid_mono ht (Nat.zero_le j) hj)
  cases j with
  | zero => simp [jinc]
  | succ i =>
    simp only [jinc, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    have key : (ju t d i ≤ 0 ∧ 0 ≤ ju t d (i+1)) ∨ (0 ≤ ju t d i ∧ ju t d (i+1) ≤ 0) := by
      cases i with
      | zero =>
        rw [ju_zero d hp, ju_succ]
        rcases (sec_sign ht hpos hd 0 (Nat.zero_le n)).1 with ⟨a, _, c⟩ | ⟨a, _, c⟩
        · exact Or.inl ⟨a.le, c⟩
        · exact Or.inr ⟨a.le, c⟩
      | succ i =>
        rw [ju_succ, ju_succ]
        rcases (sec_sign ht hpos hd i (by omega)).1 with ⟨_, a, b⟩ | ⟨_, a, b⟩ <;>
          rcases (sec_sign ht hpos hd (i+1) (by omega)).1 with ⟨c, _, e⟩ | ⟨c, _, e⟩
        · exact False.elim (not_lt.mpr a.le c)
        · exact Or.inr ⟨b, e⟩
        · exact Or.inl ⟨b, e⟩
        · exact False.elim (not_lt.mpr a.le c)
    rcases key with ⟨a, b⟩ | ⟨a, b⟩
    · rw [abs_of_nonneg (by linarith only [a, b] : 0 ≤ ju t d (i+1) - ju t d i),
        abs_of_nonneg b, abs_of_nonpos a]
      ring
    · rw [abs_of_nonpos (by linarith only [a, b] : ju t d (i+1) - ju t d i ≤ 0),
        abs_of_nonpos b, abs_of_nonneg a]
      ring

theorem ju_ge {n : ℕ} {t d : ℕ → ℝ} {γ : ℝ} (ht : ∀ i ≤ n, t i < t (i+1)) (hp : 0 < t 0)
    (hd : changes d n) (hγ : ∀ j ≤ n+1, γ ≤ |d j|) {j : ℕ} (hj : j ≤ n+1) :
    γ * bcoef t j ≤ |ju t d j| := by
  have hpos (j : ℕ) (hj : j ≤ n+1) : 0 < t j := hp.trans_le (grid_mono ht (Nat.zero_le j) hj)
  rw [ju_abs ht hp hd hj]
  cases j with
  | zero => simpa [bcoef] using hγ 0 (Nat.zero_le _)
  | succ i =>
    simp only [bcoef, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, weight]
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ (sub_pos.mpr (ht i (by omega))).le
    nlinarith only [mul_le_mul_of_nonneg_left (hγ i (by omega)) (hpos i (by omega)).le,
      mul_le_mul_of_nonneg_left (hγ (i+1) hj) (hpos (i+1) hj).le]

theorem ju_const {n : ℕ} {t : ℕ → ℝ} {γ : ℝ} (ht : ∀ i ≤ n, t i < t (i+1)) (hp : 0 < t 0)
    (hγ : 0 < γ) {j : ℕ} (hj : j ≤ n+1) :
    |ju t (fun j => (-1:ℝ)^j * γ) j| = γ * bcoef t j := by
  rw [ju_abs ht hp (alternating_changes hγ n) hj]
  cases j with
  | zero => simp [bcoef, alternating_abs γ hγ.le, hγ.le]
  | succ i =>
    simp only [bcoef, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, weight,
      alternating_abs γ hγ.le]
    ring

theorem one_sub_ext_nonneg {n : ℕ} {t : ℕ → ℝ} (ht : ∀ i ≤ n, t i < t (i+1))
    (h1 : t (n+1) = 1) {j : ℕ} (hj : j ≤ n+1) : 0 ≤ 1 - ext t j := by
  cases j with
  | zero => simp [ext]
  | succ i =>
    rw [ext_succ, sub_nonneg, ← h1]
    exact grid_mono ht (by omega) le_rfl

theorem joint_lower {n : ℕ} {t d : ℕ → ℝ} {γ ρ : ℝ} (ht : ∀ i ≤ n, t i < t (i+1))
    (hp : 0 < t 0) (h1 : t (n+1) = 1) (hd : changes d n) (hγ : ∀ j ≤ n+1, γ ≤ |d j|) :
    γ * bsum t n ≤ acost t (fun _ => ρ) (two (raw t d)) n ∧
    γ * Qc t n ≤ max (drop t (fun _ => ρ) (two (raw t d)) n 0)
      (drop t (fun _ => ρ) (two (raw t d)) n 1) := by
  obtain ⟨hc, hs, hdiff⟩ := joint_formulas ht hp h1 hd ρ
  refine ⟨?_, ?_⟩
  · rw [hc, bsum, mul_sum]
    exact sum_le_sum fun j hj => ju_ge ht hp hd hγ (Nat.le_of_lt_succ (mem_range.mp hj))
  · have hsum : γ * ∑ j ∈ range (n+2), (1 - ext t j) * (bcoef t j + bprev t j) ≤
        ∑ j ∈ range (n+2), jinc (ju t d) j * (1 - ext t j) := by
      rw [mul_sum]
      apply sum_le_sum
      intro j hj
      have hj' : j ≤ n+1 := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [jinc_eq ht hp hd hj']
      have hprev : γ * bprev t j ≤ (if j = 0 then 0 else |ju t d (j-1)|) := by
        cases j with
        | zero => simp [bprev]
        | succ i =>
          simp only [bprev, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
          exact ju_ge ht hp hd hγ (by omega)
      have hw := one_sub_ext_nonneg ht h1 hj'
      have := mul_le_mul_of_nonneg_right (add_le_add (ju_ge ht hp hd hγ hj') hprev) hw
      linarith only [this]
    have hlast := hγ (n+1) le_rfl
    rw [← hdiff] at hlast
    have hm : max (drop t (fun _ => ρ) (two (raw t d)) n 0)
        (drop t (fun _ => ρ) (two (raw t d)) n 1) =
        (drop t (fun _ => ρ) (two (raw t d)) n 0 + drop t (fun _ => ρ) (two (raw t d)) n 1 +
          |drop t (fun _ => ρ) (two (raw t d)) n 1 - drop t (fun _ => ρ) (two (raw t d)) n 0|)
          / 2 := by
      rcases le_total (drop t (fun _ => ρ) (two (raw t d)) n 0)
        (drop t (fun _ => ρ) (two (raw t d)) n 1) with h | h
      · rw [max_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
        ring
      · rw [max_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
        ring
    rw [hm, Qc]
    linarith only [hsum, hlast, hs]

theorem joint_exact {n : ℕ} {t : ℕ → ℝ} {γ ρ : ℝ} (ht : ∀ i ≤ n, t i < t (i+1))
    (hp : 0 < t 0) (h1 : t (n+1) = 1) (hγ : 0 < γ) :
    acost t (fun _ => ρ) (two (raw t (fun j => (-1:ℝ)^j * γ))) n = γ * bsum t n ∧
    drop t (fun _ => ρ) (two (raw t (fun j => (-1:ℝ)^j * γ))) n 0 ≤ γ * Qc t n ∧
    drop t (fun _ => ρ) (two (raw t (fun j => (-1:ℝ)^j * γ))) n 1 ≤ γ * Qc t n := by
  have hd := alternating_changes hγ n
  obtain ⟨hc, hs, hdiff⟩ := joint_formulas ht hp h1 hd ρ
  have hsum : ∑ j ∈ range (n+2), jinc (ju t (fun j => (-1:ℝ)^j * γ)) j * (1 - ext t j) =
      γ * ∑ j ∈ range (n+2), (1 - ext t j) * (bcoef t j + bprev t j) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j hj
    have hj' : j ≤ n+1 := Nat.le_of_lt_succ (mem_range.mp hj)
    rw [jinc_eq ht hp hd hj', ju_const ht hp hγ hj']
    cases j with
    | zero => simp [bprev]; ring
    | succ i =>
      simp only [bprev, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      rw [ju_const ht hp hγ (by omega)]
      ring
  have hlast : |(-1:ℝ)^(n+1) * γ| = γ := alternating_abs γ hγ.le (n+1)
  rw [hsum] at hs
  refine ⟨?_, ?_, ?_⟩
  · rw [hc, bsum, mul_sum]
    exact sum_congr rfl fun j hj => ju_const ht hp hγ (Nat.le_of_lt_succ (mem_range.mp hj))
  · rw [Qc]
    have := neg_abs_le ((-1:ℝ)^(n+1) * γ)
    rw [hlast] at this
    linarith only [hs, hdiff, this]
  · rw [Qc]
    have := le_abs_self ((-1:ℝ)^(n+1) * γ)
    rw [hlast] at this
    linarith only [hs, hdiff, this]

theorem bsum_pos {n : ℕ} {t : ℕ → ℝ} (ht : ∀ i ≤ n, t i < t (i+1)) (hp : 0 < t 0) :
    0 < bsum t n := by
  have hpos (j : ℕ) (hj : j ≤ n+1) : 0 < t j := hp.trans_le (grid_mono ht (Nat.zero_le j) hj)
  rw [bsum_eq]
  linarith only [denom_pos ht hpos]

theorem Qc_pos {n : ℕ} {t : ℕ → ℝ} (ht : ∀ i ≤ n, t i < t (i+1)) (hp : 0 < t 0)
    (h1 : t (n+1) = 1) : 0 < Qc t n := by
  have hpos (j : ℕ) (hj : j ≤ n+1) : 0 < t j := hp.trans_le (grid_mono ht (Nat.zero_le j) hj)
  have hb (j : ℕ) (hj : j ≤ n+1) : 0 ≤ bcoef t j := by
    cases j with
    | zero => simp [bcoef]
    | succ i =>
      simp only [bcoef, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      exact (weight_pos ht hpos (by omega)).le
  have hs : 0 ≤ ∑ j ∈ range (n+2), (1 - ext t j) * (bcoef t j + bprev t j) := by
    apply sum_nonneg
    intro j hj
    have hj' : j ≤ n+1 := Nat.le_of_lt_succ (mem_range.mp hj)
    apply mul_nonneg (one_sub_ext_nonneg ht h1 hj') (add_nonneg (hb j hj') _)
    cases j with
    | zero => simp [bprev]
    | succ i =>
      simp only [bprev, Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
      exact hb i (by omega)
  unfold Qc
  linarith only [hs]

/-- `prop:jointmargin`, upper bound: with `t (n+1) = 1` and equal nearest distances `ρ`,
any exact sample in any pseudometric space with label half range at most `H`, compatible
at the smallest bound, realizing strictly alternating ordinary gaps of magnitude at least
`γ` has `γ ≤ min {H / ∑ b_i, ρ / Q}`. -/
theorem jointmargin_upper {X I : Type*} [PseudoMetricSpace X] [Fintype I] [Nonempty I]
    {n : ℕ} {t d : ℕ → ℝ} {H ρ γ : ℝ} (ht : ∀ i ≤ n, t i < t (i+1)) (hp : 0 < t 0)
    (h1 : t (n+1) = 1) (x : I → X) (y : I → ℝ) (q : Fin 2 → X)
    (hy : ∀ a b, y b - y a ≤ 2 * H) (hc : (exactData x y (t (n+1))).Compatible)
    (hn : ∀ g, IsNearest x (q g) ρ)
    (hgap : ∀ j ≤ n+1, (exactData x y (t j)).radius (q 0) -
      (exactData x y (t j)).radius (q 1) = d j)
    (hd : changes d n) (hγ : ∀ j ≤ n+1, γ ≤ |d j|) :
    γ ≤ jointOpt t n H ρ := by
  obtain ⟨hcost, hdrop⟩ := nearest_lower (ρ := fun _ => ρ) ht hp x y q hy hc hn
    (gap_matches x y q hgap)
  obtain ⟨l1, l2⟩ := joint_lower (ρ := ρ) ht hp h1 hd hγ
  apply le_min
  · rw [le_div_iff₀ (bsum_pos ht hp)]
    exact l1.trans hcost
  · rw [le_div_iff₀ (Qc_pos ht hp h1)]
    exact l2.trans (max_le (hdrop 0) (hdrop 1))

/-- `prop:jointmargin`, attainment: the margin `min {H / ∑ b_i, ρ / Q}` is realized with
nearest distances exactly `ρ` by planar exact records, compatible at every bound. -/
theorem jointmargin_attained {n : ℕ} {t : ℕ → ℝ} {H ρ : ℝ} (ht : ∀ i ≤ n, t i < t (i+1))
    (hp : 0 < t 0) (h1 : t (n+1) = 1) (hH : 0 < H) (hρ : 0 < ρ) :
    ∃ (x : Index 1 (n+1) → Plane) (q : Fin 2 → Plane),
      (∀ i, |x i 0| ≤ H) ∧
      (∀ i ≤ n+1, (exactData x (fun a => x a 0) (t i)).Fits (fun z => z 0)) ∧
      (∀ g, IsNearest x (q g) ρ) ∧
      changes (fun j => (-1:ℝ)^j * jointOpt t n H ρ) n ∧
      ∀ j ≤ n+1, (exactData x (fun a => x a 0) (t j)).radius (q 0) -
        (exactData x (fun a => x a 0) (t j)).radius (q 1) = (-1:ℝ)^j * jointOpt t n H ρ := by
  have hB := bsum_pos ht hp
  have hQ := Qc_pos ht hp h1
  have hγ : 0 < jointOpt t n H ρ := lt_min (div_pos hH hB) (div_pos hρ hQ)
  obtain ⟨hc, h0, h1'⟩ := joint_exact (ρ := ρ) ht hp h1 hγ
  have key : acost t (fun _ => ρ) (two (raw t (fun j => (-1:ℝ)^j * jointOpt t n H ρ))) n ≤ H ∧
      ∀ g, drop t (fun _ => ρ) (two (raw t (fun j => (-1:ℝ)^j * jointOpt t n H ρ))) n g ≤ ρ := by
    refine ⟨?_, fun g => ?_⟩
    · rw [hc]
      exact (le_div_iff₀ hB).mp (min_le_left _ _)
    · have hq : jointOpt t n H ρ * Qc t n ≤ ρ := (le_div_iff₀ hQ).mp (min_le_right _ _)
      fin_cases g
      · exact h0.trans hq
      · exact h1'.trans hq
  obtain ⟨x, q, hx, _, hf, hn, hm⟩ := (nearest_iff ht hp h1).mp key
  have hpos (j : ℕ) (hj : j ≤ n+1) : 0 < t j := hp.trans_le (grid_mono ht (Nat.zero_le j) hj)
  exact ⟨x, q, hx, hf, hn, alternating_changes hγ n, matches_gap hpos x _ q hm⟩

end
end VCC.Free
