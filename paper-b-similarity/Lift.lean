import Cost
namespace Budget
noncomputable section
open Finset
variable {G : Type*} [Fintype G] [Nonempty G]

def integral (t p : ℕ → ℝ) (j : ℕ) :=
  ∑ i ∈ range j, p i * (t (i+1) - t i)

theorem chord_bound (t v c : ℕ → ℝ) (n : ℕ)
    (ht : ∀ i ≤ n, t i < t (i+1)) (hc : Monotone c)
    (h : ∀ i ≤ n, v (i+1) - v i = -c i * (t (i+1) - t i))
    (k : ℕ) (hk : k ≤ n) (j : ℕ) (hj : j ≤ n+1) :
    v j ≤ (v k + c k * t k) - c k * t j := by
  have aux (i : ℕ) (hi : i ≤ n) :
      (v (i+1) + c k * t (i+1)) - (v i + c k * t i) =
      (c k - c i) * (t (i+1) - t i) := by linarith only [h i hi]
  rcases le_total k j with he | he
  · induction j, he using Nat.le_induction with
    | base => linarith
    | succ i hi ih =>
      have hd := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hc hi))
        (sub_pos.mpr (ht i (by omega))).le
      linarith only [ih (by omega), aux i (by omega),hd]
  · have lower : ∀ l, j ≤ l → l ≤ k → v j + c k * t j ≤ v l + c k * t l := by
      intro l hl
      induction l, hl using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ i _ ih =>
        intro hlk
        have hd := mul_nonneg (sub_nonneg.mpr (hc (by omega : i ≤ k)))
          (sub_pos.mpr (ht i (by omega))).le
        linarith only [ih (by omega), aux i (by omega),hd]
    linarith only [lower k he le_rfl]

theorem knots {t v c : ℕ → ℝ} {n : ℕ}
    (h : ∀ i ≤ n, v (i+1) - v i = -c i * (t (i+1) - t i))
    (j : ℕ) (hj : j ≤ n+1) :
    ∃ k : Fin (n+1), v j = (v k.val + c k.val * t k.val) - c k.val * t j := by
  by_cases hb : j ≤ n
  · exact ⟨⟨j,Nat.lt_succ_of_le hb⟩, by simp⟩
  · have he : j = n+1 := by omega
    subst j
    refine ⟨⟨n,Nat.lt_succ_self _⟩,?_⟩
    dsimp only
    linarith only [h n le_rfl]

/-- A realization by m(n+1) affine lines, with intercept at least the
magnitude of the slope. The additive shift is common to all groups. -/
theorem lift {t : ℕ → ℝ} {w : G → ℕ → ℝ} {n : ℕ} {H : ℝ}
    (ht : ∀ i ≤ n, t i < t (i+1))
    (h : cost (slopes t w) n ≤ H) :
    ∃ (b : ℕ → ℝ) (d c : G → Fin (n+1) → ℝ),
    (∀ g k, 0 ≤ c g k ∧ c g k ≤ H ∧ c g k ≤ d g k) ∧
    ∀ g j, j ≤ n+1 →
      (∀ k, w g j - b j ≤ d g k - c g k * t j) ∧
      (∃ k, w g j - b j = d g k - c g k * t j) := by
  let s := slopes t w
  let p := shift s
  let v := fun g j => w g j - integral t p j
  let z := fun g i => p i - s g i
  have hm (g : G) : Monotone (z g) := shift_mono s g
  have inc (g : G) (i : ℕ) (hi : i ≤ n) :
      v g (i+1) - v g i = -z g i * (t (i+1) - t i) := by
    have eq : s g i * (t (i+1) - t i) = w g (i+1) - w g i :=
      div_mul_cancel₀ _ (sub_pos.mpr (ht i hi)).ne'
    unfold v integral z
    rw [sum_range_succ]
    linarith only [eq]
  let a := fun g (k : Fin (n+1)) => v g k.val + z g k.val * t k.val
  let K := univ.sup' univ_nonempty (fun r : G × Fin (n+1) => H - a r.1 r.2)
  refine ⟨fun j => integral t p j - K, fun g k => a g k + K, fun g k => z g k.val, ?_, ?_⟩
  · intro g k
    have he := shift_bounds s g (show k.val ≤ n by omega)
    have hb : z g k.val ≤ H := he.2.trans h
    have hK : H - a g k ≤ K :=
      le_sup' (fun r : G × Fin (n+1) => H - a r.1 r.2) (mem_univ (g,k))
    exact ⟨he.1, hb, by dsimp only; linarith only [hb,hK]⟩
  · intro g j hj
    constructor
    · intro k
      have he : v g j ≤ a g k - z g k.val * t j :=
        chord_bound t (v g) (z g) n ht (hm g) (inc g) k.val (by omega) j hj
      unfold v at he
      dsimp only
      linarith only [he]
    · obtain ⟨k,hk⟩ := knots (inc g) j hj
      change v g j = a g k - z g k.val * t j at hk
      refine ⟨k,?_⟩
      unfold v at hk
      dsimp only
      linarith only [hk]
end
end Budget
