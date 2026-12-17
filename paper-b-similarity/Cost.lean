import Prediction

/-! The least common shift of a finite table of secant slopes. -/
namespace Budget
noncomputable section
open Finset
variable {G : Type*} [Fintype G] [Nonempty G]

def shift (s : G → ℕ → ℝ) (i : ℕ) : ℝ :=
  univ.sup' univ_nonempty (fun g => s g 0) +
  ∑ j ∈ range i, univ.sup' univ_nonempty (fun g => s g (j+1) - s g j)

def cost (s : G → ℕ → ℝ) (n : ℕ) :=
  shift s n - univ.inf' univ_nonempty (fun g => s g n)

def Valid (s : G → ℕ → ℝ) (n : ℕ) (H : ℝ) (p : ℕ → ℝ) : Prop :=
  (∀ g i, i ≤ n → 0 ≤ p i - s g i ∧ p i - s g i ≤ H) ∧
  (∀ g i, i < n → p i - s g i ≤ p (i+1) - s g (i+1))

theorem shift_succ (s : G → ℕ → ℝ) (i : ℕ) :
    shift s (i+1) = shift s i + univ.sup' univ_nonempty
      (fun g => s g (i+1) - s g i) := by
  unfold shift
  rw [sum_range_succ, add_assoc]

theorem shift_mono (s : G → ℕ → ℝ) (g : G) :
    Monotone (fun i => shift s i - s g i) := by
  apply monotone_nat_of_le_succ
  intro i
  dsimp only
  rw [shift_succ]
  linarith only [le_sup' (fun k => s k (i+1) - s k i) (mem_univ g)]

theorem shift_bounds (s : G → ℕ → ℝ) (g : G) {i n : ℕ} (hi : i ≤ n) :
    0 ≤ shift s i - s g i ∧ shift s i - s g i ≤ cost s n := by
  constructor
  · refine le_trans ?_ (shift_mono s g (Nat.zero_le i))
    simp only [shift, range_zero, sum_empty, add_zero, sub_nonneg]
    exact le_sup' (fun k => s k 0) (mem_univ g)
  · exact le_trans (shift_mono s g hi)
      (sub_le_sub_left (inf'_le (fun k => s k n) (mem_univ g)) _)

theorem minimal_shift {s : G → ℕ → ℝ} {n : ℕ} {H : ℝ} {p : ℕ → ℝ}
    (hp : Valid s n H p) (i : ℕ) (hi : i ≤ n) : shift s i ≤ p i := by
  induction i with
  | zero =>
    simp only [shift, range_zero, sum_empty, add_zero]
    exact sup'_le _ _ fun g _ => sub_nonneg.mp (hp.1 g 0 hi).1
  | succ i ih =>
    rw [shift_succ]
    have h := ih (by omega)
    rw [add_comm, ← le_sub_iff_add_le]
    exact sup'_le _ _ fun g _ => by linarith only [h, hp.2 g i hi]

theorem cost_iff (s : G → ℕ → ℝ) (n : ℕ) (H : ℝ) :
    cost s n ≤ H ↔ ∃ p, Valid s n H p := by
  constructor
  · intro h
    refine ⟨shift s, fun g i hi => ?_, fun g i _ => shift_mono s g (Nat.le_succ i)⟩
    have hh := shift_bounds s g hi
    exact ⟨hh.1, hh.2.trans h⟩
  · rintro ⟨p,hp⟩
    obtain ⟨g,_,hg⟩ := exists_mem_eq_inf' univ_nonempty (fun k => s k n)
    unfold cost
    rw [hg]
    exact (sub_le_sub (minimal_shift hp n le_rfl) (le_refl _)).trans (hp.1 g n le_rfl).2

def slope (t v : ℕ → ℝ) (i : ℕ) :=
  (v (i+1) - v i) / (t (i+1) - t i)
def slopes (t : ℕ → ℝ) (w : G → ℕ → ℝ) (g : G) := slope t (w g)

def Supported (t v : ℕ → ℝ) (n : ℕ) (H : ℝ) : Prop :=
  ∀ i ≤ n+1, ∃ c, 0 ≤ c ∧ c ≤ H ∧
    ∀ j ≤ n+1, v j ≤ v i - c * (t j - t i)

theorem support_slopes {t v : ℕ → ℝ} {n : ℕ} {H : ℝ}
    (ht : ∀ i ≤ n, t i < t (i+1)) (hs : Supported t v n H) :
    (∀ i ≤ n, 0 ≤ -slope t v i ∧ -slope t v i ≤ H) ∧
    (∀ i < n, -slope t v i ≤ -slope t v (i+1)) := by
  have bound (i : ℕ) (hi : i ≤ n) := sub_pos.mpr (ht i hi)
  constructor
  · intro i hi
    obtain ⟨a,ha,_,h⟩ := hs i (by omega)
    obtain ⟨b,_,hb,k⟩ := hs (i+1) (by omega)
    have h₁ : slope t v i ≤ -a := (div_le_iff₀ (bound i hi)).mpr (by
      linarith only [h (i+1) (by omega)])
    have h₂ : -b ≤ slope t v i := (le_div_iff₀ (bound i hi)).mpr (by
      linarith only [k i (by omega)])
    constructor <;> linarith only [h₁,h₂,ha,hb]
  · intro i hi
    obtain ⟨a,_,_,h⟩ := hs (i+1) (by omega)
    apply neg_le_neg
    apply le_trans (b := -a)
    · apply (div_le_iff₀ (bound _ hi)).mpr
      linarith only [h (i+1+1) (by omega)]
    · apply (le_div_iff₀ (bound _ (by omega : i ≤ n))).mpr
      linarith only [h i (by omega)]

theorem necessary {t : ℕ → ℝ} {w : G → ℕ → ℝ} {n : ℕ} {H : ℝ}
    (ht : ∀ i ≤ n, t i < t (i+1)) (b : ℕ → ℝ)
    (hs : ∀ g, Supported t (fun i => w g i - b i) n H) :
    cost (slopes t w) n ≤ H := by
  apply (cost_iff _ _ _).mpr
  have e (g : G) (i : ℕ) :
      slope t b i - slopes t w g i = -slope t (fun k => w g k - b k) i := by
    unfold slopes slope
    ring
  refine ⟨slope t b, ?_, ?_⟩
  · intro g i hi
    rw [e]
    exact (support_slopes ht (hs g)).1 i hi
  · intro g i hi
    rw [e,e]
    exact (support_slopes ht (hs g)).2 i hi
end
end Budget
