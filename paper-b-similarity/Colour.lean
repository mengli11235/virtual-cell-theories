import Incidence
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Weak hypergraph colouring and the inverse scalar threshold. -/
namespace DesignRisk
noncomputable section
open Finset
variable {X I G : Type*} [PseudoMetricSpace X] [Fintype I] [Nonempty I]
namespace Layout
variable (D : Layout X I G)

def hasColours (n : ℕ) :=
  ∃ c : I → ℕ, (∀ i, c i < n) ∧
    ∀ g : G, ∃ a ∈ D.e g, ∃ b ∈ D.e g, c a ≠ c b

theorem from_colours {k : ℕ} (hk : 0 < k) (hc : D.hasColours (k+1)) :
    ∃ y : I → ℝ, RangeOne y ∧ ∀ g, D.rad y g ≤ 11 - 1 / (k:ℝ) := by
  obtain ⟨c,hc,he⟩ := hc
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  let y := fun i => 2 * (c i : ℝ) / k - 1
  have hy : RangeOne y := by
    intro i
    have h : (c i:ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ (hc i)
    have hu := (div_le_iff₀ hp).mpr (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
    unfold y
    constructor
    · linarith only [div_nonneg (by positivity : (0:ℝ) ≤ 2*(c i:ℝ)) hp.le]
    · linarith only [hu]
  refine ⟨y, hy, fun g => ?_⟩
  have aux (a b : I) (ha : a ∈ D.e g) (hb : b ∈ D.e g) (hlt : c a < c b) :
      2 / (k:ℝ) ≤ D.gap y g := by
    apply le_trans _ (D.gap_ge y ha hb)
    have hh : (c a:ℝ) + 1 ≤ c b := by exact_mod_cast hlt
    unfold y
    rw [sub_sub_sub_cancel_right, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [hh]) hp.le
  obtain ⟨a,ha,b,hb,hab⟩ := he g
  rw [D.radius_formula hy]
  rcases lt_or_gt_of_ne hab with h | h
  · linarith only [show 2 / (k:ℝ) = 2 * (1/k) by ring, aux a b ha hb h]
  · linarith only [show 2 / (k:ℝ) = 2 * (1/k) by ring, aux b a hb ha h]

theorem binning {k : ℕ} (hk : 0 < k) {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ k) :
    ∃ j : ℕ, j < k ∧ (j:ℝ) ≤ s ∧ s ≤ (j:ℝ) + 1 := by
  by_cases he : s < k
  · exact ⟨⌊s⌋₊,(Nat.floor_lt hs).mpr he, Nat.floor_le hs,(Nat.lt_floor_add_one s).le⟩
  · refine ⟨k-1,by omega,?_⟩
    rw [Nat.cast_sub hk,Nat.cast_one]
    constructor <;> linarith

theorem obstruction {k : ℕ} (hk : 0 < k) (hn : ¬D.hasColours k) {y : I → ℝ}
    (hy : RangeOne y) : ∃ g, 11 - 1 / (k:ℝ) ≤ D.rad y g := by
  have hp : (0:ℝ) < k := by exact_mod_cast hk
  let s := fun i => ((y i+1) * (k:ℝ))/2
  have hs (i : I) : ∃ j : ℕ, j < k ∧ (j:ℝ) ≤ s i ∧ s i ≤ (j:ℝ)+1 := by
    apply binning hk <;> unfold s <;> nlinarith [(hy i).1,(hy i).2]
  choose c hc using hs
  by_contra! h
  apply hn
  refine ⟨c,fun i => (hc i).1,fun g => ?_⟩
  obtain ⟨a,ha,b,hb,hg⟩ := D.witnesses y g
  refine ⟨a,ha,b,hb,fun he => ?_⟩
  have low := (hc a).2.1
  rw [he] at low
  have hu := (hc b).2.2
  unfold s at hu low
  have hv : y b - y a ≤ 2 / (k:ℝ) :=
    (le_div_iff₀ hp).mpr (by linarith only [low,hu])
  have h' := h g
  rw [D.radius_formula hy, hg] at h'
  linarith only [show 2 / (k:ℝ) = 2 * (1/k) by ring,hv,h']

theorem optimum {k : ℕ} (hk : 0 < k) (hc : D.hasColours (k+1)) (hn : ¬D.hasColours k) :
    (∃ y : I → ℝ, RangeOne y ∧ ∀ g, D.rad y g ≤ 11 - 1/(k:ℝ)) ∧
    (∀ y : I → ℝ, RangeOne y → ∃ g, 11 - 1/(k:ℝ) ≤ D.rad y g) :=
  ⟨D.from_colours hk hc,fun _ hy => D.obstruction hk hn hy⟩

theorem bicolour_iff :
    D.hasColours 2 ↔ ∃ y : I → ℝ, RangeOne y ∧ ∀ g, D.rad y g = 10 := by
  constructor
  · intro h
    obtain ⟨y,hy,hh⟩ := D.from_colours (by decide : 0 < 1) h
    refine ⟨y,hy,fun g => le_antisymm ?_ (D.minimum hy g)⟩
    have ht := hh g
    norm_num at ht
    exact ht
  · rintro ⟨y,hy,h⟩
    classical
    by_contra hn
    obtain ⟨g,hg⟩ := D.obstruction (by decide : 0 < 2) hn hy
    rw [h] at hg
    norm_num at hg

theorem gap_half (hn : ¬D.hasColours 2) {y : I → ℝ} (hy : RangeOne y) :
    ∃ g, 21 / 2 ≤ D.rad y g := by
  obtain ⟨g,hg⟩ := D.obstruction (by decide : 0 < 2) hn hy
  exact ⟨g, by norm_num at hg ⊢; linarith only [hg]⟩
end Layout
end
end DesignRisk
