import Realization

/-!
# Uniform nonzero label uncertainty on the real line
The exact one dimensional ceiling disappears for any fixed positive half-width.
One exact function equal to zero fits every training interval. The observed
interval centres need not themselves be Lipschitz at the tested budgets.
-/
namespace VCC
namespace Realization
namespace Design
noncomputable section
open Finset
variable {m : ℕ} {J : Type*} (D : Design m J)

def linePoint (i : Anchor m J) : ℝ :=
  D.posY i.1 + (if i.2.2 then D.r i.2.1 else -D.r i.2.1)

def reading (i : Anchor m J) : ℝ :=
  if i.2.2 then D.c i.1 i.2.1 else -D.c i.1 i.2.1

theorem base_pos : 0 < D.B := by
  unfold B
  linarith only [sq_nonneg D.cap, D.pos]

theorem reading_le (i : Anchor m J) : |D.reading i| ≤ D.c i.1 i.2.1 := by
  unfold reading
  split <;> simp [abs_of_pos (D.c_pos _ _)]

theorem reading_bound (i : Anchor m J) : |D.reading i| ≤ D.B := by
  apply (D.reading_le i).trans
  unfold c
  linarith only [sq_nonneg (D.s i.2.1), (D.scores i.1 i.2.1).1]

theorem line_local (g : Fin (m+1)) (j : J) (b : Bool) :
    dist (D.linePoint (g,j,b)) (D.posY g) = D.r j := by
  cases b <;> simp [linePoint, Real.dist_eq, abs_of_pos (D.r_pos j)]

theorem line_remote {g k : Fin (m+1)} (h : g ≠ k) (j : J) (b : Bool) :
    2 * D.R ≤ dist (D.linePoint (k,j,b)) (D.posY g) := by
  have he := dist_triangle (D.posY k) (D.linePoint (k,j,b)) (D.posY g)
  rw [dist_comm (D.posY k) (D.linePoint _), D.line_local] at he
  have ht := D.target_separation (Ne.symm h)
  rw [target, target, plane_dist, sub_self, zero_pow (by decide : 2 ≠ 0),
      zero_add, Real.sqrt_sq_eq_abs, ← Real.dist_eq] at ht
  linarith only [ht, he, D.r_le j]

theorem line_floor (g : Fin (m+1)) (j : J) (i : Anchor m J) :
    D.base (D.s j) + D.a g j ≤ D.s j * dist (D.linePoint i) (D.posY g) - D.c i.1 i.2.1 := by
  obtain ⟨k,l,b⟩ := i
  by_cases h : g = k
  · subst k
    have he := D.cone_floor g j (g,l,b)
    rw [D.local_dist] at he
    rw [D.line_local]
    exact he
  · have hd := D.line_remote h l b
    have ht := D.tangency g j j
    have hv := mul_le_mul_of_nonneg_left
      (show D.r j + D.R ≤ dist (D.linePoint (k,l,b)) (D.posY g) by linarith [D.r_le j, hd])
      (D.budget_nonneg j)
    have hr := mul_le_mul_of_nonneg_right (D.one j) D.R_pos.le
    change _ ≤ _ - D.c k l
    linarith only [ht, D.c_le_r k l, hv, hr, D.c_pos g j, D.r_le l]

def factor (W : ℝ) := W / D.B
def lineQuery (W : ℝ) (g : Fin (m+1)) := D.factor W * D.posY g

def intervals (W : ℝ) (j : J) : Panel (Anchor m J) ℝ where
  x i := D.factor W * D.linePoint i
  lo i := D.factor W * D.reading i - W
  hi i := D.factor W * D.reading i + W
  L := D.s j
  nonneg := D.budget_nonneg j

theorem factor_pos {W : ℝ} (hw : 0 < W) : 0 < D.factor W := div_pos hw D.base_pos

theorem zero_fits {W : ℝ} (hw : 0 < W) (j : J) :
    (D.intervals W j).Fits (fun _ => 0) := by
  constructor
  · intro x y
    exact le_add_of_nonneg_right (mul_nonneg (D.budget_nonneg j) dist_nonneg)
  · intro i
    have hs := mul_le_mul_of_nonneg_left (D.reading_bound i) (D.factor_pos hw).le
    have he : D.factor W * D.B = W := div_mul_cancel₀ _ D.base_pos.ne'
    rw [he, ← abs_of_pos (D.factor_pos hw), ← abs_mul] at hs
    obtain ⟨ha,hb⟩ := abs_le.mp hs
    change D.factor W * D.reading i - W ≤ 0 ∧ 0 ≤ D.factor W * D.reading i + W
    constructor <;> linarith only [ha,hb]

theorem scaled_dist {W : ℝ} (hw : 0 < W) (i : Anchor m J) (g : Fin (m+1)) :
    dist (D.factor W * D.linePoint i) (D.lineQuery W g) =
    D.factor W * dist (D.linePoint i) (D.posY g) := by
  rw [lineQuery, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos (D.factor_pos hw)]

variable [Fintype J] [Nonempty J]

theorem noisy_endpoints {W : ℝ} (hw : 0 < W) (g : Fin (m+1)) (j : J) :
    let r := W + D.factor W * (D.base (D.s j) + D.a g j)
    (D.intervals W j).lower (D.lineQuery W g) = -r ∧
    (D.intervals W j).upper (D.lineQuery W g) = r := by
  have he : D.s j * D.r j - D.c g j = D.base (D.s j) + D.a g j := by
    simpa using D.tangency g j j
  have ee := congrArg (fun u => D.factor W * u) he
  dsimp only at ee ⊢
  constructor
  · apply le_antisymm
    · apply sup'_le
      intro i _
      change D.factor W * D.reading i - W -
        D.s j * dist (D.factor W * D.linePoint i) (D.lineQuery W g) ≤ _
      rw [D.scaled_dist hw]
      have hi := (abs_le.mp (D.reading_le i)).2
      linarith only [mul_le_mul_of_nonneg_left hi (D.factor_pos hw).le,
        mul_le_mul_of_nonneg_left (D.line_floor g j i) (D.factor_pos hw).le]
    · have hl := (D.intervals W j).lower_ge (D.lineQuery W g) (g,j,true)
      change D.factor W * D.c g j - W -
        D.s j * dist (D.factor W * D.linePoint (g,j,true)) (D.lineQuery W g) ≤ _ at hl
      rw [D.scaled_dist hw, D.line_local] at hl
      linarith only [hl,ee]
  · apply le_antisymm
    · have hu := (D.intervals W j).upper_le (D.lineQuery W g) (g,j,false)
      change _ ≤ D.factor W * (-D.c g j) + W +
        D.s j * dist (D.factor W * D.linePoint (g,j,false)) (D.lineQuery W g) at hu
      rw [D.scaled_dist hw, D.line_local] at hu
      linarith only [hu,ee]
    · apply le_inf'
      intro i _
      change _ ≤ D.factor W * D.reading i + W +
        D.s j * dist (D.factor W * D.linePoint i) (D.lineQuery W g)
      rw [D.scaled_dist hw]
      have hi := (abs_le.mp (D.reading_le i)).1
      linarith only [mul_le_mul_of_nonneg_left hi (D.factor_pos hw).le,
        mul_le_mul_of_nonneg_left (D.line_floor g j i) (D.factor_pos hw).le]

theorem noisy_radius {W : ℝ} (hw : 0 < W) (g : Fin (m+1)) (j : J) :
    (D.intervals W j).radius (D.lineQuery W g) =
    W + D.factor W * (D.base (D.s j) + D.a g j) := by
  rw [Panel.radius, (D.noisy_endpoints hw g j).1, (D.noisy_endpoints hw g j).2]
  ring

theorem noisy_order {W : ℝ} (hw : 0 < W) (g k : Fin (m+1)) (j : J) :
    (D.intervals W j).radius (D.lineQuery W g) ≤ (D.intervals W j).radius (D.lineQuery W k) ↔
    D.a g j ≤ D.a k j := by
  rw [D.noisy_radius hw, D.noisy_radius hw, add_le_add_iff_left]
  constructor
  · intro h
    exact (add_le_add_iff_left _).mp (le_of_mul_le_mul_left h (D.factor_pos hw))
  · exact fun h => mul_le_mul_of_nonneg_left (add_le_add_left h _) (D.factor_pos hw).le

theorem noisy_universality (s : J → ℝ) (hone : ∀ j, 1 ≤ s j) (hinj : Function.Injective s)
    (w : Fin (m+1) → J → ℝ) (hw : ∀ g j, 0 ≤ w g j ∧ w g j ≤ 1) :
    ∃ D : Design m J, D.s = s ∧ ∀ W : ℝ, 0 < W →
      (∀ j, (D.intervals W j).Fits (fun _ => 0)) ∧
      (∀ j g k, (D.intervals W j).radius (D.lineQuery W g) ≤
        (D.intervals W j).radius (D.lineQuery W k) ↔ w g j ≤ w k j) := by
  obtain ⟨E,he,hr,_,_⟩ := arbitrary_orders s hone hinj w hw
  refine ⟨E, he, fun _ hp => ⟨E.zero_fits hp, ?_⟩⟩
  intro j g k
  exact (E.noisy_order hp g k j).trans ((E.radius_order g k j).symm.trans (hr j g k))

end
end Design
end Realization
end VCC
