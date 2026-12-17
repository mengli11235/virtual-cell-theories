import Diversity
import Example

/-! Section `sec:inference`: the exact linear program, perturbation of the table and the
boundary on interpretation. Attainment of the linear program is proved by Fourier-Motzkin
elimination. -/
namespace VCC.Appx
noncomputable section
open Finset

/-! ### Fourier-Motzkin elimination and attainment of linear programs -/

/-- A finite system of weak linear inequalities `∑ v, a i v * x v ≤ b i` on `ℝ^n`. -/
structure LinSys (n : ℕ) where
  ι : Type
  fin : Fintype ι
  a : ι → Fin n → ℝ
  b : ι → ℝ

attribute [instance] LinSys.fin

def LinSys.Sat {n : ℕ} (S : LinSys n) (x : Fin n → ℝ) : Prop :=
  ∀ i, ∑ v, S.a i v * x v ≤ S.b i

theorem between {P N : Type*} [Fintype P] [Fintype N] (L : N → ℝ) (U : P → ℝ)
    (h : ∀ q p, L q ≤ U p) : ∃ y, (∀ q, L q ≤ y) ∧ ∀ p, y ≤ U p := by
  by_cases hN : Nonempty N
  · exact ⟨univ.sup' univ_nonempty L, fun q => le_sup' L (mem_univ q),
      fun p => sup'_le _ _ fun q _ => h q p⟩
  · by_cases hP : Nonempty P
    · exact ⟨univ.inf' univ_nonempty U, fun q => absurd ⟨q⟩ hN,
        fun p => inf'_le U (mem_univ p)⟩
    · exact ⟨0, fun q => absurd ⟨q⟩ hN, fun p => absurd ⟨p⟩ hP⟩

/-- One step of Fourier-Motzkin elimination: the last variable. -/
theorem eliminate {n : ℕ} (S : LinSys (n+1)) :
    ∃ T : LinSys n, ∀ x : Fin n → ℝ, T.Sat x ↔ ∃ y : ℝ, S.Sat (Fin.snoc x y) := by
  classical
  let c := fun i => S.a i (Fin.last n)
  let r := fun i (x : Fin n → ℝ) => S.b i - ∑ v : Fin n, S.a i v.castSucc * x v
  have hsat (x : Fin n → ℝ) (y : ℝ) : S.Sat (Fin.snoc x y) ↔ ∀ i, c i * y ≤ r i x := by
    unfold LinSys.Sat
    simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, c, r]
    constructor <;> intro h i <;> have := h i <;> linarith
  let T : LinSys n :=
    { ι := {i // c i = 0} ⊕ ({i // 0 < c i} × {i // c i < 0})
      fin := inferInstance
      a := fun k => match k with
        | Sum.inl i => fun v => S.a i.1 v.castSucc
        | Sum.inr (p,q) => fun v => (-c q.1) * S.a p.1 v.castSucc + c p.1 * S.a q.1 v.castSucc
      b := fun k => match k with
        | Sum.inl i => S.b i.1
        | Sum.inr (p,q) => (-c q.1) * S.b p.1 + c p.1 * S.b q.1 }
  have hT (x : Fin n → ℝ) : T.Sat x ↔ (∀ i : {i // c i = 0}, 0 ≤ r i.1 x) ∧
      ∀ (p : {i // 0 < c i}) (q : {i // c i < 0}), 0 ≤ (-c q.1) * r p.1 x + c p.1 * r q.1 x := by
    unfold LinSys.Sat
    constructor
    · intro h
      refine ⟨fun i => ?_, fun p q => ?_⟩
      · have := h (Sum.inl i)
        simp only [T, r] at this ⊢
        linarith
      · have := h (Sum.inr (p,q))
        simp only [T, r, add_mul, sum_add_distrib, mul_assoc, ← mul_sum] at this ⊢
        linarith
    · rintro ⟨h1,h2⟩ (i|⟨p,q⟩)
      · have := h1 i
        simp only [T, r] at this ⊢
        linarith
      · have := h2 p q
        simp only [T, r, add_mul, sum_add_distrib, mul_assoc, ← mul_sum] at this ⊢
        linarith
  refine ⟨T, fun x => ?_⟩
  rw [hT]
  constructor
  · rintro ⟨h1,h2⟩
    obtain ⟨y,hl,hu⟩ := between (fun q : {i // c i < 0} => r q.1 x / c q.1)
      (fun p : {i // 0 < c i} => r p.1 x / c p.1) (fun q p => by
        have hq := q.2
        have hp := p.2
        show r q.1 x / c q.1 ≤ r p.1 x / c p.1
        have e : r p.1 x / c p.1 - r q.1 x / c q.1 =
            (r p.1 x * c q.1 - r q.1 x * c p.1) / (c p.1 * c q.1) := by
          rw [div_sub_div _ _ hp.ne' hq.ne]
          ring
        have h := h2 p q
        have := div_nonneg_of_nonpos (by linarith : r p.1 x * c q.1 - r q.1 x * c p.1 ≤ 0)
          (mul_neg_of_pos_of_neg hp hq).le
        linarith)
    refine ⟨y, (hsat x y).mpr fun i => ?_⟩
    rcases lt_trichotomy (c i) 0 with hc|hc|hc
    · have := hl ⟨i,hc⟩
      rw [div_le_iff_of_neg hc] at this
      linarith
    · rw [hc, zero_mul]
      exact h1 ⟨i,hc⟩
    · have := hu ⟨i,hc⟩
      rw [le_div_iff₀ hc] at this
      linarith
  · rintro ⟨y,hy⟩
    have h := (hsat x y).mp hy
    refine ⟨fun i => ?_, fun p q => ?_⟩
    · have := h i.1
      rw [i.2, zero_mul] at this
      exact this
    · have a1 := mul_le_mul_of_nonneg_left (h p.1) (by linarith [q.2] : 0 ≤ -c q.1)
      have a2 := mul_le_mul_of_nonneg_left (h q.1) p.2.le
      nlinarith

/-- Projection of a finite linear system onto its first coordinate. -/
theorem project (n : ℕ) (S : LinSys (n+1)) :
    ∃ T : LinSys 1, ∀ s : ℝ, T.Sat (fun _ => s) ↔ ∃ x : Fin (n+1) → ℝ, x 0 = s ∧ S.Sat x := by
  induction n with
  | zero =>
    refine ⟨S, fun s => ⟨fun h => ⟨_, rfl, h⟩, ?_⟩⟩
    rintro ⟨x,hx,h⟩
    have e : x = fun _ => s := funext fun v => by rw [Fin.fin_one_eq_zero v, hx]
    rwa [← e]
  | succ n ih =>
    obtain ⟨S',hS'⟩ := eliminate S
    obtain ⟨T,hT⟩ := ih S'
    refine ⟨T, fun s => ?_⟩
    rw [hT]
    constructor
    · rintro ⟨x,hx,h⟩
      obtain ⟨y,hy⟩ := (hS' x).mp h
      refine ⟨Fin.snoc x y, ?_, hy⟩
      rw [← hx]
      exact Fin.snoc_castSucc (α := fun _ => ℝ) y x 0
    · rintro ⟨z,hz,h⟩
      refine ⟨Fin.init z, ?_, (hS' _).mpr ⟨z (Fin.last _), ?_⟩⟩
      · rw [← hz]
        rfl
      · rwa [Fin.snoc_init_self]

/-- A linear objective bounded below on a nonempty polyhedron attains its infimum. -/
theorem lp_attain {n : ℕ} (S : LinSys n) (c : Fin n → ℝ) (hne : ∃ x, S.Sat x)
    (hbd : ∃ m, ∀ x, S.Sat x → m ≤ ∑ v, c v * x v) :
    ∃ x, S.Sat x ∧ ∀ x', S.Sat x' → ∑ v, c v * x v ≤ ∑ v, c v * x' v := by
  let A : LinSys (n+1) :=
    { ι := Option S.ι
      fin := inferInstance
      a := fun k => match k with
        | none => Fin.cons (-1) c
        | some i => Fin.cons 0 (S.a i)
      b := fun k => match k with
        | none => 0
        | some i => S.b i }
  have hA (z : Fin (n+1) → ℝ) : A.Sat z ↔
      S.Sat (Fin.tail z) ∧ ∑ v, c v * Fin.tail z v ≤ z 0 := by
    unfold LinSys.Sat
    constructor
    · intro h
      refine ⟨fun i => ?_, ?_⟩
      · have := h (some i)
        simp only [A, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_mul,
          zero_add] at this
        exact this
      · have := h none
        simp only [A, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ] at this
        simp only [Fin.tail]
        linarith
    · rintro ⟨h1,h2⟩ (_|i)
      · simp only [A, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
        simp only [Fin.tail] at h2
        linarith
      · simp only [A, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_mul, zero_add]
        exact h1 i
  obtain ⟨T,hT⟩ := project n A
  let V := {s : ℝ | T.Sat (fun _ => s)}
  have mem (s : ℝ) : s ∈ V ↔ ∃ x, S.Sat x ∧ ∑ v, c v * x v ≤ s := by
    change T.Sat (fun _ => s) ↔ _
    rw [hT]
    constructor
    · rintro ⟨z,hz,h⟩
      obtain ⟨h1,h2⟩ := (hA z).mp h
      exact ⟨Fin.tail z, h1, hz ▸ h2⟩
    · rintro ⟨x,hx,h⟩
      refine ⟨Fin.cons s x, rfl, (hA _).mpr ⟨?_, ?_⟩⟩
      · simpa [Fin.tail_cons] using hx
      · simpa [Fin.tail_cons] using h
  have closed : IsClosed V := by
    have e : V = ⋂ i, {s : ℝ | ∑ v, T.a i v * s ≤ T.b i} := by
      ext s
      simp only [V, Set.mem_iInter, Set.mem_setOf_eq]
      rfl
    rw [e]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  obtain ⟨x0,hx0⟩ := hne
  obtain ⟨m,hm⟩ := hbd
  have ne : V.Nonempty := ⟨_, (mem _).mpr ⟨x0,hx0,le_rfl⟩⟩
  have bdd : BddBelow V := ⟨m, fun s hs => by
    obtain ⟨x,hx,h⟩ := (mem s).mp hs
    exact (hm x hx).trans h⟩
  obtain ⟨x,hx,h⟩ := (mem _).mp (closed.csInf_mem ne bdd)
  exact ⟨x, hx, fun x' hx' => h.trans (csInf_le bdd ((mem _).mpr ⟨x',hx',le_rfl⟩))⟩

/-- The same for linear constraints and objective on `V → ℝ` with `V` finite. -/
theorem lp_attain_lin {V ι : Type} [Fintype V] [Fintype ι]
    (f : ι → (V → ℝ) →ₗ[ℝ] ℝ) (b : ι → ℝ) (c : (V → ℝ) →ₗ[ℝ] ℝ)
    (hne : ∃ x, ∀ i, f i x ≤ b i) (hbd : ∃ m, ∀ x, (∀ i, f i x ≤ b i) → m ≤ c x) :
    ∃ x, (∀ i, f i x ≤ b i) ∧ ∀ x', (∀ i, f i x' ≤ b i) → c x ≤ c x' := by
  classical
  let e := Fintype.equivFin V
  let N := Fintype.card V
  let coef := fun (g : (V → ℝ) →ₗ[ℝ] ℝ) (u : Fin N) =>
    g (fun j => if e.symm u = j then 1 else 0)
  have expand (g : (V → ℝ) →ₗ[ℝ] ℝ) (y : Fin N → ℝ) :
      g (y ∘ e) = ∑ u, coef g u * y u := by
    rw [LinearMap.pi_apply_eq_sum_univ g]
    rw [← Equiv.sum_comp e.symm]
    apply sum_congr rfl
    intro u _
    simp only [Function.comp_apply, Equiv.apply_symm_apply, smul_eq_mul, coef]
    ring
  let S : LinSys N := ⟨ι, inferInstance, fun i => coef (f i), b⟩
  have hS (y : Fin N → ℝ) : S.Sat y ↔ ∀ i, f i (y ∘ e) ≤ b i := by
    simp only [LinSys.Sat, S, expand]
  have back (x : V → ℝ) : (x ∘ e.symm) ∘ e = x := by
    funext v
    simp
  obtain ⟨y,hy,hmin⟩ := lp_attain S (coef c)
    (by
      obtain ⟨x,hx⟩ := hne
      exact ⟨x ∘ e.symm, (hS _).mpr (by rw [back]; exact hx)⟩)
    (by
      obtain ⟨m,hm⟩ := hbd
      exact ⟨m, fun y hy => by rw [← expand]; exact hm _ ((hS y).mp hy)⟩)
  refine ⟨y ∘ e, (hS y).mp hy, fun x' hx' => ?_⟩
  have := hmin (x' ∘ e.symm) ((hS _).mpr (by rw [back]; exact hx'))
  rw [← expand, ← expand, back] at this
  exact this

/-! ### The exact linear program `eq:LP` -/
section LP
open Budget VCC VCC.Realization

/-- Reindexing the rows does not change the cost. -/
theorem cost_comp {G G' : Type*} [Fintype G] [Nonempty G] [Fintype G'] [Nonempty G']
    (e : G' ≃ G) (s : G → ℕ → ℝ) (n : ℕ) : cost (fun g' => s (e g')) n = cost s n := by
  have sp (f : G → ℝ) : univ.sup' univ_nonempty (fun g' => f (e g')) = univ.sup' univ_nonempty f :=
    le_antisymm (sup'_le _ _ fun g' _ => le_sup' f (mem_univ _))
      (sup'_le _ _ fun g _ => by
        have := le_sup' (fun g' => f (e g')) (mem_univ (e.symm g))
        simpa using this)
  have ip (f : G → ℝ) : univ.inf' univ_nonempty (fun g' => f (e g')) = univ.inf' univ_nonempty f :=
    le_antisymm (le_inf' _ _ fun g _ => by
        have := inf'_le (fun g' => f (e g')) (mem_univ (e.symm g))
        simpa using this)
      (le_inf' _ _ fun g' _ => inf'_le f (mem_univ _))
  unfold cost shift
  rw [sp (fun g => s g 0), ip (fun g => s g n)]
  congr 2
  exact sum_congr rfl fun j _ => sp (fun g => s g (j+1) - s g j)

variable {G : Type} [Fintype G] {n : ℕ}

/-- Two finite families of gap bounds `lv ≤ r_{L}(q_g) - r_{L}(q_h)` and
`r_{L}(q_g) - r_{L}(q_h) ≤ uv`, at the bound `L = 1/t_i` of the column `i`.
A two-sided constraint is one of each; a one-sided constraint has an infinite endpoint. -/
structure GapBounds (G : Type) (n : ℕ) where
  Lo : Type
  loFin : Fintype Lo
  lg : Lo → G
  lh : Lo → G
  lc : Lo → Fin (n+2)
  lv : Lo → ℝ
  Up : Type
  upFin : Fintype Up
  ug : Up → G
  uh : Up → G
  uc : Up → Fin (n+2)
  uv : Up → ℝ

attribute [instance] GapBounds.loFin GapBounds.upFin

/-- A table on the `n+2` grid columns, extended by zero. -/
def ext (W : G → Fin (n+2) → ℝ) : G → ℕ → ℝ :=
  fun g j => if h : j < n+2 then W g ⟨j,h⟩ else 0

/-- The slope increments `J_{gj}(W)` of `eq:cost`, linear in the table. -/
def incJ (t : ℕ → ℝ) (W : G → Fin (n+2) → ℝ) (g : G) (j : Fin (n+2)) : ℝ :=
  jump (slopes t (ext W) g) n j

/-- Feasibility in the program `eq:LP`, with the gauge row `g1`. -/
def LPFeasible (t : ℕ → ℝ) (Γ : GapBounds G n) (g1 : G) (W : G → Fin (n+2) → ℝ)
    (z : Fin (n+2) → ℝ) : Prop :=
  (∀ g j, incJ t W g j ≤ z j) ∧
  (∀ c, t (Γ.lc c) * Γ.lv c ≤ W (Γ.lg c) (Γ.lc c) - W (Γ.lh c) (Γ.lc c)) ∧
  (∀ c, W (Γ.ug c) (Γ.uc c) - W (Γ.uh c) (Γ.uc c) ≤ t (Γ.uc c) * Γ.uv c) ∧
  ∀ i, W g1 i = 0

/-- An exact sample meets the gap bounds. -/
def SampleGaps {I Z : Type} [Fintype I] [Nonempty I] [PseudoMetricSpace Z] (t : ℕ → ℝ)
    (Γ : GapBounds G n) (x : I → Z) (y : I → ℝ) (q : G → Z) : Prop :=
  (∀ c, Γ.lv c ≤ (exactData x y (t (Γ.lc c))).radius (q (Γ.lg c)) -
      (exactData x y (t (Γ.lc c))).radius (q (Γ.lh c))) ∧
  (∀ c, (exactData x y (t (Γ.uc c))).radius (q (Γ.ug c)) -
      (exactData x y (t (Γ.uc c))).radius (q (Γ.uh c)) ≤ Γ.uv c)

theorem cost_eq_sum [Nonempty G] (t : ℕ → ℝ) (W : G → Fin (n+2) → ℝ) :
    cost (slopes t (ext W)) n = ∑ j, univ.sup' univ_nonempty (fun g => incJ t W g j) := by
  rw [jumps_sum, sum_range]
  rfl

/-- For a fixed table the best choice of `z` gives exactly the cost `C_t(W)`. -/
theorem inner_min [Nonempty G] (t : ℕ → ℝ) (W : G → Fin (n+2) → ℝ) :
    IsLeast {v | ∃ z : Fin (n+2) → ℝ, (∀ g j, incJ t W g j ≤ z j) ∧ v = ∑ j, z j}
      (cost (slopes t (ext W)) n) := by
  rw [cost_eq_sum]
  refine ⟨⟨_, fun g j => le_sup' (fun g => incJ t W g j) (mem_univ g), rfl⟩, ?_⟩
  rintro v ⟨z,hz,rfl⟩
  exact sum_le_sum fun j _ => sup'_le _ _ fun g _ => hz g j

omit [Fintype G] in
/-- In the gauge `w_{1i} = 0` the variables `z_j` are automatically nonnegative. -/
theorem z_nonneg {t : ℕ → ℝ} {Γ : GapBounds G n} {g1 : G} {W : G → Fin (n+2) → ℝ}
    {z : Fin (n+2) → ℝ} (h : LPFeasible t Γ g1 W z) (j : Fin (n+2)) : 0 ≤ z j := by
  have e : incJ t W g1 j = 0 := by
    have hw : ext W g1 = fun _ => 0 := funext fun i => by
      unfold ext
      split_ifs
      · exact h.2.2.2 _
      · rfl
    simp [incJ, slopes, hw, slope, jump]
  rw [← e]
  exact h.1 g1 j

theorem lp_cost [Nonempty G] {t : ℕ → ℝ} {Γ : GapBounds G n} {g1 : G}
    {W : G → Fin (n+2) → ℝ} {z : Fin (n+2) → ℝ} (h : LPFeasible t Γ g1 W z) :
    cost (slopes t (ext W)) n ≤ ∑ j, z j :=
  (inner_min t W).2 ⟨z, h.1, rfl⟩

/-- From an exact sample in any metric space to a feasible point of `eq:LP`. -/
theorem sample_to_lp {t : ℕ → ℝ} (ht : ∀ i ≤ n, t i < t (i+1)) (hp : ∀ i ≤ n+1, 0 < t i)
    (Γ : GapBounds G n) (g1 : G) {I Z : Type} [Fintype I] [Nonempty I] [PseudoMetricSpace Z]
    (x : I → Z) (y : I → ℝ) (q : G → Z) {H : ℝ} (hy : ∀ a b, y b - y a ≤ 2 * H)
    (hg : SampleGaps t Γ x y q) :
    ∃ W z, LPFeasible t Γ g1 W z ∧ ∑ j, z j ≤ H := by
  haveI : Nonempty G := ⟨g1⟩
  let W : G → Fin (n+2) → ℝ := fun g i =>
    profile x y (q g) (t i) - profile x y (q g1) (t i)
  let z : Fin (n+2) → ℝ := fun j => univ.sup' univ_nonempty (fun g => incJ t W g j)
  have pos (i : Fin (n+2)) : 0 < t i := hp i (by omega)
  have diff (g h : G) (i : Fin (n+2)) : W g i - W h i =
      t i * ((exactData x y (t i)).radius (q g) - (exactData x y (t i)).radius (q h)) := by
    simp only [W, profile]
    ring
  refine ⟨W, z, ⟨fun g j => le_sup' (fun g => incJ t W g j) (mem_univ g), fun c => ?_,
    fun c => ?_, fun i => by simp [W]⟩, ?_⟩
  · rw [diff]
    exact mul_le_mul_of_nonneg_left (hg.1 c) (pos _).le
  · rw [diff]
    exact mul_le_mul_of_nonneg_left (hg.2 c) (pos _).le
  · rw [← cost_eq_sum]
    apply universal_lower ht hp x y q hy
    refine ⟨fun j => -profile x y (q g1) (t j), fun g j hj => ?_⟩
    simp only [ext, dif_pos (show j < n+2 by omega), W]
    ring

/-- From a feasible point of `eq:LP` to an exact planar sample with labels in `[-H,H]`,
labels given by the first coordinate, compatible at every bound of the grid. -/
theorem lp_to_sample {t : ℕ → ℝ} (ht : ∀ i ≤ n, t i < t (i+1))
    (hp : ∀ i ≤ n+1, 0 < t i ∧ t i ≤ 1) {Γ : GapBounds G n} {g1 : G}
    {W : G → Fin (n+2) → ℝ} {z : Fin (n+2) → ℝ} (h : LPFeasible t Γ g1 W z) :
    ∃ (m : ℕ) (x : Index m n → Plane) (q : G → Plane),
      (∀ i, |x i 0| ≤ ∑ j, z j) ∧
      (∀ i ≤ n+1, (exactData x (fun a => x a 0) (t i)).Fits (fun p => p 0)) ∧
      SampleGaps t Γ x (fun a => x a 0) q := by
  haveI : Nonempty G := ⟨g1⟩
  obtain ⟨m,hm⟩ : ∃ m, Fintype.card G = m+1 :=
    ⟨Fintype.card G - 1, (Nat.sub_add_cancel (Fintype.card_pos (α := G))).symm⟩
  let e : G ≃ Fin (m+1) := (Fintype.equivFin G).trans (finCongr hm)
  have hc : cost (slopes t (fun k => ext W (e.symm k))) n ≤ ∑ j, z j := by
    have := cost_comp e.symm (slopes t (ext W)) n
    exact (le_of_eq this).trans (lp_cost h)
  obtain ⟨x,q,hx,_,hf,b,hb⟩ := (plane_iff ht hp).mp hc
  have prof (g : G) (i : Fin (n+2)) :
      profile x (fun a => x a 0) (q (e g)) (t i) = W g i - b i := by
    have := hb (e g) i (by omega)
    simp only [Equiv.symm_apply_apply, ext, dif_pos i.is_lt] at this
    exact this
  have rad (g k : G) (i : Fin (n+2)) :
      (exactData x (fun a => x a 0) (t i)).radius (q (e g)) -
        (exactData x (fun a => x a 0) (t i)).radius (q (e k)) =
      (W g i - W k i) / t i := by
    have p := (hp i (by omega)).1
    rw [eq_div_iff p.ne']
    have a1 := prof g i
    have a2 := prof k i
    simp only [profile] at a1 a2
    linarith
  refine ⟨m, x, q ∘ e, hx, hf, fun c => ?_, fun c => ?_⟩
  · simp only [Function.comp_apply]
    rw [rad, le_div_iff₀ (hp _ (by omega)).1, mul_comm]
    exact h.2.1 c
  · simp only [Function.comp_apply]
    rw [rad, div_le_iff₀ (hp _ (by omega)).1, mul_comm]
    exact h.2.2.1 c

omit [Fintype G] in
theorem incJ_lin (t : ℕ → ℝ) (W W' : G → Fin (n+2) → ℝ) (a b : ℝ) (g : G) (j : Fin (n+2)) :
    incJ t (fun g j => a * W g j + b * W' g j) g j = a * incJ t W g j + b * incJ t W' g j := by
  simp only [incJ, jump, slopes, slope, ext]
  split_ifs <;> ring

/-- The program `eq:LP` attains its optimum whenever its constraints are feasible. -/
theorem lp_attains (t : ℕ → ℝ) (Γ : GapBounds G n) (g1 : G)
    (hne : ∃ W z, LPFeasible t Γ g1 W z) :
    ∃ W z, LPFeasible t Γ g1 W z ∧
      ∀ W' z', LPFeasible t Γ g1 W' z' → ∑ j, z j ≤ ∑ j, z' j := by
  let V := (G × Fin (n+2)) ⊕ Fin (n+2)
  let Wof : (V → ℝ) → G → Fin (n+2) → ℝ := fun x g j => x (Sum.inl (g,j))
  let zof : (V → ℝ) → Fin (n+2) → ℝ := fun x j => x (Sum.inr j)
  let P := fun v : V => (LinearMap.proj v : (V → ℝ) →ₗ[ℝ] ℝ)
  let Jm := fun (g : G) (j : Fin (n+2)) => (
    { toFun := fun x => incJ t (Wof x) g j - zof x j
      map_add' := fun x x' => by
        have e : Wof (x + x') = fun g j => 1 * Wof x g j + 1 * Wof x' g j := by
          funext g j
          simp [Wof]
        simp only [e, incJ_lin, zof, Pi.add_apply]
        ring
      map_smul' := fun r x => by
        have e : Wof (r • x) = fun g j => r * Wof x g j + 0 * Wof x g j := by
          funext g j
          simp [Wof]
        simp only [e, incJ_lin, zof, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring } : (V → ℝ) →ₗ[ℝ] ℝ)
  let ι := (G × Fin (n+2)) ⊕ Γ.Lo ⊕ Γ.Up ⊕ Fin (n+2) ⊕ Fin (n+2)
  let f : ι → (V → ℝ) →ₗ[ℝ] ℝ := fun k => match k with
    | Sum.inl (g,j) => Jm g j
    | Sum.inr (Sum.inl c) => P (Sum.inl (Γ.lh c, Γ.lc c)) - P (Sum.inl (Γ.lg c, Γ.lc c))
    | Sum.inr (Sum.inr (Sum.inl c)) => P (Sum.inl (Γ.ug c, Γ.uc c)) - P (Sum.inl (Γ.uh c, Γ.uc c))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => P (Sum.inl (g1, i))
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr i))) => -P (Sum.inl (g1, i))
  let b : ι → ℝ := fun k => match k with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl c) => -(t (Γ.lc c) * Γ.lv c)
    | Sum.inr (Sum.inr (Sum.inl c)) => t (Γ.uc c) * Γ.uv c
    | Sum.inr (Sum.inr (Sum.inr _)) => 0
  let obj : (V → ℝ) →ₗ[ℝ] ℝ := ∑ j, P (Sum.inr j)
  have hobj (x : V → ℝ) : obj x = ∑ j, zof x j := by
    simp [obj, P, zof, LinearMap.coeFn_sum]
  have key (x : V → ℝ) : (∀ k, f k x ≤ b k) ↔ LPFeasible t Γ g1 (Wof x) (zof x) := by
    constructor
    · intro h
      refine ⟨fun g j => ?_, fun c => ?_, fun c => ?_, fun i => ?_⟩
      · have := h (Sum.inl (g,j))
        simp only [f, b, Jm, LinearMap.coe_mk, AddHom.coe_mk] at this
        linarith
      · have := h (Sum.inr (Sum.inl c))
        simp only [f, b, P, LinearMap.sub_apply, LinearMap.proj_apply] at this
        simp only [Wof]
        linarith
      · have := h (Sum.inr (Sum.inr (Sum.inl c)))
        simp only [f, b, P, LinearMap.sub_apply, LinearMap.proj_apply] at this
        exact this
      · have h1 := h (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))
        have h2 := h (Sum.inr (Sum.inr (Sum.inr (Sum.inr i))))
        simp only [f, b, P, LinearMap.neg_apply, LinearMap.proj_apply] at h1 h2
        simp only [Wof]
        linarith
    · rintro ⟨h1,h2,h3,h4⟩ (⟨g,j⟩|c|c|i|i)
      · simp only [f, b, Jm, LinearMap.coe_mk, AddHom.coe_mk]
        linarith [h1 g j]
      · simp only [f, b, P, LinearMap.sub_apply, LinearMap.proj_apply]
        have := h2 c
        simp only [Wof] at this
        linarith
      · simp only [f, b, P, LinearMap.sub_apply, LinearMap.proj_apply]
        exact h3 c
      · simp only [f, b, P, LinearMap.proj_apply]
        exact (h4 i).le
      · simp only [f, b, P, LinearMap.neg_apply, LinearMap.proj_apply]
        have := h4 i
        simp only [Wof] at this
        linarith
  let pack : (G → Fin (n+2) → ℝ) → (Fin (n+2) → ℝ) → V → ℝ :=
    fun W z => Sum.elim (fun p => W p.1 p.2) z
  have wp (W : G → Fin (n+2) → ℝ) (z : Fin (n+2) → ℝ) : Wof (pack W z) = W := rfl
  have zp (W : G → Fin (n+2) → ℝ) (z : Fin (n+2) → ℝ) : zof (pack W z) = z := rfl
  obtain ⟨x,hx,hmin⟩ := lp_attain_lin f b obj
    (by
      obtain ⟨W,z,h⟩ := hne
      exact ⟨pack W z, (key _).mpr (by rw [wp, zp]; exact h)⟩)
    ⟨0, fun x hx => by
      rw [hobj]
      exact sum_nonneg fun j _ => z_nonneg ((key x).mp hx) j⟩
  refine ⟨Wof x, zof x, (key x).mp hx, fun W' z' h' => ?_⟩
  have := hmin (pack W' z') ((key _).mpr (by rw [wp, zp]; exact h'))
  rwa [hobj, hobj, zp] at this

/-- Section `sec:inference`, the exact linear program: when the gap bounds are feasible,
`eq:LP` attains its optimum; the optimal value is the cost `C_t(W)` of the optimal table, and
it is the least label half range of a finite exact sample (in any metric space, compatible at
every bound of the grid) whose minimax radii satisfy all the gap bounds. A planar sample with
labels from the first coordinate attains it. -/
theorem lp_exact {t : ℕ → ℝ} (ht : ∀ i ≤ n, t i < t (i+1))
    (hp : ∀ i ≤ n+1, 0 < t i ∧ t i ≤ 1) (Γ : GapBounds G n) (g1 : G)
    (hne : ∃ W z, LPFeasible t Γ g1 W z) :
    ∃ W z, LPFeasible t Γ g1 W z ∧
      (∀ W' z', LPFeasible t Γ g1 W' z' → ∑ j, z j ≤ ∑ j, z' j) ∧
      ∑ j, z j = (haveI : Nonempty G := ⟨g1⟩; cost (slopes t (ext W)) n) ∧
      IsLeast {H : ℝ | ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (Z : Type)
          (_ : PseudoMetricSpace Z) (x : I → Z) (y : I → ℝ) (q : G → Z),
          (∀ a b, y b - y a ≤ 2 * H) ∧ (∀ i ≤ n+1, ∃ F, (exactData x y (t i)).Fits F) ∧
          SampleGaps t Γ x y q} (∑ j, z j) := by
  haveI : Nonempty G := ⟨g1⟩
  obtain ⟨W,z,h,hmin⟩ := lp_attains t Γ g1 hne
  refine ⟨W, z, h, hmin, le_antisymm ?_ (lp_cost h), ?_, ?_⟩
  · have h' : LPFeasible t Γ g1 W (fun j => univ.sup' univ_nonempty (fun g => incJ t W g j)) :=
      ⟨fun g j => le_sup' (fun g => incJ t W g j) (mem_univ g), h.2.1, h.2.2.1, h.2.2.2⟩
    rw [cost_eq_sum]
    exact hmin _ _ h'
  · obtain ⟨m,x,q,hx,hf,hg⟩ := lp_to_sample ht hp h
    refine ⟨Index m n, inferInstance, inferInstance, Plane, inferInstance, x,
      fun a => x a 0, q, fun a b => ?_, fun i hi => ⟨_, hf i hi⟩, hg⟩
    linarith [(abs_le.mp (hx a)).1, (abs_le.mp (hx b)).2]
  · rintro H ⟨I,_,_,Z,_,x,y,q,hy,_,hg⟩
    obtain ⟨W',z',h',hz⟩ := sample_to_lp ht (fun i hi => (hp i hi).1) Γ g1 x y q hy hg
    exact (hmin W' z' h').trans hz

/-- "In an arbitrary gauge, imposing nonnegativity on each `z_j` can change the problem": for
one row of constant slope one the least `∑ z_j` is `0`, but `1` once `z ≥ 0` is imposed. -/
theorem gauge_matters {t : ℕ → ℝ} (ht : ∀ i ≤ n, t i < t (i+1)) :
    let W : Fin 1 → Fin (n+2) → ℝ := fun _ j => t j
    IsLeast {v | ∃ z : Fin (n+2) → ℝ, (∀ g j, incJ t W g j ≤ z j) ∧ v = ∑ j, z j} 0 ∧
    IsLeast {v | ∃ z : Fin (n+2) → ℝ, (∀ g j, incJ t W g j ≤ z j ∧ 0 ≤ z j) ∧ v = ∑ j, z j} 1 := by
  intro W
  have sl (i : ℕ) (hi : i ≤ n) : slopes t (ext W) 0 i = 1 := by
    simp only [slopes, slope, ext, W, dif_pos (show i < n+2 by omega),
      dif_pos (show i+1 < n+2 by omega)]
    exact div_self (sub_pos.mpr (ht i hi)).ne'
  have jv (j : Fin (n+2)) : incJ t W 0 j =
      if (j:ℕ) = 0 then 1 else if (j:ℕ) = n+1 then -1 else 0 := by
    unfold incJ jump
    have := j.is_lt
    split_ifs with h0 h1
    · rw [sl 0 (by omega)]
    · rw [sl n le_rfl]
    · rw [sl j (by omega), sl (j-1) (by omega), sub_self]
  have hc : cost (slopes t (ext W)) n = 0 := by
    rw [jumps_sum]
    have e (j : ℕ) : univ.sup' univ_nonempty (fun g : Fin 1 => jump (slopes t (ext W) g) n j) =
        jump (slopes t (ext W) 0) n j := by
      apply le_antisymm
      · exact sup'_le _ _ fun g _ => by rw [Fin.fin_one_eq_zero g]
      · exact le_sup' (fun g : Fin 1 => jump (slopes t (ext W) g) n j) (mem_univ 0)
    simp only [e]
    exact jump_zero _ n
  refine ⟨?_, ⟨fun j => if j = 0 then 1 else 0, fun g j => ?_, ?_⟩, ?_⟩
  · rw [← hc]
    exact inner_min t W
  · rw [Fin.fin_one_eq_zero g, jv]
    by_cases hj : j = 0
    · subst hj
      simp
    · have hv : (j:ℕ) ≠ 0 := fun e => hj (Fin.ext e)
      rw [if_neg hv]
      show _ ≤ (if j = 0 then (1:ℝ) else 0) ∧ 0 ≤ (if j = 0 then (1:ℝ) else 0)
      rw [if_neg hj]
      split_ifs <;> norm_num
  · rw [Fin.sum_univ_succ]
    simp
  · rintro v ⟨z,hz,rfl⟩
    have h0 := (hz 0 0).1
    rw [jv] at h0
    simp only [Fin.val_zero, if_true] at h0
    have := single_le_sum (f := z) (fun j _ => (hz 0 j).2) (mem_univ (0 : Fin (n+2)))
    linarith

omit [Fintype G] in
theorem sup'_fin_two (f : Fin 2 → ℝ) : univ.sup' univ_nonempty f = max (f 0) (f 1) := by
  apply le_antisymm
  · apply sup'_le
    intro g _
    fin_cases g
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact max_le (le_sup' f (mem_univ 0)) (le_sup' f (mem_univ 1))

omit [Fintype G] in
/-- Cost of two rows on a grid of two knots, one row zero, the other starting at zero. -/
theorem cost_two_rows {t : ℕ → ℝ} (ht : t 0 < t 1) (v : ℕ → ℝ) (hv0 : v 0 = 0)
    (hv : 0 ≤ v 1) :
    cost (slopes t (fun g : Fin 2 => if g = 0 then v else fun _ => 0)) 0 = v 1 / (t 1 - t 0) := by
  have hd := sub_pos.mpr ht
  rw [jumps_sum, sum_range_succ, sum_range_one, sup'_fin_two, sup'_fin_two]
  simp only [jump, slopes, slope, if_true, Fin.one_eq_zero_iff, one_ne_zero, if_false,
    zero_add, hv0, sub_zero, sub_self, zero_div, neg_zero]
  have hp : 0 ≤ v 1 / (t 1 - t 0) := div_nonneg hv hd.le
  rw [max_eq_left hp, max_eq_right (by linarith)]
  ring

omit [Fintype G] in
/-- "Strict inequalities require care": with the closed constraint `gap = 0` at the first bound
and the strict constraint `gap > 0` at the second, every feasible table has positive cost, yet
the costs come arbitrarily close to zero, so no optimum is attained. -/
theorem strict_unattained {t : ℕ → ℝ} (ht : t 0 < t 1) :
    (∀ v : ℕ → ℝ, v 0 = 0 → 0 < v 1 →
      0 < cost (slopes t (fun g : Fin 2 => if g = 0 then v else fun _ => 0)) 0) ∧
    (∀ ε > 0, ∃ v : ℕ → ℝ, v 0 = 0 ∧ 0 < v 1 ∧
      cost (slopes t (fun g : Fin 2 => if g = 0 then v else fun _ => 0)) 0 < ε) := by
  have hd := sub_pos.mpr ht
  refine ⟨fun v h0 h1 => ?_, fun ε hε => ?_⟩
  · rw [cost_two_rows ht v h0 h1.le]
    exact div_pos h1 hd
  · refine ⟨fun i => if i = 0 then 0 else ε * (t 1 - t 0) / 2, by simp, ?_, ?_⟩
    · simp only [one_ne_zero, if_false]
      positivity
    · rw [cost_two_rows ht _ (by simp) (by simp only [one_ne_zero, if_false]; positivity)]
      simp only [one_ne_zero, if_false]
      rw [show ε * (t 1 - t 0) / 2 / (t 1 - t 0) = ε / 2 by field_simp; ring]
      linarith

omit [Fintype G] in
/-- With a positive margin `μ` the constraint is closed and the optimum is attained. -/
theorem margin_attained {t : ℕ → ℝ} (ht : t 0 < t 1) {μ : ℝ} (hμ : 0 < μ) :
    IsLeast {c | ∃ v : ℕ → ℝ, v 0 = 0 ∧ μ ≤ v 1 ∧
      c = cost (slopes t (fun g : Fin 2 => if g = 0 then v else fun _ => 0)) 0}
      (μ / (t 1 - t 0)) := by
  have hd := sub_pos.mpr ht
  constructor
  · refine ⟨fun i => if i = 0 then 0 else μ, by simp, by simp, ?_⟩
    rw [cost_two_rows ht _ (by simp) (by simp only [one_ne_zero, if_false]; linarith)]
    simp
  · rintro c ⟨v,h0,h1,rfl⟩
    rw [cost_two_rows ht v h0 (by linarith)]
    exact div_le_div_of_nonneg_right h1 hd.le

end LP

/-! ### Perturbing the table -/
section Perturb
open Budget

theorem sup'_near {G : Type*} [Fintype G] [Nonempty G] (f f' : G → ℝ) {c : ℝ}
    (h : ∀ g, |f' g - f g| ≤ c) :
    |univ.sup' univ_nonempty f' - univ.sup' univ_nonempty f| ≤ c := by
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add]
    exact sup'_le _ _ fun g _ => by
      linarith [(abs_sub_le_iff.mp (h g)).1, le_sup' f (mem_univ g)]
  · rw [sub_le_iff_le_add]
    exact sup'_le _ _ fun g _ => by
      linarith [(abs_sub_le_iff.mp (h g)).2, le_sup' f' (mem_univ g)]

/-- The per-column bound `a_{j-1} + a_j` with `a_{-1} = a_{n+1} = 0`. -/
def edgeSum (a : ℕ → ℝ) (n j : ℕ) : ℝ :=
  if j = 0 then a 0 else if j = n+1 then a n else a j + a (j-1)

theorem edgeSum_total (a : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ range (n+2), edgeSum a n j = 2 * ∑ i ∈ range (n+1), a i := by
  rw [sum_range_succ', sum_range_succ]
  have hd : ∑ i ∈ range n, edgeSum a n (i+1) = ∑ i ∈ range n, (a (i+1) + a i) := by
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    simp [edgeSum, show i ≠ n by omega]
  rw [hd, sum_add_distrib]
  simp only [edgeSum, if_pos, Nat.succ_ne_zero, if_false, if_true]
  have h1 := sum_range_succ' a n
  have h2 := sum_range_succ a n
  linarith

/-- Section `sec:inference`, "Perturbing the table": entrywise errors `ε_i` change the cost
by at most `2 ∑ a_i`, with `a_i = (ε_i + ε_{i+1}) / (t_{i+1} - t_i)`. -/
theorem perturb_cost {G : Type*} [Fintype G] [Nonempty G] {n : ℕ} {t : ℕ → ℝ}
    (ht : ∀ i ≤ n, t i < t (i+1)) (w w' : G → ℕ → ℝ) (ε : ℕ → ℝ)
    (hε : ∀ g i, i ≤ n+1 → |w' g i - w g i| ≤ ε i) :
    |cost (slopes t w') n - cost (slopes t w) n| ≤
      2 * ∑ i ∈ range (n+1), (ε i + ε (i+1)) / (t (i+1) - t i) := by
  let a := fun i => (ε i + ε (i+1)) / (t (i+1) - t i)
  have hs (g : G) (i : ℕ) (hi : i ≤ n) : |slopes t w' g i - slopes t w g i| ≤ a i := by
    have hd := sub_pos.mpr (ht i hi)
    have e : slopes t w' g i - slopes t w g i =
        ((w' g (i+1) - w g (i+1)) - (w' g i - w g i)) / (t (i+1) - t i) := by
      simp only [slopes, slope]
      field_simp
      ring
    rw [e, abs_div, abs_of_pos hd]
    apply div_le_div_of_nonneg_right _ hd.le
    have h1 := hε g (i+1) (by omega)
    have h2 := hε g i (by omega)
    calc _ ≤ |w' g (i+1) - w g (i+1)| + |w' g i - w g i| := abs_sub _ _
      _ ≤ _ := by linarith
  have hj (g : G) (j : ℕ) (hj : j ≤ n+1) :
      |jump (slopes t w' g) n j - jump (slopes t w g) n j| ≤ edgeSum a n j := by
    unfold jump edgeSum
    split_ifs with h0 h1
    · exact hs g 0 (by omega)
    · rw [show -slopes t w' g n - -slopes t w g n = -(slopes t w' g n - slopes t w g n) by ring,
        abs_neg]
      exact hs g n le_rfl
    · have e : slopes t w' g j - slopes t w' g (j-1) - (slopes t w g j - slopes t w g (j-1)) =
          (slopes t w' g j - slopes t w g j) - (slopes t w' g (j-1) - slopes t w g (j-1)) := by
        ring
      rw [e]
      calc _ ≤ |slopes t w' g j - slopes t w g j| +
            |slopes t w' g (j-1) - slopes t w g (j-1)| := abs_sub _ _
        _ ≤ _ := add_le_add (hs g j (by omega)) (hs g (j-1) (by omega))
  rw [jumps_sum, jumps_sum, ← sum_sub_distrib, ← edgeSum_total]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj' => ?_)
  exact sup'_near _ _ fun g => hj g j (by have := mem_range.mp hj'; omega)

/-- The bound is attained: opposite alternating errors of size `ε` on two rows of a zero table.
On fine grids the cost of noisy estimates is therefore unstable. -/
theorem perturb_sharp {n : ℕ} {t : ℕ → ℝ} (ht : ∀ i ≤ n, t i < t (i+1)) {ε : ℝ}
    (he : 0 ≤ ε) :
    let w' : Fin 2 → ℕ → ℝ := fun g i => (if g = 0 then ε else -ε) * (-1) ^ i
    cost (slopes t w') n - cost (slopes t (fun (_ : Fin 2) (_ : ℕ) => (0:ℝ))) n =
      2 * ∑ i ∈ range (n+1), (ε + ε) / (t (i+1) - t i) := by
  intro w'
  have z : cost (slopes t (fun (_ : Fin 2) (_ : ℕ) => (0:ℝ))) n = 0 := by
    rw [jumps_sum]
    simp [slopes, slope, jump]
  rw [z, sub_zero]
  let a := fun i => (ε + ε) / (t (i+1) - t i)
  have sl (g : Fin 2) (i : ℕ) (hi : i ≤ n) : slopes t w' g i =
      -(if g = 0 then 1 else -1) * (-1) ^ i * a i := by
    simp only [slopes, slope, w', a]
    have hd := (sub_pos.mpr (ht i hi)).ne'
    field_simp
    split_ifs <;> ring
  have col (j : ℕ) (hj : j ≤ n+1) :
      univ.sup' univ_nonempty (fun g => jump (slopes t w' g) n j) = edgeSum a n j := by
    have apos (i : ℕ) (hi : i ≤ n) : 0 ≤ a i :=
      div_nonneg (by linarith) (sub_pos.mpr (ht i hi)).le
    have form : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ g : Fin 2,
        jump (slopes t w' g) n j = (if g = 0 then 1 else -1) * s * edgeSum a n j := by
      unfold jump edgeSum
      split_ifs with h0 h1
      · refine ⟨-1, Or.inr rfl, fun g => ?_⟩
        rw [sl g 0 (by omega)]
        ring
      · refine ⟨(-1) ^ n, ?_, fun g => ?_⟩
        · rcases neg_one_pow_eq_or ℝ n with e|e <;> simp [e]
        · rw [sl g n le_rfl]
          ring
      · obtain ⟨j',rfl⟩ : ∃ j', j = j'+1 := ⟨j-1, by omega⟩
        refine ⟨-(-1) ^ (j'+1), ?_, fun g => ?_⟩
        · rcases neg_one_pow_eq_or ℝ (j'+1) with e|e <;> simp [e]
        · rw [Nat.add_sub_cancel, sl g (j'+1) (by omega), sl g j' (by omega), pow_succ]
          ring
    obtain ⟨s,hs,hf⟩ := form
    have en : 0 ≤ edgeSum a n j := by
      unfold edgeSum
      split_ifs
      · exact apos 0 (by omega)
      · exact apos n le_rfl
      · exact add_nonneg (apos j (by omega)) (apos (j-1) (by omega))
    apply le_antisymm
    · apply sup'_le
      intro g _
      rw [hf]
      rcases hs with rfl|rfl <;> split_ifs <;> linarith
    · rcases hs with rfl|rfl
      · exact le_trans (by rw [hf]; simp) (le_sup' _ (mem_univ (0 : Fin 2)))
      · exact le_trans (by rw [hf]; simp) (le_sup' _ (mem_univ (1 : Fin 2)))
  rw [jumps_sum, sum_congr rfl fun j hj => col j (by have := mem_range.mp hj; omega),
    edgeSum_total]

end Perturb

/-! ### A boundary on interpretation -/
section Boundary
open Budget VCC VCC.Realization

theorem layout_reflect {m n : ℕ} {H : ℝ} (A : Layout m n H) {t : ℝ} (g : Fin (m+1)) :
    (exactData A.site (fun i => A.site i 0) t).center (A.target g) = 0 := by
  let D := exactData A.site (fun i => A.site i 0) t
  let σ : Index m n → Index m n := fun i => (i.1, i.2.1, !i.2.2)
  have lab (i : Index m n) : A.site (σ i) 0 = -A.site i 0 := by
    obtain ⟨g,j,b⟩ := i
    cases b <;> simp [σ, Layout.site, pt]
  have dis (i : Index m n) : dist (A.site (σ i)) (A.target g) = dist (A.site i) (A.target g) := by
    obtain ⟨g',j,b⟩ := i
    cases b <;> simp only [σ, Layout.site, Layout.target, plane_dist, Bool.not_false,
      Bool.not_true, Bool.false_eq_true, if_true, if_false, neg_sq, sub_zero]
  have key : D.lower (A.target g) = -D.upper (A.target g) := by
    apply le_antisymm
    · apply sup'_le
      intro i _
      have := D.upper_le (A.target g) (σ i)
      change A.site i 0 - D.L * dist (A.site i) (A.target g) ≤ _
      change _ ≤ A.site (σ i) 0 + D.L * dist (A.site (σ i)) (A.target g) at this
      rw [lab, dis] at this
      linarith
    · obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' univ_nonempty
        (fun i => A.site i 0 + D.L * dist (A.site i) (A.target g))
      have := D.lower_ge (A.target g) (σ i)
      change A.site (σ i) 0 - D.L * dist (A.site (σ i)) (A.target g) ≤ _ at this
      rw [lab, dis] at this
      change D.upper (A.target g) = _ at hi
      rw [hi]
      linarith
  change (D.lower _ + D.upper _)/2 = 0
  rw [key]
  ring

/-- "A boundary on interpretation": the planar realization of any table of cost at most `H`
also has identically zero error for its own truth (the first coordinate), whose value at every
query is zero: the minimax predictor equals the truth at every query and every bound of the
grid, while the guaranteed errors realize the table and hence any prescribed rankings. -/
theorem zero_error {m n : ℕ} {H : ℝ} {t : ℕ → ℝ} {w : Fin (m+1) → ℕ → ℝ}
    (ht : ∀ i ≤ n, t i < t (i+1)) (hp : ∀ i ≤ n+1, 0 < t i ∧ t i ≤ 1)
    (h : cost (slopes t w) n ≤ H) :
    ∃ (x : Index m n → Plane) (q : Fin (m+1) → Plane),
      (∀ i, |x i 0| ≤ H) ∧
      (∀ i ≤ n+1, (exactData x (fun a => x a 0) (t i)).Fits (fun p => p 0)) ∧
      Matches x (fun a => x a 0) q t w n ∧
      ∀ g, ∀ i ≤ n+1, (exactData x (fun a => x a 0) (t i)).center (q g) = q g 0 ∧ q g 0 = 0 := by
  obtain ⟨A,ha⟩ := synthesis ht hp h
  refine ⟨A.site, A.target, fun i => (A.bound i).trans (A.ok _ _).2.1,
    fun i hi => projection_fits A.site (hp i hi).1 (hp i hi).2, ha, fun g i _ => ?_⟩
  have z : A.target g 0 = 0 := rfl
  rw [layout_reflect, z]
  exact ⟨rfl, rfl⟩

/-- "A table requiring three strict reversals can obey the label bound and still fail on a
specified line": four exact planar records with label half range `15/2` give gaps
`1/2, -1/2, 1/2, -1/2` at `L = 1,2,3,4`, while no exact sample on the real line has three strict
reversals between two queries over four increasing positive compatible bounds. -/
theorem boundary_line :
    (Example.data.Compatible ∧
      (univ.sup' univ_nonempty Example.labels - univ.inf' univ_nonempty Example.labels) / 2 =
        15/2 ∧
      NearLine.rad Example.data Example.P 1 - NearLine.rad Example.data Example.Q 1 = 1/2 ∧
      NearLine.rad Example.data Example.P 2 - NearLine.rad Example.data Example.Q 2 = -1/2 ∧
      NearLine.rad Example.data Example.P 3 - NearLine.rad Example.data Example.Q 3 = 1/2 ∧
      NearLine.rad Example.data Example.P 4 - NearLine.rad Example.data Example.Q 4 = -1/2) ∧
    ∀ (A : Type) [Fintype A] [Nonempty A] (x y : A → ℝ) (p q : ℝ) (L : Fin 4 → ℝ),
      StrictMono L → 0 < L 0 →
      ∀ hL : ∀ i, 0 ≤ L i, (∀ i, (OneDim.experiment x y (L i) (hL i)).Compatible) →
      let r := fun i z => (OneDim.experiment x y (L i) (hL i)).radius z
      ¬ (r 0 q < r 0 p ∧ r 1 p < r 1 q ∧ r 2 q < r 2 p ∧ r 3 p < r 3 q) ∧
      ¬ (r 0 p < r 0 q ∧ r 1 q < r 1 p ∧ r 2 p < r 2 q ∧ r 3 q < r 3 p) := by
  refine ⟨⟨Example.compatible, ?_, ?_⟩, ?_⟩
  · have hs : univ.sup' univ_nonempty Example.labels = 12 := by
      apply le_antisymm
      · exact sup'_le _ _ fun i _ => by fin_cases i <;> norm_num [Example.labels]
      · exact le_trans (by norm_num [Example.labels]) (le_sup' _ (mem_univ (⟨1, by decide⟩ : Fin 4)))
    have hi : univ.inf' univ_nonempty Example.labels = -3 := by
      apply le_antisymm
      · exact le_trans (inf'_le _ (mem_univ (⟨3, by decide⟩ : Fin 4))) (by norm_num [Example.labels])
      · exact le_inf' _ _ fun i _ => by fin_cases i <;> norm_num [Example.labels]
    rw [hs, hi]
    norm_num
  · obtain ⟨a,b,c,d,e,f,g,k⟩ := Example.four_values
    rw [a,b,c,d,e,f,g,k]
    norm_num
  · intro A _ _ x y p q L hm h0 hL hc r
    have pos (i : Fin 4) : 0 < L i := lt_of_lt_of_le h0 (hm.monotone (Fin.zero_le i))
    obtain ⟨F,G,hFG,hno⟩ := OneDim.one_dimensional_limit x y q p
    obtain ⟨F',G',hFG',hno'⟩ := OneDim.one_dimensional_limit x y p q
    have l01 : L 0 < L 1 := hm (by decide)
    have l12 : L 1 < L 2 := hm (by decide)
    have l23 : L 2 < L 3 := hm (by decide)
    constructor
    · rintro ⟨h1,h2,h3,h4⟩
      apply hno _ _ _ _ (pos 0) l01 l12 l23
      · rw [(hFG _ _ (hc 0)).1, (hFG _ _ (hc 0)).2]
        exact h1
      · rw [(hFG _ _ (hc 1)).1, (hFG _ _ (hc 1)).2]
        exact h2
      · rw [(hFG _ _ (hc 2)).1, (hFG _ _ (hc 2)).2]
        exact h3
      · rw [(hFG _ _ (hc 3)).1, (hFG _ _ (hc 3)).2]
        exact h4
    · rintro ⟨h1,h2,h3,h4⟩
      apply hno' _ _ _ _ (pos 0) l01 l12 l23
      · rw [(hFG' _ _ (hc 0)).1, (hFG' _ _ (hc 0)).2]
        exact h1
      · rw [(hFG' _ _ (hc 1)).1, (hFG' _ _ (hc 1)).2]
        exact h2
      · rw [(hFG' _ _ (hc 2)).1, (hFG' _ _ (hc 2)).2]
        exact h3
      · rw [(hFG' _ _ (hc 3)).1, (hFG' _ _ (hc 3)).2]
        exact h4

end Boundary

end
end VCC.Appx
