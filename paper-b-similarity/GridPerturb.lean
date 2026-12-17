import Reduction
import Mathlib.Topology.Order.Lattice

/-! "Perturbing the sample" after Corollary `cor:unique`: moving every site and query by at
most `σ ≤ 8` and every target by at most `θ` changes the best discrepancy by at most `4σ + θ`. -/
namespace VCC.Appx
noncomputable section
open Finset Budget GridGap GridGap.Corner VCC.Realization

theorem sup'_close {I : Type*} [Fintype I] [Nonempty I] (f f' : I → ℝ) {c : ℝ}
    (h : ∀ i, |f' i - f i| ≤ c) :
    |univ.sup' univ_nonempty f' - univ.sup' univ_nonempty f| ≤ c := by
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add]
    exact sup'_le _ _ fun i _ => by
      linarith [(abs_sub_le_iff.mp (h i)).1, le_sup' f (mem_univ i)]
  · rw [sub_le_iff_le_add]
    exact sup'_le _ _ fun i _ => by
      linarith [(abs_sub_le_iff.mp (h i)).2, le_sup' f' (mem_univ i)]

theorem inf'_close {I : Type*} [Fintype I] [Nonempty I] (f f' : I → ℝ) {c : ℝ}
    (h : ∀ i, |f' i - f i| ≤ c) :
    |univ.inf' univ_nonempty f' - univ.inf' univ_nonempty f| ≤ c := by
  rw [abs_sub_le_iff]
  constructor
  · obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' univ_nonempty f
    rw [hi]
    linarith [(abs_sub_le_iff.mp (h i)).1, inf'_le f' (mem_univ i)]
  · obtain ⟨i,_,hi⟩ := exists_mem_eq_inf' univ_nonempty f'
    rw [hi]
    linarith [(abs_sub_le_iff.mp (h i)).2, inf'_le f (mem_univ i)]

/-- At `L = 1` the radius moves by at most `δ` when every site-to-query distance does. -/
theorem radius_lip {I X Y : Type*} [Fintype I] [Nonempty I] [PseudoMetricSpace X]
    [PseudoMetricSpace Y] (x : I → X) (q : X) (x' : I → Y) (q' : Y) (y : I → ℝ) {δ : ℝ}
    (h : ∀ i, |dist (x' i) q' - dist (x i) q| ≤ δ) :
    |profile x' y q' 1 - profile x y q 1| ≤ δ := by
  have e1 : profile x y q 1 =
      ((univ.inf' univ_nonempty fun i => y i + dist (x i) q) -
        (univ.sup' univ_nonempty fun i => y i - dist (x i) q)) / 2 := by
    simp [profile, exactData, VCC.Panel.radius, VCC.Panel.upper, VCC.Panel.lower]
  have e2 : profile x' y q' 1 =
      ((univ.inf' univ_nonempty fun i => y i + dist (x' i) q') -
        (univ.sup' univ_nonempty fun i => y i - dist (x' i) q')) / 2 := by
    simp [profile, exactData, VCC.Panel.radius, VCC.Panel.upper, VCC.Panel.lower]
  rw [e1, e2]
  have u := inf'_close (fun i => y i + dist (x i) q) (fun i => y i + dist (x' i) q')
    (fun i => by simpa using h i)
  have l := sup'_close (fun i => y i - dist (x i) q) (fun i => y i - dist (x' i) q')
    (fun i => by
      rw [show y i - dist (x' i) q' - (y i - dist (x i) q) = -(dist (x' i) q' - dist (x i) q)
        by ring, abs_neg]
      exact h i)
  rw [abs_le] at u l ⊢
  constructor <;> linarith [u.1, u.2, l.1, l.2]

theorem dist_move {X : Type*} [PseudoMetricSpace X] {a a' b b' : X} {σ : ℝ}
    (ha : dist a' a ≤ σ) (hb : dist b' b ≤ σ) : |dist a' b' - dist a b| ≤ 2 * σ := by
  rw [abs_sub_le_iff]
  constructor
  · linarith [dist_triangle a' a b', dist_triangle a b b', dist_comm b b']
  · linarith [dist_triangle a a' b, dist_triangle a' b' b, dist_comm a a']

variable {P H A S : Type*} {D : Loom P H A S}
local notation "V" => Sites P H A S
variable [Fintype P] [Fintype H] [Fintype A] [Fintype S] [Nonempty P]

/-- A perturbed copy of a drawing: sites, ordinary queries and the reference move by at most
`σ`, and every target `-w/2` moves by at most `θ`. -/
structure Moved (L : Drawing D) (σ θ : ℝ) where
  x : V → Plane
  qp : Bool → Point → Plane
  rp : Plane
  tgt : ℝ → ∀ (i j : V), Query L.x i j → ℝ
  site_near : ∀ i, dist (x i) (site (L.x i)) ≤ σ
  query_near : ∀ v p, dist (qp v p) (centre v p) ≤ σ
  ref_near : dist rp (horizontal (L.x L.ref)) ≤ σ
  tgt_near : ∀ w i j q, |tgt w i j q - (-w/2)| ≤ θ

namespace Moved
variable {L : Drawing D} {σ θ : ℝ} (M : Moved L σ θ)

/-- The discrepancy of a comparison in the perturbed geometry. -/
def residual (y : V → ℝ) (w : ℝ) {i j : V} (q : Query L.x i j) : ℝ :=
  |profile M.x y (M.qp q.axis q.base) 1 - profile M.x y M.rp 1 - M.tgt w i j q|

/-- The analogue of `Compares` for the perturbed sample. -/
def Compares (ε : ℝ) : Prop :=
  ∃ y : V → ℝ, (∀ i, Box (y i)) ∧ (∃ f, (exactData M.x y 1).Fits f) ∧
    Pattern D (fun w i j => ∀ q : Query L.x i j, M.residual y w q ≤ ε)

theorem residual_close (y : V → ℝ) (w : ℝ) {i j : V} (q : Query L.x i j) :
    |M.residual y w q - GridGap.residual L.x y L.ref w q| ≤ 4*σ + θ := by
  have a := radius_lip (site ∘ L.x) (centre q.axis q.base) M.x (M.qp q.axis q.base) y
    (fun i => dist_move (M.site_near i) (M.query_near q.axis q.base))
  have b := radius_lip (site ∘ L.x) (horizontal (L.x L.ref)) M.x M.rp y
    (fun i => dist_move (M.site_near i) M.ref_near)
  have c := M.tgt_near w i j q
  unfold residual GridGap.residual
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [abs_le] at a b c ⊢
  constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2]

theorem moved_fits (hσ : σ ≤ 8) {y : V → ℝ} (hy : ∀ i, Box (y i)) :
    ∃ f, (exactData M.x y 1).Fits f := by
  apply (Fixed.fit_iff _ _ (by norm_num : (0:ℝ) < 1)).2
  intro a b
  by_cases e : a = b
  · subst b
    simp
  · have h1 := sites_apart _ _ (L.inj.ne e)
    have h2 := dist_move (M.site_near a) (M.site_near b)
    rw [abs_le] at h2
    linarith [(hy a).1, (hy b).2, h2.1]

theorem to_moved (hσ : σ ≤ 8) {ε : ℝ} (h : Corner.Compares D L ε) :
    M.Compares (ε + (4*σ + θ)) := by
  obtain ⟨y,hy,_,hp⟩ := h
  refine ⟨y, hy, M.moved_fits hσ hy, pattern_map D (fun w i j f _ q => ?_) hp hp⟩
  have := M.residual_close y w q
  rw [abs_le] at this
  linarith [f q, this.2]

theorem from_moved {ε : ℝ} (h : M.Compares ε) :
    Corner.Compares D L (ε + (4*σ + θ)) := by
  obtain ⟨y,hy,_,hp⟩ := h
  refine ⟨y, hy, grid_compatible L.x L.inj y hy, pattern_map D (fun w i j f _ q => ?_) hp hp⟩
  have := M.residual_close y w q
  rw [abs_le] at this
  linarith [f q, this.1]

/-- The two classes of Theorem `thm:grid` stay separated after the perturbation: for
three-colourable originals the perturbed discrepancy `4σ + θ` is achievable, otherwise no
discrepancy below `1/14 - (4σ + θ)` is. With `4σ + θ < 1/28` the threshold `1/28` separates
them. -/
theorem separated {V₀ : Type*} (T : Subdivision D V₀) (hσ : σ ≤ 8) :
    (Original D T → M.Compares (4*σ + θ)) ∧
    (¬ Original D T → ∀ ε, ε < 1/14 - (4*σ + θ) → ¬ M.Compares ε) := by
  constructor
  · intro ho
    have h0 := (decision D T L (le_refl 0) (by norm_num)).mpr ho
    have := M.to_moved hσ h0
    rwa [zero_add] at this
  · intro hn ε hε hc
    have h1 := M.from_moved hc
    by_cases e0 : 0 ≤ ε + (4*σ + θ)
    · exact hn ((decision D T L e0 (by linarith)).mp h1)
    · obtain ⟨y,_,_,hp⟩ := h1
      apply e0
      obtain ⟨a,_,_,_⟩ := hp.1 (Classical.arbitrary P)
      obtain ⟨q⟩ := (L.layout.1 (Classical.arbitrary P)).1
      exact (abs_nonneg _).trans (a q)

/-! ### Optimal values -/

omit [Fintype P] [Fintype H] [Fintype A] [Fintype S] [Nonempty P] in
theorem pattern_forall {ι : Type*} {F : ι → ℝ → V → V → Prop} (h : ∀ t, Pattern D (F t)) :
    Pattern D (fun w i j => ∀ t, F t w i j) := by
  refine ⟨fun p => ?_, fun a => ?_, fun s => ?_⟩
  · simp only [tileOn, squareOn]
    repeat' constructor
    all_goals intro t; have hp := (h t).1 p; simp only [tileOn, squareOn] at hp; tauto
  · simp only [armOn]
    repeat' constructor
    all_goals intro t; have hp := (h t).2.1 a; simp only [armOn] at hp; tauto
  · simp only [passOn]
    repeat' constructor
    all_goals intro t; have hp := (h t).2.2 s; simp only [passOn] at hp; tauto

omit [Fintype P] [Fintype H] [Fintype A] [Fintype S] [Nonempty P] in
theorem pattern_closed {F : (V → ℝ) → ℝ → V → V → Prop}
    (hF : ∀ w i j, IsClosed {y | F y w i j}) : IsClosed {y | Pattern D (F y)} := by
  simp only [Pattern, tileOn, squareOn, armOn, passOn, Set.setOf_and, Set.setOf_forall]
  repeat' (first | apply IsClosed.inter | apply isClosed_iInter | intro _ | apply hF)

theorem profile_continuous {X : Type*} [PseudoMetricSpace X] (x : V → X) (p : X) :
    Continuous (fun y : V → ℝ => profile x y p 1) := by
  unfold profile VCC.Panel.radius VCC.Panel.upper VCC.Panel.lower exactData
  dsimp only
  apply Continuous.mul continuous_const
  apply Continuous.div_const
  apply Continuous.sub
  · exact Continuous.finset_inf'_apply _ fun i _ =>
      (continuous_apply i).add continuous_const
  · exact Continuous.finset_sup'_apply _ fun i _ =>
      (continuous_apply i).sub continuous_const

theorem residual_continuous (w : ℝ) {i j : V} (q : Query L.x i j) :
    Continuous (fun y => M.residual y w q) := by
  unfold residual
  exact ((profile_continuous M.x _).sub (profile_continuous M.x _)).sub continuous_const |>.abs

/-- The least perturbed discrepancy is attained (labels range over the compact box `[0,6]^V`). -/
theorem moved_attained (hσ : σ ≤ 8) (hne : ∃ t, 0 ≤ t ∧ M.Compares t) :
    ∃ E, IsLeast {t | 0 ≤ t ∧ M.Compares t} E := by
  let T := {t | 0 ≤ t ∧ M.Compares t}
  have bdd : BddBelow T := ⟨0, fun t ht => ht.1⟩
  have tne : T.Nonempty := hne
  let C : T → Set (V → ℝ) := fun t =>
    {y | (∀ i, Box (y i)) ∧ Pattern D (fun w i j => ∀ q : Query L.x i j, M.residual y w q ≤ t.1)}
  have bset : {y : V → ℝ | ∀ i, Box (y i)} = Set.pi Set.univ (fun _ => Set.Icc 0 6) := by
    ext y
    constructor
    · intro h i _
      exact h i
    · intro h i
      exact h i (Set.mem_univ i)
  have box : IsCompact {y : V → ℝ | ∀ i, Box (y i)} := by
    rw [bset]
    exact isCompact_univ_pi fun _ => isCompact_Icc
  have closed (t : T) : IsClosed (C t) := by
    show IsClosed ({y : V → ℝ | ∀ i, Box (y i)} ∩
      {y | Pattern D (fun w i j => ∀ q : Query L.x i j, M.residual y w q ≤ t.1)})
    apply IsClosed.inter
    · rw [bset]
      exact isClosed_set_pi fun _ _ => isClosed_Icc
    · apply pattern_closed
      intro w i j
      simp only [Set.setOf_forall]
      exact isClosed_iInter fun q => isClosed_le (M.residual_continuous w q) continuous_const
  have up (t t' : ℝ) (ht : t ∈ T) (h : t ≤ t') : t' ∈ T := by
    obtain ⟨_,y,hy,hf,hp⟩ := ht
    exact ⟨by linarith, y, hy, hf, pattern_map D (fun w i j a _ q => (a q).trans h) hp hp⟩
  haveI : Nonempty T := ⟨⟨_, tne.some_mem⟩⟩
  obtain ⟨y,hy⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C
    (fun t t' => by
      rcases le_total t.1 t'.1 with h|h
      · refine ⟨t, le_rfl, fun y hy => ⟨hy.1, pattern_map D
          (fun w i j a _ q => (a q).trans h) hy.2 hy.2⟩⟩
      · refine ⟨t', fun y hy => ⟨hy.1, pattern_map D
          (fun w i j a _ q => (a q).trans h) hy.2 hy.2⟩, le_rfl⟩)
    (fun t => by
      obtain ⟨_,y,hy,_,hp⟩ := t.2
      exact ⟨y, hy, hp⟩)
    (fun t => box.of_isClosed_subset (closed t) (fun y hy => hy.1)) closed
  rw [Set.mem_iInter] at hy
  have h0 : 0 ≤ sInf T := le_csInf tne fun t ht => ht.1
  refine ⟨sInf T, ⟨h0, y, (hy ⟨_, tne.some_mem⟩).1, M.moved_fits hσ (hy ⟨_, tne.some_mem⟩).1, ?_⟩,
    fun t ht => csInf_le bdd ht⟩
  have hb := pattern_forall (D := D) (fun t : T => (hy t).2)
  refine pattern_map D (fun w i j a _ q => ?_) hb hb
  exact le_csInf tne fun t ht => a ⟨t, ht⟩ q

omit [Fintype P] [Fintype H] [Fintype A] [Fintype S] in
include M in
theorem params_nonneg : 0 ≤ σ ∧ 0 ≤ θ := by
  let p := Classical.arbitrary P
  constructor
  · exact dist_nonneg.trans (M.site_near (tileAt p 0))
  · obtain ⟨q⟩ := (L.layout.1 p).1
    exact (abs_nonneg _).trans (M.tgt_near 1 _ _ q)

/-- "Perturbing the sample", as stated for optimal values: the original optimum `E_old`
(attained, equal to `0` exactly for three-colourable originals and to `1/14` otherwise) and the
perturbed optimum `E_new` (attained) satisfy `|E_new - E_old| ≤ 4σ + θ`. -/
theorem values {V₀ : Type*} (T : Subdivision D V₀) (o : Sides D) (hσ : σ ≤ 8) :
    ∃ E_old E_new, Best D L E_old ∧ IsLeast {t | 0 ≤ t ∧ M.Compares t} E_new ∧
      (E_old = 0 ∨ E_old = 1/14) ∧ (Original D T ↔ E_old = 0) ∧
      |E_new - E_old| ≤ 4*σ + θ := by
  obtain ⟨hs0, ht0⟩ := params_nonneg M
  have key (E : ℝ) (hb : Best D L E) : ∃ E_new, IsLeast {t | 0 ≤ t ∧ M.Compares t} E_new ∧
      |E_new - E| ≤ 4*σ + θ := by
    have hm := M.to_moved hσ hb.1.2
    obtain ⟨En,hn⟩ := M.moved_attained hσ ⟨_, by linarith [hb.1.1], hm⟩
    refine ⟨En, hn, abs_sub_le_iff.mpr ⟨?_, ?_⟩⟩
    · have := hn.2 ⟨by linarith [hb.1.1], hm⟩
      linarith
    · have := hb.2 ⟨by linarith [hn.1.1], M.from_moved hn.1.2⟩
      linarith
  rcases robust_reduction D T L o with ⟨ho,hb⟩|⟨hn,hb⟩
  · obtain ⟨En,h1,h2⟩ := key 0 hb
    exact ⟨0, En, hb, h1, Or.inl rfl, ⟨fun _ => rfl, fun _ => ho⟩, h2⟩
  · obtain ⟨En,h1,h2⟩ := key (1/14) hb
    exact ⟨1/14, En, hb, h1, Or.inr rfl, ⟨fun h => absurd h hn, fun h => by norm_num at h⟩, h2⟩

/-- The two classes remain separated by the threshold `1/28` whenever `4σ + θ < 1/28`. -/
theorem separated_values {V₀ : Type*} (T : Subdivision D V₀) (o : Sides D) (hσ : σ ≤ 8)
    (hs : 4*σ + θ < 1/28) :
    ∃ E_new, IsLeast {t | 0 ≤ t ∧ M.Compares t} E_new ∧
      (Original D T → E_new < 1/28) ∧ (¬ Original D T → 1/28 < E_new) := by
  obtain ⟨Eo,En,_,hn,h01,hiff,hd⟩ := M.values T o hσ
  refine ⟨En, hn, fun ho => ?_, fun hno => ?_⟩
  · have := hiff.mp ho
    rw [this, sub_zero] at hd
    linarith [le_abs_self En]
  · have e : Eo = 1/14 := by
      rcases h01 with h|h
      · exact absurd (hiff.mpr h) hno
      · exact h
    rw [e] at hd
    linarith [neg_abs_le (En - 1/14)]

end Moved

end
end VCC.Appx
