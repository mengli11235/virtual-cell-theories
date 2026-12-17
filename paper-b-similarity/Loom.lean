import Residue

/-! Each port and each ordinary junction receives a single label. -/
namespace GridGap.Corner
noncomputable section

structure Loom (P H A S : Type*) where
  foot : A → P
  hub : A → H
  left : S → P
  right : S → P

variable {P H A S : Type*} (D : Loom P H A S)

def Paint := ∃ c : P → Fin 3,
    (∀ a b, D.hub a = D.hub b → c (D.foot a) = c (D.foot b)) ∧
    (∀ s, c (D.left s) ≠ c (D.right s))

def Sides := ∃ f : P → Bool, ∀ s, f (D.left s) = false ∧ f (D.right s) = true

def Admits (δ : ℝ) := ∃ (x : P → ℝ) (z : H → ℝ),
    (∀ h, Box (z h)) ∧ (∀ p, Tile δ (x p)) ∧
    (∀ a, Track δ 2 (x (D.foot a)) (z (D.hub a))) ∧
    (∀ s, Pass δ (x (D.left s)) (x (D.right s)))

theorem lift_paint (h : Paint D) : Admits D 0 := by
  classical
  obtain ⟨c,he,hn⟩ := h
  let g (u : H) : Fin 3 := if a : ∃ i, D.hub i = u then c (D.foot (Classical.choose a)) else 0
  have ge (i : A) : g (D.hub i) = c (D.foot i) := by
    have ex : ∃ j, D.hub j = D.hub i := ⟨i,rfl⟩
    simp only [g,dif_pos ex]
    exact he _ _ (Classical.choose_spec ex)
  refine ⟨level ∘ c,level ∘ g,fun _ => in_box _,fun _ => exact_tile _,?_,
    fun s => pass_exact (hn s)⟩
  intro a
  simp only [Function.comp_apply,ge]
  exact track_exact _ _

theorem recover_paint {δ : ℝ} (hd : δ < 1/7) (h : Admits D δ) : Paint D := by
  obtain ⟨x,z,_,ht,ha,hs⟩ := h
  choose c hc using fun p => decode_tile (by linarith only [hd]) (ht p)
  refine ⟨c,?_,fun s => special hd (hc _) (hc _) (hs s)⟩
  intro a b e
  have t := ha a
  rw [e] at t
  exact same_hub hd (hc _) (hc _) t (ha b)

theorem saturate (o : Sides D) : Admits D (1/7) := by
  obtain ⟨f,hf⟩ := o
  refine ⟨near ∘ f,fun _ => 3,fun _ => by norm_num [Box],
    fun _ => boundary_tile _,fun _ => track_boundary _,?_⟩
  intro s
  simp only [Function.comp_apply,(hf s).1,(hf s).2]
  exact pass_boundary

theorem exact_iff : Admits D 0 ↔ Paint D :=
  ⟨recover_paint D (by norm_num),lift_paint D⟩

theorem no_below (hn : ¬Paint D) {ε : ℝ} (h : Admits D (2*ε)) : 1/14 ≤ ε := by
  by_contra! e
  exact hn (recover_paint D (by linarith only [e]) h)

end
end GridGap.Corner
