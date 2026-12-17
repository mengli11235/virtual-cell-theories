import Information

/-! A linear world W is a subspace of complete records V.  A panel at
kernel K specifies lifts E of its observed span.  J is the next kernel. -/
namespace StateInfo
open Module
variable {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
local notation "S" => Submodule 𝕜 V

inductive Panel (𝕜 V : Type*) [Field 𝕜] [AddCommGroup V] [Module 𝕜 V] where
  | nil
  | step (past : Panel 𝕜 V) (E J : Submodule 𝕜 V)

namespace Panel
def blind : Panel 𝕜 V → S
  | .nil => ⊥
  | .step _ _ J => J

def data : Panel 𝕜 V → S
  | .nil => ⊥
  | .step _ E _ => E

def Legal : Panel 𝕜 V → Prop
  | .nil => True
  | .step p E J => p.Legal ∧ p.data ≤ E ∧ p.blind ≤ E ∧ p.blind ≤ J

def Fits (W : S) : Panel 𝕜 V → Prop
  | .nil => True
  | .step p E _ => Fits W p ∧ E ≤ W ⊔ p.blind

noncomputable def cost : Panel 𝕜 V → ℕ
  | .nil => 0
  | .step p E J => p.cost + (finrank 𝕜 (E ⊓ J : S) - finrank 𝕜 p.blind)

noncomputable def load (W K : S) : ℕ := finrank 𝕜 (W ⊓ K : S)

def Possible (p : Panel 𝕜 V) (k : ℕ) (v : V) : Prop :=
  ∃ W : S, Fits W p ∧ load W p.blind ≤ k ∧ v ∈ W

theorem fits_mono {p : Panel 𝕜 V} {W U : S} (h : W ≤ U) (f : Fits W p) : Fits U p := by
  induction p with
  | nil => trivial
  | step p E J ih => exact ⟨ih f.1,f.2.trans (sup_le_sup_right h _)⟩

theorem lift_span (W K E : S) (hw : W ≤ E) (hk : K ≤ E) :
    ∃ U : S, W ≤ U ∧ U ⊔ K = E ∧ U ⊓ K = W ⊓ K := by
  obtain ⟨C,hc⟩ := (W ⊔ K).exists_isCompl
  let U := W ⊔ (C ⊓ E)
  have u : U ⊔ K = E := by
    unfold U
    rw [sup_right_comm, ← sup_inf_assoc_of_le _ (sup_le hw hk),hc.sup_eq_top,top_inf_eq]
  refine ⟨U,le_sup_left,u,le_antisymm ?_ (inf_le_inf_right _ le_sup_left)⟩
  have b : U ⊓ (W ⊔ K) ≤ W := by
    unfold U
    rw [sup_inf_assoc_of_le _ (show W ≤ W ⊔ K from le_sup_left)]
    have z : C ⊓ E ⊓ (W ⊔ K) ≤ (⊥ : S) :=
      (inf_le_inf_right _ inf_le_left).trans hc.disjoint.symm.le_bot
    exact sup_le le_rfl (z.trans bot_le)
  exact le_inf ((inf_le_inf_left U le_sup_right).trans b) inf_le_right

variable [FiniteDimensional 𝕜 V]
theorem load_step (W K J : S) (hk : K ≤ J) :
    load W J + finrank 𝕜 K =
    load W K + finrank 𝕜 ((W ⊔ K) ⊓ J : S) := by
  have t := (W ⊓ J : S).finrank_sup_add_finrank_inf_eq K
  rw [inf_assoc,inf_eq_right.mpr hk,inf_comm W J,inf_sup_assoc_of_le _ hk,inf_comm J,
    inf_comm J W] at t
  unfold load
  omega

theorem cost_lower {p : Panel 𝕜 V} (h : p.Legal) {W : S} (f : Fits W p) :
    p.cost ≤ load W p.blind := by
  induction p with
  | nil => exact Nat.zero_le _
  | step p E J ih =>
    obtain ⟨l,_,k,b⟩ := h
    have i := ih l f.1
    have m := Submodule.finrank_mono (inf_le_inf_right J f.2)
    have n := Submodule.finrank_mono (le_inf k b)
    have s := load_step W _ J b
    rw [cost,blind]
    omega

theorem attain {p : Panel 𝕜 V} (h : p.Legal) :
    ∃ W : S, Fits W p ∧ W ≤ p.data ∧ load W p.blind = p.cost := by
  induction p with
  | nil => exact ⟨⊥,trivial,le_rfl,by simp [load,cost]⟩
  | step p E J ih =>
    obtain ⟨l,e,k,b⟩ := h
    obtain ⟨W,f,w,i⟩ := ih l
    obtain ⟨U,u,a,t⟩ := lift_span W p.blind E (w.trans e) k
    refine ⟨U,⟨fits_mono u f,a.ge⟩,le_sup_left.trans a.le,?_⟩
    have s := load_step U _ J b
    have ti : load U p.blind = p.cost := by unfold load; rw [t]; exact i
    rw [ti,a] at s
    have n := Submodule.finrank_mono (le_inf k b)
    rw [cost,blind]
    omega

theorem feasible_iff {p : Panel 𝕜 V} (h : p.Legal) (k : ℕ) :
    (∃ W : S, Fits W p ∧ load W p.blind ≤ k) ↔ p.cost ≤ k := by
  constructor
  · rintro ⟨_,f,l⟩
    exact (cost_lower h f).trans l
  · intro le
    obtain ⟨W,f,_,e⟩ := attain h
    exact ⟨W,f,e.le.trans le⟩

end Panel
end StateInfo
