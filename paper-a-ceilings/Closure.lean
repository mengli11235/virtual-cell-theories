import Neighbour
namespace Noise
open Module LinearMap StateInfo StateInfo.Panel
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "S" => Submodule ℝ V

noncomputable def controls (K : S) := finrank ℝ V - finrank ℝ K

/-- Fixed complete records in U remain exact, only the training observations move. -/
def LimitFit (p : Panel ℝ V) (U : S) (k : ℕ) :=
  ∀ (F : Set V), F.Finite → ∀ δ : ℝ, 0 < δ → ∃ W : S,
    U ≤ W ∧ load W p.blind ≤ k ∧ Close F δ U W p

variable [FiniteDimensional ℝ V]
theorem necessary {U : S} {n : ℕ} (p : Panel ℝ V)
    (h : ∀ (F : Set V), F.Finite → ∀ δ : ℝ, 0 < δ → ∃ W : S,
      U ≤ W ∧ finrank ℝ W ≤ n + finrank ℝ U ∧ Close F δ U W p) : Caps U n p := by
  induction p with
  | nil => trivial
  | step p E J ih =>
    refine ⟨ih ?_,?_⟩
    · intro F hf δ d
      obtain ⟨W,u,r,g⟩ := h F hf δ d
      exact ⟨W,u,r,g.1⟩
    · obtain ⟨F,hf,δ,d,t⟩ := stable_rank (E ⊔ U)
      obtain ⟨W,u,r,g⟩ := h F hf δ d
      have s := t _ g.2
      have a := W.finrank_sup_add_finrank_inf_eq p.blind
      have b := U.finrank_sup_add_finrank_inf_eq p.blind
      have c := Submodule.finrank_mono (inf_le_inf_right p.blind u)
      omega

theorem full_lift {U : S} {n : ℕ} {p : Panel ℝ V} (l : p.Legal) (c : Caps U n p)
    (r : finrank ℝ V ≤ n + finrank ℝ (U ⊔ p.blind : S))
    {F : Set V} (hf : F.Finite) {δ : ℝ} (d : 0 < δ) :
    ∃ W : S, U ≤ W ∧ W ⊔ p.blind = ⊤ ∧
      finrank ℝ W ≤ n + finrank ℝ U ∧ Close F δ U W p := by
  have dim : finrank ℝ (Fin n → ℝ) = n := by rw [finrank_pi,Fintype.card_fin]
  obtain ⟨G,g,_⟩ := simultaneous (Fin n → ℝ) hf d U l (by rwa [dim])
  obtain ⟨H,h,_,a⟩ := grow (close_flex hf δ U p) (G := G) g (U ⊔ p.blind)
    ⊤ le_top le_top (by rw [finrank_top,dim]; exact r)
  refine ⟨range H ⊔ U,le_sup_right,by rw [sup_assoc]; exact top_unique a,?_,h⟩
  have b := (range H).finrank_sup_add_finrank_inf_eq U
  have j := H.finrank_range_le
  omega

theorem closure_iff (p : Panel ℝ V) (l : p.Legal) (U : S) (k : ℕ) :
    LimitFit p U k ↔ load U p.blind ≤ k ∧
      Caps U (controls p.blind + k - finrank ℝ U) p := by
  have x := U.finrank_sup_add_finrank_inf_eq p.blind
  have y := (U ⊔ p.blind : S).finrank_le
  have z := p.blind.finrank_le
  unfold load controls
  constructor
  · intro h
    obtain ⟨W,w,s,_⟩ := h ∅ Set.finite_empty 1 one_pos
    refine ⟨(Submodule.finrank_mono (inf_le_inf_right p.blind w)).trans s,necessary p ?_⟩
    intro F hf δ d
    obtain ⟨R,u,v,f⟩ := h F hf δ d
    have b := R.finrank_sup_add_finrank_inf_eq p.blind
    have t := (R ⊔ p.blind : S).finrank_le
    unfold load at v
    exact ⟨R,u,by omega,f⟩
  · rintro ⟨a,c⟩ F hf δ d
    obtain ⟨W,w,t,b,f⟩ := full_lift l c (by omega) hf d
    have e := W.finrank_sup_add_finrank_inf_eq p.blind
    rw [t,finrank_top] at e
    refine ⟨W,w,?_,f⟩
    unfold load
    omega

/-- A per-level inequality written without a truncated subtraction. -/
def Checks (U : S) (b : ℕ) : Panel ℝ V → Prop
  | .nil => True
  | .step p E _ => Checks U b p ∧
    finrank ℝ (E ⊔ U : S) + load U p.blind ≤ b + finrank ℝ p.blind

theorem checks_caps (p : Panel ℝ V) (U : S) (b : ℕ) (h : finrank ℝ U ≤ b) :
    Caps U (b - finrank ℝ U) p ↔ Checks U b p := by
  induction p with
  | nil => exact Iff.rfl
  | step p E J ih =>
    rw [Checks,Caps,ih]
    have a := U.finrank_sup_add_finrank_inf_eq p.blind
    unfold load
    exact and_congr_right fun _ => by omega

theorem frozen_iff (p : Panel ℝ V) (l : p.Legal) (U : S) (k : ℕ) :
    LimitFit p U k ↔ load U p.blind ≤ k ∧ Checks U (controls p.blind + k) p := by
  rw [closure_iff p l]
  apply and_congr_right
  intro h
  apply checks_caps
  have t := (U ⊔ p.blind : S).finrank_le
  have r := U.finrank_sup_add_finrank_inf_eq p.blind
  unfold load at h
  unfold controls
  omega

def Corners (b : ℕ) : Panel ℝ V → Prop
  | .nil => True
  | .step p E _ => Corners b p ∧ finrank ℝ E ≤ b + finrank ℝ p.blind

omit [FiniteDimensional ℝ V] in
theorem corners_bot (p : Panel ℝ V) (b : ℕ) :
    Checks ⊥ b p ↔ Corners b p := by
  induction p with
  | nil => exact Iff.rfl
  | step p E J ih => rw [Checks,Corners,ih,sup_bot_eq,load,bot_inf_eq,finrank_bot,add_zero]

theorem panel_iff (p : Panel ℝ V) (l : p.Legal) (k : ℕ) :
    LimitFit p ⊥ k ↔ Corners (controls p.blind + k) p := by
  rw [frozen_iff p l,corners_bot]
  rw [load,bot_inf_eq,finrank_bot]; exact and_iff_right (Nat.zero_le k)
end Noise
