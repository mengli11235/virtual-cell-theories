import Closure
/-! One fitting model can realize the entire query image simultaneously.
    Exact anchors may spend some of its dimensions in the query kernel. -/
namespace Noise
open Module LinearMap StateInfo StateInfo.Panel
universe uV
variable {V : Type uV} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "S" => Submodule ℝ V

/-- Write W using exactly the allotted number of free columns modulo U. -/
theorem free_frame (U W : S) (u : U ≤ W) {b : ℕ} (r : finrank ℝ W ≤ b) :
    ∃ (Z : Type uV) (_ : NormedAddCommGroup Z) (_ : NormedSpace ℝ Z)
      (_ : FiniteDimensional ℝ Z), finrank ℝ Z + finrank ℝ U = b ∧
        ∃ G : Z →ₗ[ℝ] V, range G ⊔ U = W := by
  obtain ⟨D,h⟩ := U.exists_isCompl
  let C := D ⊓ W
  have j : C ⊔ U = W := by
    unfold C
    rw [sup_comm,← sup_inf_assoc_of_le _ u,h.sup_eq_top,top_inf_eq]
  have i : C ⊓ U = ⊥ := eq_bot_iff.mpr
    ((inf_le_inf_right _ (show C ≤ D from inf_le_left)).trans h.disjoint.symm.le_bot)
  have v := C.finrank_sup_add_finrank_inf_eq U
  rw [j,i,finrank_bot] at v
  let H := Fin (b - finrank ℝ W) → ℝ
  let G : C × H →ₗ[ℝ] V := C.subtype.comp (LinearMap.fst ℝ C H)
  refine ⟨C × H, inferInstance, inferInstance, inferInstance, ?_, G, ?_⟩
  · rw [Module.finrank_prod,show finrank ℝ H = b - finrank ℝ W by simp [H]]
    omega
  · have d : range G = C := by
      apply le_antisymm
      · rintro _ ⟨x,rfl⟩
        exact x.1.property
      · intro v hv
        exact ⟨(⟨v,hv⟩,0),rfl⟩
    rw [d,j]

/-- At a fixed strict tolerance, the rank test needs only one feasible model.
    J is the kernel of the combined side and target readout. -/
theorem coverage_iff (p : Panel ℝ V) (U J : S) (j : J ≤ p.blind) (k : ℕ)
    {F : Set V} (hf : F.Finite) (δ : ℝ) :
    (∃ W : S, U ≤ W ∧ load W p.blind ≤ k ∧ Close F δ U W p ∧ W ⊔ J = ⊤) ↔
    (∃ W : S, U ≤ W ∧ load W p.blind ≤ k ∧ Close F δ U W p) ∧
      controls J + load U J ≤ controls p.blind + k := by
  have a := p.blind.finrank_le
  have b := J.finrank_le
  constructor
  · rintro ⟨W,u,l,c,e⟩
    refine ⟨⟨W,u,l,c⟩,?_⟩
    have m := W.finrank_sup_add_finrank_inf_eq p.blind
    have n := W.finrank_sup_add_finrank_inf_eq J
    rw [e,finrank_top] at n
    have q := (W ⊔ p.blind : S).finrank_le
    have d := Submodule.finrank_mono (inf_le_inf_right J u)
    unfold controls load at *
    omega
  · rintro ⟨⟨W,u,l,c⟩,w⟩
    have r : finrank ℝ W ≤ controls p.blind + k := by
      have m := W.finrank_sup_add_finrank_inf_eq p.blind
      have q := (W ⊔ p.blind : S).finrank_le
      unfold controls load at *
      omega
    obtain ⟨Z,i₁,i₂,i₃,d,G,g⟩ := free_frame U W u r
    have t := U.finrank_sup_add_finrank_inf_eq J
    obtain ⟨H,h,_,s⟩ := grow (close_flex hf δ U p) (G := G) (by rwa [g])
      (U ⊔ J) ⊤ le_top le_top (by rw [finrank_top]; unfold controls load at *; omega)
    have v : (range H ⊔ U : S) ⊔ J = ⊤ := by rw [sup_assoc]; exact top_unique s
    have e : (range H ⊔ U : S) ⊔ p.blind = ⊤ :=
      top_unique (v.ge.trans (sup_le_sup_left j _))
    refine ⟨_,le_sup_right,?_,h,v⟩
    have m := (range H ⊔ U : S).finrank_sup_add_finrank_inf_eq p.blind
    rw [e,finrank_top] at m
    have n := (range H).finrank_sup_add_finrank_inf_eq U
    have q := finrank_range_le H
    unfold controls load at *
    omega

omit [FiniteDimensional ℝ V] in
theorem all_readouts {B : Type*} [AddCommGroup B] [Module ℝ B]
    (R : V →ₗ[ℝ] B) (W : S) :
    W ⊔ ker R = ⊤ ↔ ∀ v : V, ∃ w ∈ W, R w = R v := by
  constructor
  · intro t v
    obtain ⟨w,m,z,p,rfl⟩ := Submodule.mem_sup.mp
      (show v ∈ W ⊔ ker R by rw [t]; exact Submodule.mem_top)
    exact ⟨w,m,by rw [map_add,mem_ker.mp p,add_zero]⟩
  · intro h
    apply top_unique
    intro v _
    obtain ⟨w,m,e⟩ := h v
    exact Submodule.mem_sup.mpr
      ⟨w,m,v-w,mem_ker.mpr (by rw [map_sub,e,sub_self]),add_sub_cancel _ _⟩

theorem limit_coverage_iff (p : Panel ℝ V) (legal : p.Legal)
    (U J : S) (j : J ≤ p.blind) (k : ℕ) :
    (∀ F : Set V, F.Finite → ∀ δ : ℝ, 0 < δ →
      ∃ W : S, U ≤ W ∧ load W p.blind ≤ k ∧ Close F δ U W p ∧ W ⊔ J = ⊤) ↔
    (load U p.blind ≤ k ∧ Checks U (controls p.blind + k) p) ∧
      controls J + load U J ≤ controls p.blind + k := by
  rw [← frozen_iff p legal U k]
  constructor
  · intro h
    refine ⟨?_,((coverage_iff p U J j k Set.finite_empty 1).mp
      (h ∅ Set.finite_empty 1 one_pos)).2⟩
    intro F hf δ d
    exact ((coverage_iff p U J j k hf δ).mp (h F hf δ d)).1
  · rintro ⟨a,b⟩ F hf δ d
    exact (coverage_iff p U J j k hf δ).mpr ⟨a F hf δ d,b⟩
end Noise
