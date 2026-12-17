import Closure
namespace Noise
open Module StateInfo StateInfo.Panel
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "S" => Submodule ℝ V

open Classical in
noncomputable def frontier (b : ℕ) : Panel ℝ V → S
  | .nil => ⊤
  | .step p E _ =>
      if finrank ℝ E = b + finrank ℝ p.blind then frontier b p ⊓ E else frontier b p

theorem line_clear {v : V} {K : S} (h : v ∉ K) : Submodule.span ℝ {v} ⊓ K = ⊥ := by
  apply eq_bot_iff.mpr
  rintro _ ⟨m,t⟩
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp m
  by_cases b : a = 0
  · simp [b]
  have c := K.smul_mem a⁻¹ t
  rw [inv_smul_smul₀ b] at c
  exact False.elim (h c)

variable [FiniteDimensional ℝ V]
theorem dim_test (v : V) (E : S) (b : ℕ) :
    finrank ℝ (E ⊔ Submodule.span ℝ {v} : S) ≤ b ↔
       finrank ℝ E ≤ b ∧ (finrank ℝ E = b → v ∈ E) := by
  let L := Submodule.span ℝ {v}
  by_cases a : v ∈ E
  · have m : L ≤ E := (Submodule.span_singleton_le_iff_mem v E).mpr a
    rw [sup_eq_left.mpr m]
    exact and_iff_left (fun _ => a) |>.symm
  · have h : v ≠ 0 := fun e => a (e.symm ▸ E.zero_mem)
    have d := L.finrank_sup_add_finrank_inf_eq E
    rw [sup_comm, line_clear a,finrank_bot,finrank_span_singleton h] at d
    change finrank ℝ (E ⊔ L : S) ≤ b ↔ _
    rw [show (finrank ℝ E = b → v ∈ E) ↔ finrank ℝ E ≠ b from
      ⟨fun t e => a (t e),fun t e => False.elim (t e)⟩]
    omega

theorem point_checks {v : V} {p : Panel ℝ V} (l : p.Legal) (h : v ∉ p.blind) (b : ℕ) :
    Checks (Submodule.span ℝ {v}) b p ↔ Corners b p ∧ v ∈ frontier b p := by
  induction p with
  | nil => exact iff_of_true trivial ⟨trivial,Submodule.mem_top⟩
  | step p E J ih =>
    have m : v ∉ p.blind := fun e => h (l.2.2.2 e)
    rw [Checks,ih l.1 m,load,line_clear m,finrank_bot,add_zero,dim_test,Corners,frontier]
    split
    · next t =>
        rw [Submodule.mem_inf]
        tauto
    · next t => tauto

theorem point_iff (p : Panel ℝ V) (l : p.Legal) (k : ℕ) (v : V) (h : v ∉ p.blind) :
    LimitFit p (Submodule.span ℝ {v}) k ↔
      LimitFit p ⊥ k ∧ v ∈ frontier (controls p.blind + k) p := by
  rw [frozen_iff p l,load,line_clear h,finrank_bot,and_iff_right (Nat.zero_le k),
    point_checks l h,panel_iff p l]

omit [FiniteDimensional ℝ V] in
theorem surplus (p : Panel ℝ V) (b : ℕ) (h : Corners b p) : frontier (b+1) p = ⊤ := by
  induction p with
  | nil => rfl
  | step p E J ih =>
    have m := h.2
    rw [frontier,if_neg (by omega),ih h.1]

theorem extra_room (p : Panel ℝ V) (l : p.Legal) (k : ℕ)
    (fit : LimitFit p ⊥ k) (v : V) (h : v ∉ p.blind) :
    LimitFit p (Submodule.span ℝ {v}) (k+1) := by
  rw [point_iff p l _ v h,← Nat.add_assoc,surplus _ _ ((panel_iff p l k).mp fit)]
  refine ⟨?_,Submodule.mem_top⟩
  intro F hf δ d
  obtain ⟨W,u,m,g⟩ := fit F hf δ d
  exact ⟨W,u,by omega,g⟩
end Noise
