import Frozen
/-! A small change in the historical records can move the query without bound.
The side map (including control) is preserved by the change. -/
namespace Noise
open LinearMap Module StateInfo StateInfo.Panel
variable {V B : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [AddCommGroup B] [Module ℝ B]
local notation "S" => Submodule ℝ V

theorem fit_close (p : Panel ℝ V) (W : S) (f : Fits W p)
    (F : Set V) {δ : ℝ} (d : 0 < δ) : Close F δ ⊥ W p := by
  induction p with
  | nil => trivial
  | step p E J ih =>
    refine ⟨ih f.1,?_⟩
    rw [sup_bot_eq]
    exact fun v _ hv => ⟨v,f.2 hv,by simpa using d⟩

theorem shift_budget [FiniteDimensional ℝ V] (K W : S) (G : W →ₗ[ℝ] V)
    (shift : ∀ v : W, G v - (v : V) ∈ K) : load (range G) K ≤ load W K := by
  have a : range G ⊓ K ≤ (K.comap W.subtype).map G := by
    rintro _ ⟨⟨w,rfl⟩,h⟩
    have m := K.sub_mem h (shift w)
    rw [sub_sub_cancel] at m
    exact ⟨w,m,rfl⟩
  unfold load
  have r := (Submodule.finrank_mono a).trans (Submodule.finrank_map_le G _)
  rwa [← Submodule.finrank_map_subtype_eq W (K.comap W.subtype),
    Submodule.map_comap_subtype] at r

theorem move_record (S₀ : V →ₗ[ℝ] B) (T : V →ₗ[ℝ] ℝ) (W : S)
    (P : (W →ₗ[ℝ] V) → Prop) (flex : Flexible P) (start : P W.subtype)
    (u : W) (nu : u.val ≠ 0)
    (z : V) (sz : S₀ z = 0) (tz : T z ≠ 0) :
    ∃ G : W →ₗ[ℝ] V, P G ∧ (∀ w, S₀ (G w) = S₀ w) ∧ T (G u) ≠ 0 := by
  by_cases done : T u.val ≠ 0
  · exact ⟨W.subtype,start,fun _ => rfl,done⟩
  obtain ⟨f,e⟩ := dual_one u (fun h => nu (congrArg Subtype.val h))
  obtain ⟨t,h,g⟩ := take_step flex start (f.smulRight z)
  let G := W.subtype + t • f.smulRight z
  have ev (w : W) : G w = (w : V) + t • f w • z := rfl
  refine ⟨G,g,fun w => ?_,?_⟩
  · rw [ev,map_add,map_smul,map_smul,sz,smul_zero,smul_zero,add_zero]
  · rw [ev,e,one_smul,map_add,not_not.mp done,zero_add,map_smul,smul_eq_mul]
    exact mul_ne_zero h tz

theorem escape [FiniteDimensional ℝ V] {p : Panel ℝ V} {W : S}
    (S₀ : V →ₗ[ℝ] B) (T : V →ₗ[ℝ] ℝ) (incl : ker S₀ ≤ p.blind)
    (a u : V) (ma : a ∈ W) (mu : u ∈ W) (nu : u ≠ 0) (su : S₀ u = 0)
    (z : V) (sz : S₀ z = 0) (tz : T z ≠ 0)
    (F : Set V) (hf : F.Finite) {δ : ℝ}
    (start : Close F δ ⊥ W p) (y : ℝ) :
    ∃ R : S, Close F δ ⊥ R p ∧ load R p.blind ≤ load W p.blind ∧
      ∃ v ∈ R, S₀ v = S₀ a ∧ T v = y := by
  let P := fun G : W →ₗ[ℝ] V => Close F δ ⊥ (range G ⊔ ⊥) p
  have b : P W.subtype := by unfold P; rwa [Submodule.range_subtype,sup_bot_eq]
  let w : W := ⟨u,mu⟩
  obtain ⟨G,g,s,r⟩ := move_record S₀ T W P (close_flex hf δ ⊥ p) b w nu z sz tz
  let x : W := ⟨a,ma⟩
  let c := (y - T (G x)) / T (G w)
  refine ⟨range G,?_,shift_budget _ _ G ?_,G (x+c • w),⟨_,rfl⟩,?_,?_⟩
  · unfold P at g
    rwa [sup_bot_eq] at g
  · intro v
    apply incl
    exact mem_ker.mpr (by rw [map_sub,s,sub_self])
  · rw [s,Submodule.coe_add,Submodule.coe_smul_of_tower,map_add,map_smul]
    change S₀ a + c • S₀ u = _
    rw [su,smul_zero,add_zero]
  · rw [map_add,map_smul,map_add,map_smul,smul_eq_mul]
    unfold c
    rw [div_mul_cancel₀ _ r,add_sub_cancel]
end Noise
