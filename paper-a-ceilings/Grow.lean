import Completion
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! A rank increasing move preserving any finite collection of strict tests. -/
namespace Noise
open Module LinearMap Filter Topology
variable {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [AddCommGroup Z] [Module ℝ Z]
local notation "S" => Submodule ℝ V

def Flexible (P : (Z →ₗ[ℝ] V) → Prop) :=
  ∀ G, P G → ∀ R, ∀ᶠ t : ℝ in 𝓝 0, P (G + t • R)

theorem take_step {P : (Z →ₗ[ℝ] V) → Prop} (h : Flexible P)
    {G} (g : P G) (R : Z →ₗ[ℝ] V) : ∃ t : ℝ, t ≠ 0 ∧ P (G + t • R) := by
  have a := (h G g R).filter_mono (nhdsWithin_le_nhds (s := ({0} : Set ℝ)ᶜ))
  have b : ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 := self_mem_nhdsWithin
  exact (b.and a).exists

theorem dual_one (u : Z) (h : u ≠ 0) : ∃ f : Z →ₗ[ℝ] ℝ, f u = 1 := by
  let L := LinearMap.toSpanSingleton ℝ Z u
  have k : ker L = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    have a : x • u = 0 := mem_ker.mp hx
    exact (Submodule.mem_bot ℝ).mpr ((smul_eq_zero.mp a).resolve_right h)
  obtain ⟨f,hf⟩ := L.exists_leftInverse_of_injective k
  have e : f ((1:ℝ) • u) = 1 := LinearMap.congr_fun hf (1 : ℝ)
  exact ⟨f,by simpa using e⟩

theorem bump {P : (Z →ₗ[ℝ] V) → Prop} (h : Flexible P)
    (K E : S) {G : Z →ₗ[ℝ] V} (g : P G) (inside : range G ≤ E)
    (u : Z) (hu : u ≠ 0) (ku : G u ∈ K) (v : V) (hv : v ∈ E) (out : v ∉ range G ⊔ K) :
    ∃ H : Z →ₗ[ℝ] V, P H ∧ range H ≤ E ∧ range G ⊔ K < range H ⊔ K := by
  obtain ⟨f,e⟩ := dual_one u hu
  obtain ⟨t,ht,p⟩ := take_step h g (f.smulRight v)
  let H := G + t • f.smulRight v
  have ev (x : Z) : H x = G x + t • f x • v := rfl
  have a (x : Z) : H x ∈ range H ⊔ K :=
    (le_sup_left : range H ≤ range H ⊔ K) ⟨x,rfl⟩
  have b : v ∈ range H ⊔ K := by
    have r := (range H ⊔ K : S).sub_mem (a u) ((le_sup_right : K ≤ range H ⊔ K) ku)
    rw [ev,e,one_smul,add_sub_cancel_left] at r
    have s := (range H ⊔ K : S).smul_mem t⁻¹ r
    rwa [inv_smul_smul₀ ht] at s
  refine ⟨H,p,?_,lt_iff_le_not_le.mpr ⟨sup_le ?_ le_sup_right,fun j => out (j b)⟩⟩
  · rintro _ ⟨x,rfl⟩
    rw [ev]
    exact E.add_mem (inside ⟨x,rfl⟩) (E.smul_mem _ (E.smul_mem _ hv))
  · rintro _ ⟨x,rfl⟩
    have r := (range H ⊔ K : S).sub_mem (a x)
      ((range H ⊔ K : S).smul_mem t ((range H ⊔ K : S).smul_mem (f x) b))
    rwa [ev,add_sub_cancel_right] at r

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ Z]

theorem hole (K : S) (G : Z →ₗ[ℝ] V)
    (small : finrank ℝ (range G ⊔ K : S) < finrank ℝ Z + finrank ℝ K) :
    ∃ u, u ≠ 0 ∧ G u ∈ K := by
  by_contra! h
  have inj : ker G = ⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    apply (Submodule.mem_bot ℝ).mpr
    by_contra e
    exact h x e (by rw [mem_ker.mp hx]; exact K.zero_mem)
  have z : range G ⊓ K = ⊥ := by
    apply eq_bot_iff.mpr
    rintro _ ⟨⟨x,rfl⟩,hx⟩
    by_cases b : x = 0
    · simp [b]
    exact False.elim (h x b hx)
  have m := (range G).finrank_sup_add_finrank_inf_eq K
  rw [z,finrank_bot,finrank_range_of_inj (ker_eq_bot.mp inj)] at m
  omega

theorem grow {P : (Z →ₗ[ℝ] V) → Prop} (h : Flexible P)
    {G : Z →ₗ[ℝ] V} (g : P G) (K E : S) (ke : K ≤ E) (inside : range G ≤ E)
    (cap : finrank ℝ E ≤ finrank ℝ Z + finrank ℝ K) :
    ∃ H : Z →ₗ[ℝ] V, P H ∧ range H ≤ E ∧ E ≤ range H ⊔ K := by
  suffices ∀ n : ℕ, ∀ B : Z →ₗ[ℝ] V, P B → range B ≤ E →
      finrank ℝ E - finrank ℝ (range B ⊔ K : S) ≤ n →
      ∃ H : Z →ₗ[ℝ] V, P H ∧ range H ≤ E ∧ E ≤ range H ⊔ K from
    this _ G g inside le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B p a bound
    by_cases done : E ≤ range B ⊔ K
    · exact ⟨B,p,a,done⟩
    have s := Submodule.finrank_lt_finrank_of_lt
      (lt_iff_le_not_le.mpr ⟨sup_le a ke,done⟩)
    obtain ⟨u,hu,ku⟩ := hole K B (lt_of_lt_of_le s cap)
    obtain ⟨v,hv,o⟩ := Set.not_subset.mp (show ¬ (E : Set V) ⊆ (↑(range B ⊔ K : S) : Set V)
      from done)
    obtain ⟨H,q,c,b⟩ := bump h K E p a u hu ku v hv o
    have r := Submodule.finrank_lt_finrank_of_lt b
    exact ih (finrank ℝ E - finrank ℝ (range H ⊔ K : S)) (by omega) H q c le_rfl
end Noise
