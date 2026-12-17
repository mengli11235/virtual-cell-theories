import Identifiability
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Known maps, finite paired panels and compression of a prescribed proxy. -/
namespace StateInfo
open LinearMap Module
variable {𝕜 V X Y U : Type*} [Field 𝕜]
  [AddCommGroup V] [Module 𝕜 V] [AddCommGroup X] [Module 𝕜 X]
  [AddCommGroup Y] [Module 𝕜 Y] [AddCommGroup U] [Module 𝕜 U]

def invisible (A : V →ₗ[𝕜] X) (B : V →ₗ[𝕜] Y) : Submodule 𝕜 Y := (ker A).map B

theorem zero_iff (A : V →ₗ[𝕜] X) (B : V →ₗ[𝕜] Y) :
    invisible A B = ⊥ ↔ VCC.Identifiable A B := by
  rw [VCC.identifiable_iff_ker, eq_bot_iff]
  constructor
  · intro h v hv
    exact mem_ker.mpr (((Submodule.mem_bot 𝕜).mp) (h (show B v ∈ invisible A B from ⟨v,hv,rfl⟩)))
  · rintro h _ ⟨v,hv,rfl⟩
    exact ((Submodule.mem_bot 𝕜).mpr) (mem_ker.mp (h hv))

theorem sampled_le (A : V →ₗ[𝕜] X) (B : V →ₗ[𝕜] Y)
    {D : Type*} [AddCommGroup D] [Module 𝕜 D] (S : D →ₗ[𝕜] V) :
    invisible (A.comp S) (B.comp S) ≤ invisible A B := by
  rintro _ ⟨c,h,rfl⟩
  exact ⟨S c,h,rfl⟩

theorem sampled_eq (A : V →ₗ[𝕜] X) (B : V →ₗ[𝕜] Y)
    {D : Type*} [AddCommGroup D] [Module 𝕜 D] (S : D →ₗ[𝕜] V)
    (h : ker A ≤ range S) : invisible (A.comp S) (B.comp S) = invisible A B := by
  refine le_antisymm (sampled_le A B S) ?_
  rintro _ ⟨v,hv,rfl⟩
  obtain ⟨d,rfl⟩ := h hv
  exact ⟨d,hv,rfl⟩

variable [FiniteDimensional 𝕜 V]
theorem rank_on (S : Submodule 𝕜 V) (B : V →ₗ[𝕜] Y) :
    finrank 𝕜 (S.map B) + finrank 𝕜 (S ⊓ ker B : Submodule 𝕜 V) = finrank 𝕜 S := by
  have h := (B.domRestrict S).finrank_range_add_finrank_ker
  rw [range_domRestrict, ker_domRestrict, ← Submodule.finrank_map_subtype_eq,
    Submodule.map_comap_subtype] at h
  exact h

theorem rank_identity (A : V →ₗ[𝕜] X) (B : V →ₗ[𝕜] Y) :
    finrank 𝕜 (range A) + finrank 𝕜 (invisible A B) = finrank 𝕜 (range (A.prod B)) := by
  have ha := A.finrank_range_add_finrank_ker
  have hb := (A.prod B).finrank_range_add_finrank_ker
  rw [ker_prod] at hb
  have h := rank_on (ker A) B
  unfold invisible
  omega

theorem lower (H : Submodule 𝕜 V) (B : V →ₗ[𝕜] Y) (P : V →ₗ[𝕜] U)
    (h : H ⊓ ker P ≤ ker B) :
    finrank 𝕜 (H.map B) ≤ finrank 𝕜 (H.map P) := by
  have t := Submodule.finrank_mono (le_inf inf_le_left h : H ⊓ ker P ≤ H ⊓ ker B)
  have a := rank_on H P
  have b := rank_on H B
  omega

omit [FiniteDimensional 𝕜 V] in
theorem optimal_extension (H : Submodule 𝕜 V) (B : V →ₗ[𝕜] Y) :
    ∃ C : V →ₗ[𝕜] (H.map B), ∀ v ∈ H, (C v : Y) = B v := by
  let D := (B.domRestrict H).codRestrict (H.map B) (fun v => ⟨v,v.property,rfl⟩)
  obtain ⟨C,h⟩ := D.exists_extend
  refine ⟨C,fun v hv => ?_⟩
  have e : C v = D ⟨v,hv⟩ := LinearMap.congr_fun h ⟨v,hv⟩
  rw [e]
  rfl

omit [FiniteDimensional 𝕜 V] in
theorem optimal_proxy (H : Submodule 𝕜 V) (B : V →ₗ[𝕜] Y) (P : V →ₗ[𝕜] U)
    (h : H ⊓ ker P ≤ ker B) :
    ∃ C : U →ₗ[𝕜] (H.map B), ∀ v ∈ H, (C (P v) : Y) = B v := by
  obtain ⟨C,hc⟩ := optimal_extension H B
  have hk : ker (P.domRestrict H) ≤ ker (C.domRestrict H) := by
    intro v hv
    apply mem_ker.mpr
    apply Subtype.ext
    exact (hc v v.property).trans (mem_ker.mp (h ⟨v.property,hv⟩))
  obtain ⟨D,hd⟩ := (VCC.linear_decoder_iff_ker _ _).mpr hk
  refine ⟨D,fun v hv => ?_⟩
  have e : D (P v) = C v := LinearMap.congr_fun hd ⟨v,hv⟩
  rw [e,hc v hv]

theorem minimal_dimension (A : V →ₗ[𝕜] X) (B : V →ₗ[𝕜] Y) :
    (∃ C : V →ₗ[𝕜] (invisible A B), ∃ f : X × (invisible A B) → Y,
        ∀ v, f (A v,C v) = B v) ∧
    (∀ (P : V →ₗ[𝕜] U), (∃ f : X × U → Y, ∀ v, f (A v,P v) = B v) →
      finrank 𝕜 (invisible A B) ≤ finrank 𝕜 ((ker A).map P)) := by
  constructor
  · obtain ⟨C,hc⟩ := optimal_extension (ker A) B
    refine ⟨C,(VCC.augmented_iff A B C).mpr ?_⟩
    intro v hv
    apply mem_ker.mpr
    rw [← hc v hv.1,mem_ker.mp hv.2]
    rfl
  · exact fun P h => lower _ B P ((VCC.augmented_iff A B P).mp h)

end StateInfo
