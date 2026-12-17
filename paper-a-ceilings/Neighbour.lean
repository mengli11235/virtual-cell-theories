import Grow
namespace Noise
open Module LinearMap Filter Topology StateInfo StateInfo.Panel
variable {V Z : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [AddCommGroup Z] [Module ℝ Z]
local notation "S" => Submodule ℝ V

/-- Approximate each tested record modulo the given missing coordinates. -/
def Near (F : Set V) (δ : ℝ) (E R : S) :=
  ∀ v ∈ F, v ∈ E → ∃ w ∈ R, dist w v < δ

def Close (F : Set V) (δ : ℝ) (U W : S) : Panel ℝ V → Prop
  | .nil => True
  | .step p E _ => Close F δ U W p ∧ Near F δ (E ⊔ U) (W ⊔ p.blind)

/-- The rank budget is measured in free columns in addition to the fixed subspace U. -/
def Caps (U : S) (r : ℕ) : Panel ℝ V → Prop
  | .nil => True
  | .step p E _ => Caps U r p ∧ finrank ℝ (E ⊔ U : S) ≤ r + finrank ℝ (U ⊔ p.blind : S)

theorem near_flex {F : Set V} (hf : F.Finite) (δ : ℝ) (U K E : S) :
    Flexible (fun G : Z →ₗ[ℝ] V => Near F δ E ((range G ⊔ U) ⊔ K)) := by
  intro G h R
  apply (eventually_all_finite hf).mpr
  intro v hv
  by_cases e : v ∈ E
  · obtain ⟨w,m,t⟩ := h v hv e
    rw [sup_assoc] at m
    obtain ⟨_,⟨z,rfl⟩,k,hk,rfl⟩ := Submodule.mem_sup.mp m
    have c : Continuous (fun a : ℝ => dist (G z + a • R z + k) v) :=
      ((continuous_const.add (continuous_id.smul continuous_const)).add
        continuous_const).dist continuous_const
    have b : ∀ᶠ a : ℝ in 𝓝 0, dist (G z + a • R z + k) v < δ :=
      c.continuousAt.eventually (gt_mem_nhds (by simpa using t))
    refine b.mono fun a ha _ => ⟨_,?_,ha⟩
    rw [sup_assoc]
    exact Submodule.mem_sup.mpr ⟨_,⟨z,rfl⟩,k,hk,rfl⟩
  · exact Eventually.of_forall fun _ hv' => False.elim (e hv')

theorem close_flex {F : Set V} (hf : F.Finite) (δ : ℝ) (U : S) (p : Panel ℝ V) :
    Flexible (fun G : Z →ₗ[ℝ] V => Close F δ U (range G ⊔ U) p) := by
  induction p with
  | nil => exact fun _ _ _ => Eventually.of_forall fun _ => trivial
  | step p E J ih =>
    intro G h R
    exact (ih G h.1 R).and (near_flex hf δ U p.blind (E ⊔ U) G h.2 R)

variable [FiniteDimensional ℝ V]
theorem stable_rank (E : S) :
    ∃ (F : Set V), F.Finite ∧ ∃ δ > 0, ∀ R : S,
      Near F δ E R → finrank ℝ E ≤ finrank ℝ R := by
  classical
  let b := Module.finBasis ℝ E
  let f : Fin (finrank ℝ E) → V := E.subtype ∘ b
  have i : LinearIndependent ℝ f := b.linearIndependent.map' E.subtype
    (ker_eq_bot.mpr E.subtype_injective)
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp i.eventually
  refine ⟨Set.range f,Set.finite_range f,δ,hδ,?_⟩
  intro R near
  have a : ∀ j, ∃ w : R, dist (w : V) (f j) < δ := by
    intro j
    obtain ⟨v,hv,d⟩ := near (f j) ⟨j,rfl⟩ (b j).property
    exact ⟨⟨v,hv⟩,d⟩
  choose w hw using a
  have d : dist (R.subtype ∘ w) f < δ := (dist_pi_lt_iff hδ).mpr hw
  have l : LinearIndependent ℝ w := LinearIndependent.of_comp R.subtype (h d)
  simpa using l.fintype_card_le_finrank

theorem simultaneous (Z : Type*) [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    {F : Set V} (hf : F.Finite) {δ : ℝ} (pos : 0 < δ) (U : S)
    {p : Panel ℝ V} (l : p.Legal) (c : Caps U (finrank ℝ Z) p) :
    ∃ G : Z →ₗ[ℝ] V, Close F δ U (range G ⊔ U) p ∧ range G ≤ p.data ⊔ U := by
  induction p with
  | nil => exact ⟨0,trivial,by rw [range_zero]; exact bot_le⟩
  | step p E J ih =>
    obtain ⟨a,b,d,_⟩ := l
    obtain ⟨G,g,t⟩ := ih a c.1
    obtain ⟨H,h,e,m⟩ := grow (close_flex hf δ U p) (G := G) g
      (U ⊔ p.blind) (E ⊔ U) (sup_le le_sup_right (d.trans le_sup_left))
      (t.trans (sup_le_sup_right b _)) c.2
    refine ⟨H,⟨h,?_⟩,e⟩
    intro v _ hv
    exact ⟨v,by rw [sup_assoc]; exact m hv,by simpa using pos⟩
end Noise
