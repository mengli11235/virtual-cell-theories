import Obstruct
import GridMore
import EuclidHex

/-! Proposition `prop:obstruct`, planar part, for the optimum: on every odd wheel the least
worst deviation over all admissible planar labelings is attained and exceeds `1/4`. -/
namespace VCC.Appx
noncomputable section
open Finset DesignRisk VCC.Realization

section Agree
variable {X I G : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [Fintype I]
  [DecidableEq I] (D : Layout X I G)

/-- The squared radius `sqRad` agrees with the squared minimax error over all `1`-Lipschitz
maps (`VCC.Euclid.minimaxSq`, via Kirszbraun) at pair queries. -/
theorem sqRad_eq_minimax {g : G} {a b : I} (he : D.e g = {a,b}) {y : I → Plane}
    (hy : VectorRisk.diam y 2) : sqRad D y g = VCC.Euclid.minimaxSq D.x y 1 (D.q g) := by
  rw [sqRad_pair D he hy, VCC.Euclid.lens_eq (by rw [VCC.Euclid.finrank_plane]) D he hy le_rfl]
  ring

/-- The same at singleton queries. -/
theorem sqRad_eq_minimax_single {g : G} {r : I} (he : D.e g = {r}) {y : I → Plane}
    (hy : VectorRisk.diam y 2) : sqRad D y g = VCC.Euclid.minimaxSq D.x y 1 (D.q g) := by
  rw [sqRad_single D he hy, VCC.Euclid.reference_eq (by rw [VCC.Euclid.finrank_plane]) D he hy
    le_rfl]
  ring

end Agree

section Wheel
variable (k : ℕ)

/-- Endpoints of the wheel requests. -/
def wa : Fin (2*k+1) ⊕ Fin (2*k+1) → Option (Fin (2*k+1))
  | Sum.inl i => some i
  | Sum.inr _ => none

def wb : Fin (2*k+1) ⊕ Fin (2*k+1) → Option (Fin (2*k+1))
  | Sum.inl i => some (i+1)
  | Sum.inr i => some i

theorem wheel_pairs (g : Fin (2*k+1) ⊕ Fin (2*k+1)) :
    wheelEdges k (some g) = {wa k g, wb k g} := by
  cases g <;> rfl

theorem wheel_ne {k : ℕ} (hk : 1 ≤ k) (g : Fin (2*k+1) ⊕ Fin (2*k+1)) : wa k g ≠ wb k g := by
  cases g with
  | inl i => exact fun e => fin_ne_succ hk i (Option.some_injective _ e).symm
  | inr i => exact Option.noConfusion

theorem fin3_two (h x y : Fin 3) (hx : x ≠ h) (hy : y ≠ h) (hxy : x ≠ y) :
    decide (x = h + 1) ≠ decide (y = h + 1) := by
  revert h x y
  decide

/-- An odd wheel is not three-colourable. -/
theorem wheel_not_colourable : ¬ VCC.Euclid.Colorable3 (wa k) (wb k) := by
  rintro ⟨c,hc⟩
  apply odd_cycle (fun i => decide (c (some i) = c none + 1))
  intro i
  exact (fin3_two _ _ _ (fun e => hc (Sum.inr (i+1)) e.symm) (fun e => hc (Sum.inr i) e.symm)
    (fun e => hc (Sum.inl i) e.symm))

/-- Proposition `prop:obstruct`, planar part, uniform version: on the integer sites with planar
labels of diameter at most two and squared loss, the least possible worst deviation of the
requests of squared gap `-1` on an odd wheel (`k ≥ 1`) is attained and is larger than `1/4`. -/
theorem obstruct_planar_optimum {k : ℕ} (hk : 1 ≤ k) :
    let D := IntegerSites.model (wheelEdges k) (wheel_card k)
    ∃ v, IsLeast ((fun y => univ.sup' univ_nonempty fun g =>
        |(sqRad D y (some g) - sqRad D y none) - (-1)|) ''
        {y : Option (Fin (2*k+1)) → Plane | VectorRisk.diam y 2}) v ∧ 1/4 < v := by
  intro D
  let D' := edgesOnly D
  have he (g : Fin (2*k+1) ⊕ Fin (2*k+1)) : D'.e g = {wa k g, wb k g} := wheel_pairs k g
  obtain ⟨v,hv,hlt⟩ := (VCC.Euclid.planar_gap_proved D' (wa k) (wb k) he (wheel_ne hk)).2
    (wheel_not_colourable k)
  have W (y : Option (Fin (2*k+1)) → Plane) (hy : VectorRisk.diam y 2) :
      (univ.sup' univ_nonempty fun g => |(sqRad D y (some g) - sqRad D y none) - (-1)|) =
        VCC.Euclid.edgeMax D' y 1 - 120 := by
    have pt (g : Fin (2*k+1) ⊕ Fin (2*k+1)) :
        |(sqRad D y (some g) - sqRad D y none) - (-1)| =
          VCC.Euclid.minimaxSq D'.x y 1 (D'.q g) - 120 := by
      rw [sqRad_pair D ((wheel_pairs k g).trans rfl) hy, sqRad_single D (g := none) rfl hy,
        VCC.Euclid.lens_eq (by rw [VCC.Euclid.finrank_plane]) D' (he g) hy le_rfl]
      have h2 := hy (wa k g) (wb k g)
      have h0 := dist_nonneg (x := y (wa k g)) (y := y (wb k g))
      rw [abs_of_nonneg (by nlinarith)]
      ring
    simp only [pt]
    unfold VCC.Euclid.edgeMax
    apply le_antisymm
    · exact sup'_le _ _ fun g _ => by
        linarith [le_sup' (fun g => VCC.Euclid.minimaxSq D'.x y 1 (D'.q g)) (mem_univ g)]
    · obtain ⟨g,_,hg⟩ := exists_mem_eq_sup' univ_nonempty
        (fun g => VCC.Euclid.minimaxSq D'.x y 1 (D'.q g))
      rw [hg]
      exact le_sup' (fun g => VCC.Euclid.minimaxSq D'.x y 1 (D'.q g) - 120) (mem_univ g)
  refine ⟨v - 120, ⟨?_, ?_⟩, by linarith⟩
  · obtain ⟨y,hy,hyv⟩ := hv.1
    dsimp only at hyv
    exact ⟨y, hy, by dsimp only; rw [W y hy, hyv]⟩
  · rintro _ ⟨y,hy,rfl⟩
    dsimp only
    rw [W y hy]
    linarith [hv.2 ⟨y, hy, rfl⟩]

end Wheel

end
end VCC.Appx
