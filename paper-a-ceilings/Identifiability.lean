import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Identifiability of the response to a fixed perturbation

Z is the hidden state space, X the space of control observations and Y the response space.
For a fixed perturbation p we write B for Bₚ. A predictor sees only A z; parameters and training data are fixed.
The main theorem quantifies over all hidden states. Use `restricted_iff` for a restricted feasible set.
-/

namespace VCC

section General
variable {Z X Y : Type*}

/-- Equal observations always give equal responses. The maps need not be linear. -/
def Identifiable (A : Z → X) (B : Z → Y) : Prop :=
  ∀ z w, A z = A w → B z = B w

/-- A deterministic predictor exact on every state exists iff the response is constant on each fiber of the observation. -/
theorem predictor_iff_identifiable [Nonempty Y] (A : Z → X) (B : Z → Y) :
    (∃ f : X → Y, ∀ z, f (A z) = B z) ↔ Identifiable A B := by
  constructor
  · rintro ⟨f, hf⟩ z w h
    exact (hf z).symm.trans ((congrArg f h).trans (hf w))
  · intro h
    have hf : Function.FactorsThrough B A := fun z w => h z w
    obtain ⟨f, eq⟩ := (Function.factorsThrough_iff B).mp hf
    exact ⟨f, fun z => (congrFun eq z).symm⟩

/-- If two states share an observation but have different responses, every deterministic predictor errs on one of them. -/
theorem collision_forces_error {A : Z → X} {B : Z → Y} {z w : Z}
    (ha : A z = A w) (hb : B z ≠ B w) (f : X → Y) :
    f (A z) ≠ B z ∨ f (A w) ≠ B w := by
  by_cases hz : f (A z) = B z
  · exact Or.inr fun hw => hb (hz.symm.trans ((congrArg f ha).trans hw))
  · exact Or.inl hz

end General

section Linear
open LinearMap
variable {K Z X Y : Type*} [Field K]
  [AddCommGroup Z] [Module K Z] [AddCommGroup X] [Module K X]
  [AddCommGroup Y] [Module K Y]
  (A : Z →ₗ[K] X) (B : Z →ₗ[K] Y)

/-- Kernel criterion. Necessity compares d with 0; sufficiency uses the difference of two states. -/
theorem identifiable_iff_ker :
    Identifiable A B ↔ ker A ≤ ker B := by
  constructor
  · intro h d hd
    have ha : A d = A 0 := (mem_ker.mp hd).trans (map_zero A).symm
    exact mem_ker.mpr ((h d 0 ha).trans (map_zero B))
  · intro hk z w h
    have hd : z - w ∈ ker A := by
      rw [mem_ker, map_sub, h, sub_self]
    have hb : B (z - w) = 0 := mem_ker.mp (hk hd)
    exact sub_eq_zero.mp ((map_sub B z w).symm.trans hb)

/-- f may be any function; no continuity, linearity or architecture is assumed. -/
theorem predictor_iff_ker :
    (∃ f : X → Y, ∀ z, f (A z) = B z) ↔ ker A ≤ ker B :=
  (predictor_iff_identifiable A B).trans (identifiable_iff_ker A B)

/-- Over a field, a linear model that can be predicted exactly can be predicted exactly by a linear map.
The map is first defined on the range of A through the quotient, then extended to all of X. -/
theorem linear_decoder_iff_ker :
    (∃ L : X →ₗ[K] Y, L.comp A = B) ↔ ker A ≤ ker B := by
  constructor
  · rintro ⟨L, hL⟩
    exact (predictor_iff_ker A B).mp ⟨L, LinearMap.congr_fun hL⟩
  · intro hk
    let D : range A →ₗ[K] Y :=
      ((ker A).liftQ B hk).comp A.quotKerEquivRange.symm.toLinearMap
    obtain ⟨L, hL⟩ := D.exists_extend
    refine ⟨L, LinearMap.ext fun z => ?_⟩
    let hz : A z ∈ range A := ⟨z, rfl⟩
    calc
      L (A z) = D ⟨A z, hz⟩ := LinearMap.congr_fun hL ⟨A z, hz⟩
      _ = (ker A).liftQ B hk (A.quotKerEquivRange.symm ⟨A z, hz⟩) := rfl
      _ = B z := by rw [A.quotKerEquivRange_symm_apply_image]; rfl

/-- When the criterion fails there is one invisible direction. It yields a conflicting pair at every base
point z, and the same pair defeats every predictor. -/
theorem universal_obstruction (hk : ¬ ker A ≤ ker B) :
    ∃ d : Z, A d = 0 ∧ B d ≠ 0 ∧
      ∀ z : Z, A (z + d) = A z ∧ B (z + d) ≠ B z ∧
        ∀ f : X → Y, f (A (z + d)) ≠ B (z + d) ∨ f (A z) ≠ B z := by
  obtain ⟨d, ha, hb⟩ := SetLike.not_le_iff_exists.mp hk
  have hA : A d = 0 := mem_ker.mp ha
  have hB : B d ≠ 0 := fun h => hb (mem_ker.mpr h)
  refine ⟨d, hA, hB, fun z => ?_⟩
  have hz : A (z + d) = A z := by rw [map_add, hA, add_zero]
  have hw : B (z + d) ≠ B z := by simpa only [map_add, ne_eq, add_eq_left] using hB
  exact ⟨hz, hw, collision_forces_error (A := A) (B := B) hz hw⟩

/-- The feasible set S need not be closed under subtraction. Only invisible differences of two points of S matter. -/
theorem restricted_iff (S : Set Z) :
    (∃ f : X → Y, ∀ z ∈ S, f (A z) = B z) ↔
    ∀ z ∈ S, ∀ w ∈ S, z - w ∈ ker A → z - w ∈ ker B := by
  constructor
  · rintro ⟨f, hf⟩ z hz w hw h
    rw [mem_ker, map_sub, sub_eq_zero] at h ⊢
    exact (hf z hz).symm.trans ((congrArg f h).trans (hf w hw))
  · intro h
    have hs : Identifiable (fun z : S => A z) (fun z : S => B z) := by
      intro z w hw
      have hd := h z z.property w w.property
      rw [mem_ker, map_sub, sub_eq_zero, mem_ker, map_sub, sub_eq_zero] at hd
      exact hd hw
    obtain ⟨f, hf⟩ := (predictor_iff_identifiable _ _).mpr hs
    exact ⟨f, fun z hz => hf ⟨z, hz⟩⟩

/-- If C z is also observed on the same state, only conflicts invisible to both A and C remain. -/
theorem augmented_iff {U : Type*} [AddCommGroup U] [Module K U] (C : Z →ₗ[K] U) :
    (∃ f : X × U → Y, ∀ z, f (A z, C z) = B z) ↔ ker A ⊓ ker C ≤ ker B := by
  rw [← LinearMap.ker_prod]
  exact predictor_iff_ker (A.prod C) B

/-- One model receives the perturbation label p. Exact recovery for all p needs the criterion for each p. -/
theorem family_iff {P : Type*} (R : P → Z →ₗ[K] Y) :
    (∃ f : X → P → Y, ∀ p z, f (A z) p = R p z) ↔ ∀ p, ker A ≤ ker (R p) := by
  constructor
  · rintro ⟨f, hf⟩ p
    exact (predictor_iff_ker A (R p)).mp ⟨fun x => f x p, hf p⟩
  · intro hk
    have h := fun p => (predictor_iff_ker A (R p)).mpr (hk p)
    exact ⟨fun x p => Classical.choose (h p) x, fun p => Classical.choose_spec (h p)⟩

end Linear

section Quantitative
variable {Z X I : Type*}

/-- Mean squared error over a finite coordinate set s, averaged over two equally weighted states.
Nonemptiness of s is assumed in the lower bound. -/
noncomputable def pairMSE (s : Finset I) (u v a b : I → ℝ) : ℝ :=
  (∑ i ∈ s, ((u i - a i) ^ 2 + (v i - b i) ^ 2) / 2) / (s.card : ℝ)

/-- On each coordinate the loss is an irreducible term plus the squared distance to the midpoint. -/
theorem midpoint_identity (t a b : ℝ) :
    ((t - a) ^ 2 + (t - b) ^ 2) / 2 =
      (a - b) ^ 2 / 4 + (t - (a + b) / 2) ^ 2 := by
  ring

/-- Exact lower bound on the error over two equally weighted states with the same input; the midpoint attains it.
This holds for the given pair only. -/
theorem sharp_pair_bound {A : Z → X} (B : Z → I → ℝ) {z w : Z}
    (h : A z = A w) (s : Finset I) (hs : s.Nonempty) :
    let floorLoss := (∑ i ∈ s, (B z i - B w i) ^ 2 / 4) / (s.card : ℝ)
    (∀ f : X → I → ℝ, floorLoss ≤ pairMSE s (f (A z)) (f (A w)) (B z) (B w)) ∧
    (∃ f : X → I → ℝ, floorLoss = pairMSE s (f (A z)) (f (A w)) (B z) (B w)) := by
  have hc : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
  constructor
  · intro f
    rw [h, pairMSE]
    apply div_le_div_of_nonneg_right _ hc.le
    apply Finset.sum_le_sum
    intro i _
    rw [midpoint_identity]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · refine ⟨fun _ i => (B z i + B w i) / 2, ?_⟩
    unfold pairMSE
    apply congrArg (fun t : ℝ => t / (s.card : ℝ))
    apply Finset.sum_congr rfl
    intro i _
    rw [midpoint_identity, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero]

end Quantitative

section Examples
open LinearMap

/-- On the real plane, observe the first coordinate and respond with the second. -/
abbrev control : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.fst ℝ ℝ ℝ
abbrev response : (ℝ × ℝ) →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ

/-- The same control 0 with responses 1 and 0. -/
theorem projection_counterexample :
    ¬ (∃ f : ℝ → ℝ, ∀ z, f (control z) = response z) := by
  rw [predictor_iff_ker]
  intro hk
  have h : (0, 1) ∈ ker control := mem_ker.mpr rfl
  exact one_ne_zero (show (1 : ℝ) = 0 from mem_ker.mp (hk h))

/-- Restricted to the diagonal, the same maps become exactly recoverable. -/
theorem diagonal_recovery :
    ∃ f : ℝ → ℝ, ∀ z ∈ {z : ℝ × ℝ | z.1 = z.2}, f (control z) = response z :=
  ⟨id, fun _ hz => hz⟩

/-- Two indistinguishable states with responses 0 and 1 force an equal-weight MSE of at least 1/4. -/
theorem projection_loss (f : ℝ → ℝ) :
    (1 : ℝ) / 4 ≤ ((f (control (0, 0)) - response (0, 0)) ^ 2 +
      (f (control (0, 1)) - response (0, 1)) ^ 2) / 2 := by
  change (1 : ℝ) / 4 ≤ ((f 0 - 0) ^ 2 + (f 0 - 1) ^ 2) / 2
  rw [midpoint_identity]
  linarith only [sq_nonneg (f 0 - ((0 : ℝ) + 1) / 2)]

end Examples

end VCC
