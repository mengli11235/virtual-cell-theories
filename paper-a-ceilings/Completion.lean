import Panels
/-! Charge for an arbitrary batch of proposed complete records. -/
namespace StateInfo
namespace Panel
open Module
variable {𝕜 V : Type*} [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]
local notation "S" => Submodule 𝕜 V

def attach (U : S) : Panel 𝕜 V → Panel 𝕜 V
  | .nil => .step .nil U ⊥
  | .step p E J => .step (attach U p) (E ⊔ U) J

theorem attach_blind (U : S) (p : Panel 𝕜 V) : (attach U p).blind = p.blind := by
  cases p <;> rfl

theorem attach_data (U : S) (p : Panel 𝕜 V) : (attach U p).data = p.data ⊔ U := by
  cases p <;> simp [attach,data]

theorem attach_legal (U : S) {p : Panel 𝕜 V} (h : p.Legal) : (attach U p).Legal := by
  induction p with
  | nil => exact ⟨trivial,bot_le,bot_le,bot_le⟩
  | step p E J ih =>
    obtain ⟨l,e,k,b⟩ := h
    rw [attach,Legal,attach_blind,attach_data]
    exact ⟨ih l,sup_le_sup_right e _,k.trans le_sup_left,b⟩

theorem attach_fits (U W : S) (p : Panel 𝕜 V) :
    Fits W (attach U p) ↔ Fits W p ∧ U ≤ W := by
  induction p with
  | nil => simp [attach,Fits,blind]
  | step p E J ih =>
    rw [attach,Fits,ih,attach_blind,Fits]
    exact ⟨fun ⟨⟨f,u⟩,e⟩ => ⟨⟨f,le_sup_left.trans e⟩,u⟩,
      fun ⟨⟨f,e⟩,u⟩ => ⟨⟨f,u⟩,sup_le e (u.trans le_sup_left)⟩⟩

noncomputable def extra (U : S) : Panel 𝕜 V → ℕ
  | .nil => 0
  | .step p E J => extra U p + (load U (E ⊔ J) - load U E)

def Pass (v : V) : Panel 𝕜 V → Prop
  | .nil => True
  | .step p E J => Pass v p ∧ (v ∈ E ⊔ J → v ∈ E)

variable [FiniteDimensional 𝕜 V]
theorem batch_delta (E J U : S) :
    load (E ⊔ U) J + load U E = load E J + load U (E ⊔ J) := by
  have a := E.finrank_sup_add_finrank_inf_eq J
  have b := U.finrank_sup_add_finrank_inf_eq E
  have c := U.finrank_sup_add_finrank_inf_eq (E ⊔ J)
  have d := (E ⊔ U : S).finrank_sup_add_finrank_inf_eq J
  rw [← sup_assoc,sup_comm U E] at c
  rw [sup_comm U E] at b
  unfold load
  omega

theorem batch_cost (U : S) {p : Panel 𝕜 V} (h : p.Legal) :
    (attach U p).cost = p.cost + extra U p := by
  induction p with
  | nil => simp [cost,attach,blind,extra]
  | step p E J ih =>
    obtain ⟨l,_,a,b⟩ := h
    have n := Submodule.finrank_mono (le_inf a b)
    have t := Submodule.finrank_mono (inf_le_inf_left U (le_sup_left : E ≤ E ⊔ J))
    have d := batch_delta E J U
    rw [attach,cost,ih l,attach_blind,cost,extra]
    unfold load at *
    omega

theorem batch_iff (U : S) {p : Panel 𝕜 V} (h : p.Legal) (k : ℕ) :
    (∃ W : S, Fits W p ∧ U ≤ W ∧ load W p.blind ≤ k) ↔ p.cost + extra U p ≤ k := by
  rw [← batch_cost U h,← feasible_iff (attach_legal U h),attach_blind]
  simp only [attach_fits,and_assoc]

theorem line_safe (v : V) (E J : S) :
    load (Submodule.span 𝕜 {v}) (E ⊔ J) ≤ load (Submodule.span 𝕜 {v}) E ↔
      (v ∈ E ⊔ J → v ∈ E) := by
  let U := Submodule.span 𝕜 {v}
  have i : U ⊓ E ≤ U ⊓ (E ⊔ J) := inf_le_inf_left _ le_sup_left
  constructor
  · intro t hv
    have a := Submodule.eq_of_le_of_finrank_le i t
    have b : v ∈ U ⊓ (E ⊔ J) := ⟨Submodule.subset_span (Set.mem_singleton _),hv⟩
    rw [← a] at b
    exact b.2
  · intro test
    apply Submodule.finrank_mono
    refine le_inf inf_le_left ?_
    rintro w ⟨hw,hj⟩
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp hw
    by_cases e : c = 0
    · simp [e]
    have m := (E ⊔ J : S).smul_mem c⁻¹ hj
    rw [inv_smul_smul₀ e] at m
    exact E.smul_mem _ (test m)

theorem zero_extra (v : V) (p : Panel 𝕜 V) :
    extra (Submodule.span 𝕜 {v}) p = 0 ↔ Pass v p := by
  induction p with
  | nil => exact iff_of_true rfl trivial
  | step p E J ih =>
    rw [extra,Pass,Nat.add_eq_zero_iff,Nat.sub_eq_zero_iff_le,ih,line_safe]

theorem saturated {p : Panel 𝕜 V} (h : p.Legal) (v : V) :
    p.Possible p.cost v ↔ Pass v p := by
  have r : ∀ n : ℕ, n = 0 ↔ p.cost + n ≤ p.cost := fun n => by omega
  rw [← zero_extra,r,← batch_iff _ h]
  unfold Possible
  simp only [Submodule.span_singleton_le_iff_mem]
  exact exists_congr fun _ => and_congr_right fun _ => and_comm

theorem slack {p : Panel 𝕜 V} (h : p.Legal) {k : ℕ} (s : p.cost < k) (v : V) :
    p.Possible k v := by
  obtain ⟨W,f,_,a⟩ := attain h
  let U := Submodule.span 𝕜 {v}
  have b : finrank 𝕜 U ≤ 1 := by
    by_cases n : v = 0
    · unfold U; rw [Submodule.span_singleton_eq_bot.mpr n,finrank_bot]; exact Nat.zero_le _
    exact (finrank_span_singleton n).le
  have r := batch_delta W p.blind U
  have d : load U (W ⊔ p.blind) ≤ finrank 𝕜 U := Submodule.finrank_mono inf_le_left
  refine ⟨W ⊔ U,fits_mono le_sup_left f,?_,?_⟩
  · omega
  · exact (le_sup_right : U ≤ W ⊔ U) (Submodule.subset_span (Set.mem_singleton _))

theorem possible_iff {p : Panel 𝕜 V} (h : p.Legal) (k : ℕ) (v : V) :
    p.Possible k v ↔ p.cost < k ∨ (p.cost = k ∧ Pass v p) := by
  constructor
  · intro m
    have l := (cost_lower h m.choose_spec.1).trans m.choose_spec.2.1
    rcases l.lt_or_eq with t|rfl
    · exact Or.inl t
    · exact Or.inr ⟨rfl,(saturated h v).mp m⟩
  · rintro (t|⟨rfl,a⟩)
    · exact slack h t v
    · exact (saturated h v).mpr a
end Panel
end StateInfo
