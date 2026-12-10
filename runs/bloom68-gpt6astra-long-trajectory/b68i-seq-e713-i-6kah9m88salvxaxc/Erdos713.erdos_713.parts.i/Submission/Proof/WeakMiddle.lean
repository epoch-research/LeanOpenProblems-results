import Submission.Proof.WeakGamma
import Submission.Proof.WeakProbability

/-! Independent WHOLE-neighborhood middle choices, including every original
vertex. Isolates use a harmless deterministic coordinate. Center-collision
bounds are unconditional, before any clique or chosen-port event is imposed. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
open Finset
open scoped Classical
namespace WeakSector
attribute [local instance 2000] graphDecidable
variable {V : Type*} [Fintype V]

noncomputable def neighborLaw (K : SimpleGraph V) (p : V) : FiniteLaw V :=
  if h : (K.neighborFinset p).Nonempty then FiniteLaw.uniform (K.neighborFinset p) h
  else FiniteLaw.point p

noncomputable def middleLaw (K : SimpleGraph V) : FiniteLaw (V → V) :=
  FiniteLaw.independent (neighborLaw K)

lemma middle_event_prob (K : SimpleGraph V) (p b : V)
    (hp : 0 < K.degree p) :
    (middleLaw K).prob (fun B => B p ∈ K.neighborFinset b) =
      (codeg K p b : ℝ) / K.degree p := by
  have hN : (K.neighborFinset p).Nonempty := by simpa only [← card_pos,K.card_neighborFinset_eq_degree] using hp
  rw [middleLaw,FiniteLaw.independent_one,neighborLaw,dif_pos hN,FiniteLaw.uniform_prob]
  simp only [filter_mem_eq_inter,codeg,K.card_neighborFinset_eq_degree]

lemma codeg_mono (G K : SimpleGraph V) (hKG : K ≤ G) (p b : V) : codeg K p b ≤ codeg G p b := by
  apply card_le_card
  intro x hx
  simp only [mem_inter,SimpleGraph.mem_neighborFinset] at hx ⊢
  exact ⟨hKG hx.1,hKG hx.2⟩

lemma middle_event_le (G K : SimpleGraph V) (hKG : K ≤ G) (C : ℕ) (p b : V)
    (hthin : codeg G p b ≤ C) {m : ℝ} (hm : 0 < m) (hp : m ≤ K.degree p) :
    (middleLaw K).prob (fun B => B p ∈ K.neighborFinset b) ≤ (C : ℝ)/m := by
  have hp0 : 0 < K.degree p := by exact_mod_cast hm.trans_le hp
  rw [middle_event_prob K p b hp0]
  have hc : (codeg K p b : ℝ) ≤ C := by exact_mod_cast (codeg_mono G K hKG p b).trans hthin
  exact div_le_div₀ (Nat.cast_nonneg _) hc hm hp

/-- Independent anchor events; no conditioning on Gamma or on a clique. -/
theorem two_middle_events_le (G K : SimpleGraph V) (hKG : K ≤ G) (C : ℕ) (p p' b : V)
    (hne : p ≠ p') (hthin : codeg G p b ≤ C) (hthin' : codeg G p' b ≤ C)
    {m : ℝ} (hm : 0 < m) (hp : m ≤ K.degree p) (hp' : m ≤ K.degree p') :
    (middleLaw K).prob (fun B => B p ∈ K.neighborFinset b ∧ B p' ∈ K.neighborFinset b) ≤
      ((C : ℝ)/m)^2 := by
  have he := FiniteLaw.independent_two (neighborLaw K) p p' hne
    (fun x => x ∈ K.neighborFinset b) (fun x => x ∈ K.neighborFinset b)
  have h1 := middle_event_le G K hKG C p b hthin hm hp
  have h2 := middle_event_le G K hKG C p' b hthin' hm hp'
  rw [middleLaw,FiniteLaw.independent_one] at h1 h2
  rw [middleLaw,he,pow_two]
  exact mul_le_mul h1 h2 ((neighborLaw K p').prob_nonneg _) (div_nonneg (Nat.cast_nonneg _) hm.le)

/-- The same-anchor private-center event costs only one middle event.
If p,b is not physically thin, the event is empty rather than silently capped. -/
theorem same_anchor_center_probability (G K : SimpleGraph V) (hKG : K ≤ G) (C : ℕ)
    (role : V → Fin 4) (p A A' b : V) {m : ℝ} (hm : 0 < m) (hp : m ≤ K.degree p) :
    (middleLaw K).prob (fun B => b ∈ centers G K C role B p A ∧ b ∈ centers G K C role B p A') ≤
      (C : ℝ)/m := by
  by_cases hc : codeg G p b ≤ C
  · apply le_trans ((middleLaw K).prob_mono (Q := fun B => B p ∈ K.neighborFinset b) ?_)
      (middle_event_le G K hKG C p b hc hm hp)
    intro B hB
    exact (mem_inter.1 (center_middle_event G K C role B hB.1).2).2
  · have hn (B : V → V) : ¬ (b ∈ centers G K C role B p A ∧ b ∈ centers G K C role B p A') := by
      intro h; exact hc (center_middle_event G K C role B h.1).1
    simp only [FiniteLaw.prob,FiniteLaw.expect,if_neg (hn _),mul_zero,sum_const_zero]
    exact div_nonneg (Nat.cast_nonneg _) hm.le

/-- Different-anchor center collisions cost TWO independent middle events.
All physical caps in this statement are discharged from actual center membership. -/
theorem different_anchor_center_probability (G K : SimpleGraph V) (hKG : K ≤ G) (C : ℕ)
    (role : V → Fin 4) (p p' A A' b : V) (hne : p ≠ p')
    {m : ℝ} (hm : 0 < m) (hp : m ≤ K.degree p) (hp' : m ≤ K.degree p') :
    (middleLaw K).prob (fun B => b ∈ centers G K C role B p A ∧ b ∈ centers G K C role B p' A') ≤
      ((C : ℝ)/m)^2 := by
  by_cases hc : codeg G p b ≤ C ∧ codeg G p' b ≤ C
  · apply le_trans ((middleLaw K).prob_mono
      (Q := fun B => B p ∈ K.neighborFinset b ∧ B p' ∈ K.neighborFinset b) ?_)
      (two_middle_events_le G K hKG C p p' b hne hc.1 hc.2 hm hp hp')
    intro B hB
    exact ⟨(mem_inter.1 (center_middle_event G K C role B hB.1).2).2,
      (mem_inter.1 (center_middle_event G K C role B hB.2).2).2⟩
  · have hn (B : V → V) : ¬ (b ∈ centers G K C role B p A ∧ b ∈ centers G K C role B p' A') := by
      intro h; exact hc ⟨(center_middle_event G K C role B h.1).1,
        (center_middle_event G K C role B h.2).1⟩
    simp only [FiniteLaw.prob,FiniteLaw.expect,if_neg (hn _),mul_zero,sum_const_zero]
    exact sq_nonneg _

end WeakSector
