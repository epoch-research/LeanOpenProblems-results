import Submission.Proof.SingleWeakPhysical
import Submission.Proof.WeakMarkedRemoval

/-! The auxiliary graph uses a WHOLE-neighborhood selected physical middle at
each point. Its center pools and the same-middle/center caps are actual sets,
not fields of an abstract marked-subdivision oracle. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
open Finset WeakSector
open scoped Classical
namespace SingleWeak
attribute [local instance 2000] graphDecidable
variable {V : Type*} [Fintype V]

/-- Roles 0,1,2,3 are P,R0,Q,S0 respectively. -/
noncomputable def centers (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4)
    (B : V → V) (p A : V) : Finset V :=
  (rootPool G K C H p A (B p)).filter fun b =>
    role p = 0 ∧ role b = 1 ∧ role A = 2 ∧ role (B p) = 3

lemma mem_centers (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4)
    (B : V → V) (p A b : V) :
    b ∈ centers G K C H role B p A ↔
      Cell G K C H p A b (B p) ∧
      role p = 0 ∧ role b = 1 ∧ role A = 2 ∧ role (B p) = 3 := by
  simp [centers]

lemma centers_card (G K : SimpleGraph V) (hKG : K ≤ G) (C H : ℕ) (role : V → Fin 4)
    (B : V → V) (p A : V) : (centers G K C H role B p A).card ≤ C-1 :=
  (card_le_card (filter_subset _ _)).trans (rootPool_card G K hKG C H p A (B p))

noncomputable def gamma (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4)
    (B : V → V) : SimpleGraph V where
  Adj p A := (centers G K C H role B p A).Nonempty ∨ (centers G K C H role B A p).Nonempty
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    intro p h
    rcases h with ⟨b,hb⟩ | ⟨b,hb⟩ <;>
      obtain ⟨_,hp,_,hA,_⟩ := (mem_centers G K C H role B _ _ _).1 hb <;> omega⟩

lemma gamma_le (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) (B : V → V) :
    gamma G K C H role B ≤ K := by
  intro x y h
  rcases h with ⟨b,hb⟩ | ⟨b,hb⟩
  · exact ((mem_centers G K C H role B _ _ _).1 hb).1.2.2.1
  · exact ((mem_centers G K C H role B _ _ _).1 hb).1.2.2.1.symm

lemma gamma_bipartite (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) (B : V → V) :
    (gamma G K C H role B).IsBipartiteWith {v | role v = 0} {v | role v = 2} := by
  constructor
  · rw [Set.disjoint_left]
    intro v hv hw
    change role v = 0 at hv
    change role v = 2 at hw
    omega
  · intro x y h
    rcases h with ⟨b,hb⟩ | ⟨b,hb⟩
    · have hi := (mem_centers G K C H role B _ _ _).1 hb
      exact Or.inl ⟨hi.2.1,hi.2.2.2.1⟩
    · have hi := (mem_centers G K C H role B _ _ _).1 hb
      exact Or.inr ⟨hi.2.2.2.1,hi.2.1⟩

lemma gamma_at_Q (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4) (B : V → V)
    {p A : V} (hA : role A = 2) :
    (gamma G K C H role B).Adj p A ↔ (centers G K C H role B p A).Nonempty := by
  constructor
  · rintro (h | ⟨b,hb⟩)
    · exact h
    · have hi := (mem_centers G K C H role B _ _ _).1 hb
      have : role A = 0 := hi.2.1
      omega
  · exact Or.inl

/-- The same physical middle occupies at most C Gamma-incidences at each
outer port, because the ACTUAL port--middle diagonal is thin. -/
theorem gamma_same_middle_cap (G K : SimpleGraph V) (hKG : K ≤ G) (C H : ℕ)
    (role : V → Fin 4) (B : V → V) (A z : V) (hA : role A = 2) :
    (((gamma G K C H role B).neighborFinset A).filter fun p => B p = z).card ≤ C := by
  let F := ((gamma G K C H role B).neighborFinset A).filter fun p => B p = z
  have info {p : V} (hp : p ∈ F) :
      G.Adj A p ∧ G.Adj z p ∧ codeg G A z ≤ C := by
    obtain ⟨hpN,hB⟩ := mem_filter.1 hp
    obtain ⟨b,hb⟩ := (gamma_at_Q G K C H role B hA).1
      (((gamma G K C H role B).mem_neighborFinset _ _).1 hpN).symm
    have hi := ((mem_centers G K C H role B _ _ _).1 hb).1
    refine ⟨(hKG hi.2.2.1).symm,?_,?_⟩
    · rw [← hB]; exact (hKG hi.2.2.2.1).symm
    · rw [← hB]; exact hi.2.2.2.2.2.2.2
  by_cases he : F.Nonempty
  · obtain ⟨p,hp⟩ := he
    exact (card_le_card (show F ⊆ G.neighborFinset A ∩ G.neighborFinset z from by
      intro q hq
      exact mem_inter.2 ⟨by simpa using (info hq).1,by simpa using (info hq).2.1⟩)).trans (info hp).2.2
  · change F.card ≤ C
    rw [not_nonempty_iff_eq_empty.1 he]; simp

/-- At a fixed anchor, a previously used center excludes at most C ports.
This uses thinness of anchor--center, never thinness of two outer ports. -/
theorem center_port_cap (G K : SimpleGraph V) (hKG : K ≤ G) (C H : ℕ)
    (role : V → Fin 4) (B : V → V) (p b : V) :
    (univ.filter fun A => b ∈ centers G K C H role B p A).card ≤ H := by
  let F := univ.filter fun A => b ∈ centers G K C H role B p A
  have info {A : V} (hA : A ∈ F) :
      G.Adj p A ∧ G.Adj b A ∧ codeg G p b ≤ H := by
    have hi := ((mem_centers G K C H role B _ _ _).1 (mem_filter.1 hA).2).1
    exact ⟨hKG hi.2.2.1,hKG hi.2.2.2.2.1,hi.2.2.2.2.2.2.1⟩
  by_cases he : F.Nonempty
  · obtain ⟨A,hA⟩ := he
    exact (card_le_card (show F ⊆ G.neighborFinset p ∩ G.neighborFinset b from by
      intro q hq
      exact mem_inter.2 ⟨by simpa using (info hq).1,by simpa using (info hq).2.1⟩)).trans (info hA).2.2
  · change F.card ≤ H
    rw [not_nonempty_iff_eq_empty.1 he]; simp

/-- Every contributing center forces one whole-neighborhood middle event.
The physical cap is justified by the very same retained square. -/
theorem center_middle_event (G K : SimpleGraph V) (C H : ℕ) (role : V → Fin 4)
    (B : V → V) {p A b : V} (h : b ∈ centers G K C H role B p A) :
    codeg G p b ≤ H ∧ B p ∈ K.neighborFinset p ∩ K.neighborFinset b := by
  have hi := ((mem_centers G K C H role B _ _ _).1 h).1
  exact ⟨hi.2.2.2.2.2.2.1,mem_inter.2 ⟨by simpa using hi.2.2.2.1,
    by simpa using hi.2.2.2.2.2.1⟩⟩

end SingleWeak
