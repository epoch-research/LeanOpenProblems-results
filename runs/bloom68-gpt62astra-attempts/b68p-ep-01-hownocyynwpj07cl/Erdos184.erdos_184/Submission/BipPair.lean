import Submission.Base

/-! Two systems of pairs have a common two-coloring, alternating on every pair. -/
namespace EG184.BipProof
open Finset

structure Pairing {α : Type*} (T : Finset α) (p : α → α) : Prop where
  mem : ∀ x ∈ T, p x ∈ T
  inv : ∀ x ∈ T, p (p x) = x
  ne : ∀ x ∈ T, p x ≠ x

set_option maxHeartbeats 800000 in
/-- Remove a `p`-pair and splice the two `q`-pairs across the gap. -/
theorem alternating {α : Type*} (T : Finset α) (p q : α → α)
    (hp : Pairing T p) (hq : Pairing T q) :
    ∃ c : α → Prop, ∀ x ∈ T, (c (p x) ↔ ¬c x) ∧ (c (q x) ↔ ¬c x) := by
  classical
  by_cases hT : T.Nonempty
  · obtain ⟨a, ha⟩ := hT
    let b := p a
    have hb : b ∈ T := hp.mem _ ha
    have hba : b ≠ a := hp.ne _ ha
    have hpb : p b = a := hp.inv _ ha
    have hpa : p a = b := rfl
    let U := (T.erase a).erase b
    have hU (x) : x ∈ U ↔ x ≠ b ∧ x ≠ a ∧ x ∈ T := by simp [U]
    let r (x) := if x = q a then q b else if x = q b then q a else q x
    have hqa := hq.inv _ ha
    have hqb := hq.inv _ hb
    have hqn : q a ≠ q b := by grind only
    have hpU : Pairing U p := by
      refine ⟨?_,fun x hx => hp.inv x ((hU x).1 hx).2.2,fun x hx => hp.ne x ((hU x).1 hx).2.2⟩
      intro x hx
      obtain ⟨hn₁, hn₂, hx⟩ := (hU x).1 hx
      have := hp.inv x hx
      exact (hU _).2 ⟨by grind only, by grind only, hp.mem x hx⟩
    have hrU : Pairing U r := by
      refine ⟨?_,?_,?_⟩ <;> intro x hx <;> obtain ⟨hn₁,hn₂,hx⟩ := (hU x).1 hx
      · apply (hU _).2
        have := hq.inv x hx
        have := hq.ne a ha
        have := hq.ne b hb
        have := hq.mem a ha
        have := hq.mem b hb
        have := hq.mem x hx
        unfold r; grind only
      · have := hq.inv x hx
        unfold r; grind only
      · have := hq.ne x hx
        unfold r; grind only
    obtain ⟨c,hc⟩ := alternating U p r hpU hrU
    let A := if q a = b then True else ¬c (q a)
    let c' x := if x = a then A else if x = b then ¬A else c x
    have hale : c' a ↔ A := by simp [c']
    have hble : c' b ↔ ¬A := by simp [c',hba]
    have hother x (hx : x ∈ U) : c' x ↔ c x := by
      obtain ⟨hb,ha,_⟩ := (hU x).1 hx
      simp [c',ha,hb]
    have hqa' : c' (q a) ↔ ¬c' a := by
      have := hq.ne a ha
      dsimp [c', A]; grind only
    have hqb' : c' (q b) ↔ ¬c' b := by
      by_cases h : q a = b
      · have : q b = a := by grind only
        rw [this, hale, hble]; simp
      · have hu : q a ∈ U := (hU _).2 ⟨h,hq.ne a ha,hq.mem a ha⟩
        have hv : q b ∈ U := (hU _).2 ⟨hq.ne b hb, by grind only, hq.mem b hb⟩
        have := (hc _ hu).2
        simp only [r, if_pos rfl] at this
        rw [hother _ hv,hble]; simp [A,h,this]
    refine ⟨c',fun x hx => ?_⟩
    by_cases h₁ : x = a
    · subst x; exact ⟨by grind only, hqa'⟩
    by_cases h₂ : x = b
    · subst x; exact ⟨by grind only, hqb'⟩
    have hu := (hU x).2 ⟨h₂,h₁,hx⟩
    refine ⟨by rw [hother _ (hpU.mem _ hu), hother _ hu]; exact (hc _ hu).1, ?_⟩
    by_cases h₃ : q x = a
    · have := hq.inv _ hx; grind only
    by_cases h₄ : q x = b
    · have := hq.inv _ hx; grind only
    rw [hother _ ((hU _).2 ⟨h₄,h₃,hq.mem _ hx⟩), hother _ hu]
    have he : r x = q x := by
      have hx₁ : x ≠ q a := fun e => h₃ ((congrArg q e).trans hqa)
      have hx₂ : x ≠ q b := fun e => h₄ ((congrArg q e).trans hqb)
      simp [r,hx₁,hx₂]
    simpa only [he] using (hc _ hu).2
  · exact ⟨fun _ => False,fun x hx => (hT ⟨x,hx⟩).elim⟩
termination_by T.card
decreasing_by
  classical
  have := card_erase_lt_of_mem ha
  exact lt_of_le_of_lt (card_le_card (erase_subset ..)) this

end EG184.BipProof
