import Submission.E571.Interfaces

/-! A common tuple in a dense finite rectangle. Constants are reciprocal densities. -/

namespace E571.Heavy
open Finset

lemma pick_avg {α : Type*} {s : Finset α} (hn : s.Nonempty) (f : α → ℕ) {b d c : ℕ}
    (hd : 0 < d) (hs : s.card ≤ d) (h : d*b ≤ c * ∑ x ∈ s, f x) :
    ∃ x ∈ s, b ≤ c*f x := by
  obtain ⟨x,hx,hm⟩ := s.exists_max_image f hn
  refine ⟨x,hx,Nat.le_of_mul_le_mul_left (h.trans ?_) hd⟩
  have he := sum_le_sum hm
  simp only [sum_const, nsmul_eq_mul] at he
  calc c * (∑ a ∈ s, f a) ≤ c*(d*f x) := Nat.mul_le_mul_left _ (he.trans (Nat.mul_le_mul_right _ hs))
       _ = _ := by ring

open scoped Classical in
/-- Dependent selection without binomial coefficients. Prune thin columns, then add
one unused row at a time, keeping a fixed fraction of the surviving columns. -/
theorem common_tuple {α β : Type*} (U : Finset α) (W : Finset β) (R : α → β → Prop)
    (c D N M : ℕ) (hd : 0 < D) (hn : 0 < N) (hu : U.card ≤ D) (hw : W.card ≤ N)
    (hD : 4*c*M ≤ D) (hp : D*N ≤ c * ∑ z ∈ W, (U.filter (R · z)).card) :
    ∃ X : Finset α, ∃ Y : Finset β, X ⊆ U ∧ Y ⊆ W ∧ X.card = M ∧
      N ≤ (2*c*(4*c)^M)*Y.card ∧ ∀ x ∈ X, ∀ z ∈ Y, R x z := by
  classical
  let col := fun z => (U.filter (R · z)).card
  let good := fun z => D ≤ (2*c)*col z
  let Q := W.filter good
  have hQ : N ≤ (2*c)*Q.card := by
    have hs : ∀ z ∈ W, (2*c)*col z ≤ D + (if good z then (2*c)*D else 0) := by
      intro z _
      split_ifs with h
      · exact (Nat.mul_le_mul_left (2*c) ((card_filter_le _ _).trans hu)).trans (Nat.le_add_left _ _)
      · dsimp [good] at h; omega
    have he := sum_le_sum hs
    rw [← mul_sum, sum_add_distrib, ← sum_filter] at he
    simp only [sum_const, nsmul_eq_mul] at he
    apply Nat.le_of_mul_le_mul_left (c := D) _ hd
    change D*N ≤ c * ∑ z ∈ W, col z at hp
    change (2*c)*(∑ z ∈ W, col z) ≤ W.card*D + Q.card*((2*c)*D) at he
    nlinarith [Nat.mul_le_mul_right D hw]
  suffices aux : ∀ t ≤ M, ∃ X : Finset α, ∃ Y : Finset β, X ⊆ U ∧ Y ⊆ Q ∧ X.card = t ∧
      N ≤ (2*c*(4*c)^t)*Y.card ∧ ∀ x ∈ X, ∀ z ∈ Y, R x z by
    obtain ⟨X,Y,hx,hy,hm,hN,hr⟩ := aux M le_rfl
    exact ⟨X,Y,hx,hy.trans (filter_subset _ _),hm,hN,hr⟩
  intro t
  induction t with
  | zero => intro _; exact ⟨∅,Q,empty_subset _,Subset.rfl,by simp,by simpa using hQ,by simp⟩
  | succ t ih =>
    intro ht
    obtain ⟨X,Y,hx,hy,hxt,hN,hr⟩ := ih (by omega)
    let A := U \ X
    have hrow (z : β) (hz : z ∈ Y) : D ≤ (4*c)*(A.filter (R · z)).card := by
      have hg := (mem_filter.mp (hy hz)).2
      change D ≤ 2*c*col z at hg
      have hsub : U.filter (R · z) \ X ⊆ A.filter (R · z) := by
        intro x hh; simpa [A, and_assoc, and_left_comm, and_comm] using hh
      have hcol : col z ≤ (A.filter (R · z)).card + X.card :=
        card_le_card_sdiff_add_card.trans (Nat.add_le_add_right (card_le_card hsub) _)
      have hXM : X.card ≤ M := by omega
      nlinarith [Nat.mul_le_mul_left (2*c) hcol, Nat.mul_le_mul_left (4*c) hXM]
    let f := fun x => (Y.filter (R x)).card
    have hsum : D*Y.card ≤ (4*c)* ∑ x ∈ A, f x := by
      rw [show (∑ x ∈ A, f x) = ∑ z ∈ Y, (A.filter (R · z)).card from
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R, mul_sum]
      simpa [mul_comm] using sum_le_sum hrow
    have hY : 0 < Y.card := by by_contra! h; rw [show Y.card = 0 by omega, mul_zero] at hN; omega
    have hA : A.Nonempty := by
      by_contra hh
      rw [not_nonempty_iff_eq_empty.mp hh, sum_empty, mul_zero] at hsum
      exact (Nat.mul_pos hd hY).not_ge hsum
    obtain ⟨x,hxa,hnew⟩ := pick_avg hA f hd ((card_le_card sdiff_subset).trans hu) hsum
    refine ⟨insert x X, Y.filter (R x), insert_subset (mem_sdiff.mp hxa).1 hx,
      (filter_subset _ _).trans hy, by simp [(mem_sdiff.mp hxa).2, hxt], ?_, ?_⟩
    · calc N ≤ (2*c*(4*c)^t) * Y.card := hN
           _ ≤ (2*c*(4*c)^t) * ((4*c)*f x) := Nat.mul_le_mul_left _ hnew
           _ = _ := by rw [pow_succ]; dsimp [f]; ring
    · intro u hu z hz
      rcases mem_insert.mp hu with rfl|hu
      · exact (mem_filter.mp hz).2
      · exact hr u hu z (mem_filter.mp hz).1

end E571.Heavy
