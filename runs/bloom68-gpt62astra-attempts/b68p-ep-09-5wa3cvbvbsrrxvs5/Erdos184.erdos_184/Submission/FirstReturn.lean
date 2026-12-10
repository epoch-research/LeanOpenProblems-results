import Submission.TurnCycles

/-! ## Finding one cut
Inside a nonempty invariant set of edges choose a shortest positive segment
of the continuation permutation returning to its starting *physical vertex*.
Its interior has no repeated physical vertex and its length is at least three.
Only its closing transition may differ from the current routing.
-/
namespace SortedTurn
open SimpleGraph Finset
open scoped Classical
noncomputable section

variable {V : Type*} {G : SimpleGraph V}

/-- `S` is a union of current directed closed trails. -/
def Stable (R : Routing G) (S : Finset G.edgeSet) : Prop := ∀ e, R.succ e ∈ S ↔ e ∈ S

structure Segment (R : Routing G) (S : Finset G.edgeSet) where
  extra : ℕ
  q : Fin (extra+3) → G.edgeSet
  inside : ∀ j, q j ∈ S
  simple : Function.Injective fun j ↦ (R.arc (q j)).fst
  arrive : ∀ j, (R.arc (q j)).snd = (R.arc (q (j+1))).fst
  follow : ∀ j, j ≠ Fin.last (extra+2) → R.succ (q j) = q (j+1)

namespace Segment
variable {R : Routing G} {S : Finset G.edgeSet} (P : Segment R S)

theorem injective : Function.Injective P.q := fun _ _ he ↦ P.simple (congrArg (fun e ↦ (R.arc e).fst) he)

def cycle : Cycle G where
  extra := P.extra
  vertex := ⟨_, P.simple⟩
  step j := by
    change G.Adj (R.arc (P.q j)).fst (R.arc (P.q (j+1))).fst
    rw [← P.arrive]; exact (R.arc _).adj

@[simp] theorem cycle_edgeAt (j : Fin (P.extra+3)) : P.cycle.edgeAt j = P.q j := by
  apply Subtype.ext
  change s((R.arc (P.q j)).fst, (R.arc (P.q (j+1))).fst) = _
  rw [← P.arrive]; exact R.edge_eq _

theorem edges_eq : P.cycle.edges = univ.image P.q := by
  unfold Cycle.edges
  exact congrArg (fun f ↦ univ.image f) (funext P.cycle_edgeAt)

theorem subset : P.cycle.edges ⊆ S := by
  rw [P.edges_eq]; exact image_subset_iff.mpr fun j _ ↦ P.inside j

end Segment

private theorem no_two_return (R : Routing G) (e : G.edgeSet) :
    (R.arc (R.succ (R.succ e))).fst ≠ (R.arc e).fst := by
  intro h
  have hback : (R.arc (R.succ e)).snd = (R.arc e).fst := (R.joins _).trans h
  have he : R.succ e = e := by
    apply Subtype.ext
    rw [← R.edge_eq, ← R.edge_eq e]
    change s((R.arc (R.succ e)).fst, (R.arc (R.succ e)).snd) = _
    rw [← R.joins e, hback]; exact Sym2.eq_swap
  exact (R.arc e).snd_ne_fst (by simpa only [he] using R.joins e)

/-- Shortest return among *all* possible starting edges in `S`. -/
theorem exists_segment [Fintype V] (R : Routing G) {S : Finset G.edgeSet}
    (hs : S.Nonempty) (stable : Stable R S) : Nonempty (Segment R S) := by
  classical
  let f := R.succ
  let v (e) := (R.arc e).fst
  have closed (j : ℕ) (e : G.edgeSet) (he : e ∈ S) : (f ^ j) e ∈ S := by
    induction j with
    | zero => simpa using he
    | succ j ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact (stable _).mpr ih
  let returns (k : ℕ) := 0 < k ∧ ∃ e ∈ S, v ((f ^ k) e) = v e
  have hex : ∃ k, returns k := by
    obtain ⟨e,he⟩ := hs
    exact ⟨orderOf f, orderOf_pos _, e, he, by simp⟩
  let k := Nat.find hex
  obtain ⟨hk,e,he,hend⟩ : returns k := Nat.find_spec hex
  have h3 : 3 ≤ k := by
    by_contra! h
    rcases (show k = 1 ∨ k = 2 by omega) with h1 | h2
    · rw [h1, pow_one] at hend
      exact (R.arc e).snd_ne_fst ((R.joins e).trans hend)
    · rw [h2, pow_two, Equiv.Perm.mul_apply] at hend
      exact no_two_return R e hend
  have hinj {a b : ℕ} (ha : a < b) (hb : b < k) : v ((f^a) e) ≠ v ((f^b) e) := by
    intro hv
    apply Nat.find_min hex (show b-a < k by omega)
    refine ⟨by omega, (f^a) e, closed _ _ he, ?_⟩
    rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel ha.le]; exact hv.symm
  obtain ⟨m,hm⟩ : ∃ m, k = m+3 := ⟨k-3, by omega⟩
  let q (j : Fin (m+3)) := (f ^ j.val) e
  have follows (j : Fin (m+3)) (hj : j ≠ Fin.last (m+2)) : f (q j) = q (j+1) := by
    change f ((f ^ j.val) e) = (f ^ (j+1).val) e
    rw [Fin.val_add_one, if_neg hj, pow_succ', Equiv.Perm.mul_apply]
  refine ⟨⟨m,q,(fun _ ↦ closed _ _ he), ?_, ?_, follows⟩⟩
  · intro i j hij
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact (hinj h (by rw [hm]; exact j.isLt) hij).elim
    · exact Fin.ext h
    · exact (hinj h (by rw [hm]; exact i.isLt) hij.symm).elim
  · intro j
    by_cases hj : j = Fin.last (m+2)
    · subst j; rw [Fin.last_add_one, R.joins]
      change v (f ((f ^ (m+2)) e)) = v ((f^0) e)
      rw [← Equiv.Perm.mul_apply, ← pow_succ', pow_zero, Equiv.Perm.one_apply]
      exact hm ▸ hend
    · rw [R.joins, follows j hj]

end
end SortedTurn
