import Submission.Reservoir

noncomputable section
open scoped Classical
open Finset

namespace Erdos571.HeavyRoute

variable {V U : Type} {G : SimpleGraph V} {i C B M : ℕ}

/-- Even after excluding `A`, a row of the richness relation keeps at least
`1 / (2*C)` of the original left side. Double count over candidate indices,
so no distinctness assumption on the ends `y` is needed. -/
private theorem chooseRow (R : Reservoir G i C B M) (hC : 0 < C)
    (A : Finset V) (hA : A.card ≤ B) (S : Finset U) (y : U → V)
    (hy : ∀ u ∈ S, y u ∈ R.Y) (q : ℕ) (hq : 2*C*q ≤ S.card) :
    ∃ x ∈ R.X \ A, q ≤ (S.filter fun u => R.Rich x (y u)).card := by
  let F := R.X \ A
  let r (u : U) (x : V) := R.Rich x (y u)
  have hXA : 2*C*A.card ≤ R.X.card :=
    (Nat.mul_le_mul_left (2*C) (show A.card ≤ B+1 by omega)).trans R.manyX
  have hF : F.Nonempty := by
    obtain ⟨x,hx,hxA⟩ := exists_mem_notMem_of_card_lt_card (s := A) (t := R.X) (by
      have h1 := Nat.mul_le_mul_right (B+1) (show 1 ≤ 2*C by omega)
      simp only [one_mul] at h1
      have := R.manyX
      omega)
    exact ⟨x, mem_sdiff.mpr ⟨hx,hxA⟩⟩
  have hrow (u) (hu : u ∈ S) : R.X.card ≤ 2*C*(F.bipartiteAbove r u).card := by
    have hsplit : (R.X.filter (r u)).card ≤ (F.bipartiteAbove r u).card + A.card := by
      have heq : R.X.filter (r u) \ A = F.bipartiteAbove r u := by
        ext x
        simp [F, bipartiteAbove, and_assoc, and_comm]
      rw [← heq]
      exact card_le_card_sdiff_add_card
    have hmul := Nat.mul_le_mul_left C hsplit
    have hrich : R.X.card ≤ C * (R.X.filter (r u)).card := R.richCount _ (hy u hu)
    nlinarith only [hXA, hmul, hrich]
  have hdbl : S.card * R.X.card ≤ 2*C * ∑ x ∈ F, (S.bipartiteBelow r x).card := by
    rw [← sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow r, Finset.mul_sum]
    simpa only [sum_const, nsmul_eq_mul, Nat.cast_id] using Finset.sum_le_sum hrow
  have hcancel : F.card * q ≤ ∑ x ∈ F, (S.bipartiteBelow r x).card := by
    apply Nat.le_of_mul_le_mul_left (hc := show 0 < 2*C by omega)
    calc
      2*C*(F.card*q) = 2*C*q*F.card := by ring
      _ ≤ S.card*R.X.card := Nat.mul_le_mul hq (card_le_card sdiff_subset)
      _ ≤ _ := hdbl
  exact Finset.exists_le_of_sum_le (f := fun _ => q) (g := fun x => (S.bipartiteBelow r x).card)
    hF (by simpa using hcancel)

/-- Consecutive averaging with row-specific tail endpoints. Each chosen `x`
remains reserved in later rows; all the rows are rich on the final set. -/
theorem selectRows (R : Reservoir G i C B M) (hC : 0 < C) (t n : ℕ)
    (A : Finset V) (S : Finset U) (y : Fin n → U → V)
    (hA : A.card + n ≤ B) (hS : t * (2*C+1)^n ≤ S.card)
    (hy : ∀ a u, u ∈ S → y a u ∈ R.Y) :
    ∃ x : Fin n ↪ V, ∃ K : Finset U, K ⊆ S ∧ t ≤ K.card ∧
      (∀ a, x a ∈ R.X ∧ x a ∉ A) ∧ ∀ a u, u ∈ K → R.Rich (x a) (y a u) := by
  induction n generalizing A S with
  | zero =>
    exact ⟨⟨Fin.elim0, fun a => a.elim0⟩, S, Subset.rfl, by simpa using hS,
      fun a => a.elim0, fun a => a.elim0⟩
  | succ n ih =>
    let q := t * (2*C+1)^n
    have hq : (2*C+1)*q ≤ S.card := by simpa [q, pow_succ, mul_assoc, mul_left_comm, mul_comm] using hS
    obtain ⟨v,hv,hn⟩ := chooseRow R hC A (by omega) S (y 0) (hy 0) q
      ((Nat.mul_le_mul_right q (Nat.le_succ _)).trans hq)
    let S' := S.filter fun u => R.Rich v (y 0 u)
    obtain ⟨x,K,hK,hcard,hx,hrich⟩ := ih (insert v A) S' (fun a => y a.succ)
      (by have := card_insert_le v A; omega) hn (fun a u hu => hy _ u (mem_filter.mp hu).1)
    have hvx : v ∉ Set.range x := by
      rintro ⟨a,ha⟩
      exact (hx a).2 (mem_insert.mpr (.inl ha))
    let x' : Fin (n+1) ↪ V := ⟨Fin.cons v x, Fin.cons_injective_iff.mpr ⟨hvx,x.injective⟩⟩
    refine ⟨x', K, hK.trans (filter_subset ..), hcard, ?_, ?_⟩
    · intro a
      refine Fin.cases (mem_sdiff.mp hv) (fun j => ?_) a
      exact ⟨(hx j).1, fun h => (hx j).2 (mem_insert_of_mem h)⟩
    · intro a
      refine Fin.cases (fun u hu => (mem_filter.mp (hK hu)).2) (fun j => ?_) a
      exact hrich j

end Erdos571.HeavyRoute
