import Submission.WordDefs

namespace ESCount

private theorem perm_card {α : Type*} (l : List α) (hl : l.Nodup) :
    Nat.card {t : List α // t.Perm l} = l.length.factorial := by
  classical
  calc
    _ = l.permutations.toFinset.card :=
      Nat.subtype_card _ fun t => by simp only [List.mem_toFinset, List.mem_permutations]
    _ = l.permutations.length := List.toFinset_card_of_nodup (List.nodup_permutations l hl)
    _ = _ := List.length_permutations l

private theorem word_card (n : ℕ) : Nat.card (Word n) = n.factorial := by
  simpa only [List.length_finRange] using perm_card _ (List.nodup_finRange n)

theorem word_card_pos (n : ℕ) : 0 < Nat.card (Word n) := by
  rw [word_card]
  exact Nat.factorial_pos n

theorem words_finite (n : ℕ) : Finite (Word n) :=
  Nat.finite_of_card_ne_zero (word_card_pos n).ne'

/-- The possible tails after fixing the first symbol `x`. -/
private abbrev Tails {n : ℕ} (x : Fin n) :=
  {t : List (Fin n) // t.Perm ((List.finRange n).erase x)}

private theorem cons_perm_iff {n : ℕ} (x : Fin n) (t : List (Fin n)) :
    (x :: t).Perm (List.finRange n) ↔ t.Perm ((List.finRange n).erase x) := by
  have h := List.perm_cons_erase (List.mem_finRange x)
  exact ⟨fun p => (List.perm_cons x).mp (p.trans h), fun p => (p.cons x).trans h.symm⟩

private theorem tails_card {n : ℕ} (x : Fin n) : Nat.card (Tails x) = (n - 1).factorial := by
  simpa only [List.length_erase_of_mem (List.mem_finRange x), List.length_finRange] using
    perm_card _ ((List.nodup_finRange n).erase x)

/-- Prepend the source of a dart to the tail and mark its target. -/
private def markedEquiv {n : ℕ} (G : SimpleGraph (Fin n)) :
    (Σ d : G.Dart, Tails d.fst) ≃ Marked G where
  toFun
    | ⟨d, t⟩ => ⟨(⟨d.fst :: t.val, (cons_perm_iff _ _).mpr t.property⟩, d.snd),
                 ⟨d.fst, t.val, rfl, d.adj⟩⟩
  invFun
    | ⟨(⟨[], _⟩, _), h⟩ => False.elim (by simp at h)
    | ⟨(⟨x :: t, hw⟩, f), h⟩ => ⟨⟨(x, f), by simpa using h⟩, ⟨t, (cons_perm_iff _ _).mp hw⟩⟩
  left_inv := by rintro ⟨⟨⟨x, f⟩, ha⟩, ⟨t, ht⟩⟩; rfl
  right_inv := by
    rintro ⟨⟨⟨l, hw⟩, f⟩, h⟩
    cases l with
    | nil => simp at h
    | cons x t => rfl

theorem marked_count {n : ℕ} (hn : 0 < n) (G : SimpleGraph (Fin n)) :
    n * Nat.card (Marked G) = (2 * G.edgeSet.ncard) * Nat.card (Word n) := by
  classical
  have (d : G.Dart) : Finite (Tails d.fst) :=
    Nat.finite_of_card_ne_zero (by rw [tails_card]; exact Nat.factorial_ne_zero _)
  rw [Nat.card_congr (markedEquiv G).symm, Nat.card_sigma, word_card, ← Nat.mul_factorial_pred hn.ne']
  simp only [tails_card, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    G.dart_card_eq_twice_card_edges, G.edgeFinset_card, Set.fintypeCard_eq_ncard]
  ac_rfl

end ESCount
