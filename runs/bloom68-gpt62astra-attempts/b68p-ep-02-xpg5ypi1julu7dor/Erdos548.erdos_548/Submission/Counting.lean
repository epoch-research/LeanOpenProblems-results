import Submission.BaseCount
import Submission.Extension
import Submission.Failure
import Submission.Reading
import Submission.TreeShape

/-!
# Counting records along the growth of a tree

Each oriented starting edge gives `(n-1)!` records. On attaching a leaf we
split the first free list at the first neighbour of its parent. The successful
records inject into records for the larger tree. The failed records inject
into permutations of the host: reroot the current tree at the waiting parent,
place each avoidance list before the child that terminates it, and finish with
the untested tail. Thus each attachment loses at most `n!` records, not `n!`
per partial copy. A tree on `s+2` vertices needs just `s` attachments.
-/

namespace Erdos548.Counting

private theorem count_bound {n s : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (P : Shape s) [Finite (Record P G)] :
    2 * G.edgeSet.ncard * (n-1).factorial ≤ s * n.factorial + Nat.card (Record P G) := by
  induction s with
  | zero => simpa using base_lower hn P G
  | succ s ih =>
    obtain ⟨e⟩ := extension_embedding P G
    obtain ⟨r⟩ := reading_exists (prev P) (lastPar P)
    obtain ⟨f⟩ := failure_embedding (prev P) G (lastPar P) r
    let : Finite (Failed (prev P) G (lastPar P)) := Finite.of_injective f f.injective
    let : Finite (Record (prev P) G) := Finite.of_injective e e.injective
    have hf := Nat.card_le_card_of_injective f f.injective
    rw [card_word] at hf
    have he := Nat.card_le_card_of_injective e e.injective
    rw [Nat.card_sum] at he
    have hi := ih (prev P)
    rw [Nat.succ_mul s n.factorial]
    omega

private theorem has_record {n s : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (hd : s * n < 2 * G.edgeSet.ncard) (P : Shape s) : Nonempty (Record P G) := by
  by_contra h
  let : IsEmpty (Record P G) := ⟨fun r => h ⟨r⟩⟩
  have hle := count_bound hn G P
  rw [Nat.card_of_isEmpty, Nat.add_zero] at hle
  have heq : n.factorial = n * (n-1).factorial := by
    cases n with
    | zero => omega
    | succ m => simpa using Nat.factorial_succ m
  rw [heq, ← Nat.mul_assoc] at hle
  exact (Nat.mul_lt_mul_of_pos_right hd (Nat.factorial_pos _)).not_ge hle

/-- A strict excess over `(k-1)n/2` gives an injective copy, with `k=s+1`. -/
theorem contains_of_count {n s : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (hd : s * n < 2 * G.edgeSet.ncard) (T : SimpleGraph (Fin (s+2))) (hT : T.IsTree) :
    T.IsContained G := by
  obtain ⟨P, e, hedge⟩ := exists_shape T hT
  obtain ⟨r⟩ := has_record hn G hd P
  have hnodup := r.covers.nodup_iff.mpr (List.nodup_finRange n)
  have hinj : Function.Injective r.mark :=
    List.nodup_ofFn.mp hnodup.of_append_left.of_append_left.of_append_left
  exact ⟨⟨⟨r.mark ∘ e, fun h => r.map_link (hedge h)⟩, hinj.comp e.injective⟩⟩

end Erdos548.Counting
