import Submission.Core

/-! Counting permutation words and the records for the initial oriented edge. -/

namespace Erdos548.Counting

private abbrev Arrangements {α : Type*} (l : List α) := {w : List α // w.Perm l}

private def arrangementsEquiv {α : Type*} [DecidableEq α] (l : List α) :
    Arrangements l ≃ ↥l.permutations.toFinset :=
  Equiv.subtypeEquivRight fun _ => (List.mem_toFinset.trans List.mem_permutations).symm

private theorem finite_arrangements {α : Type*} [DecidableEq α] (l : List α) :
    Finite (Arrangements l) :=
  Finite.of_equiv _ (arrangementsEquiv l).symm

private theorem card_arrangements {α : Type*} [DecidableEq α] {l : List α} (hl : l.Nodup) :
    Nat.card (Arrangements l) = l.length.factorial := by
  rw [Nat.card_congr (arrangementsEquiv l), Nat.card_eq_fintype_card, Fintype.card_coe,
    List.toFinset_card_of_nodup (List.nodup_permutations l hl), List.length_permutations]

instance finite_word (n : ℕ) : Finite (Word n) := finite_arrangements (List.finRange n)

theorem card_word (n : ℕ) : Nat.card (Word n) = n.factorial := by
  simpa only [List.length_finRange] using card_arrangements (List.nodup_finRange n)

variable {n : ℕ}

/-- For a dart `x → y`, the word on the labels other than `x` uses `y` as a delimiter. -/
private abbrev BaseCode (G : SimpleGraph (Fin n)) :=
  (d : G.Dart) × Arrangements ((List.finRange n).erase d.fst)

private def baseCode {P : Shape 0} {G : SimpleGraph (Fin n)} (r : Record P G) : BaseCode G := by
  refine ⟨⟨(r.mark 0, r.mark 1), r.initEdge⟩, ⟨r.a ++ r.mark 1 :: r.b, ?_⟩⟩
  have hc : (r.mark 0 :: r.mark 1 :: (r.a ++ r.b)).Perm (List.finRange n) := by
    simpa [List.ofFn_succ] using r.covers
  exact List.perm_middle.trans (List.cons_perm_iff_perm_erase.mp hc).2

/-- Split any word for a dart at its second endpoint to realize it by a base record. -/
private theorem baseCode_surjective (P : Shape 0) (G : SimpleGraph (Fin n)) :
    Function.Surjective (baseCode (P := P) (G := G)) := by
  rintro ⟨d, w, hw⟩
  have hy : d.snd ∈ w := hw.mem_iff.mpr
    ((List.mem_erase_of_ne d.snd_ne_fst).mpr (List.mem_finRange _))
  obtain ⟨a, b, rfl⟩ := List.append_of_mem hy
  have hc : (d.fst :: d.snd :: (a ++ b)).Perm (List.finRange n) :=
    List.cons_perm_iff_perm_erase.mpr ⟨List.mem_finRange _, List.perm_middle.symm.trans hw⟩
  let r : Record P G := {
    mark := ![d.fst, d.snd]
    gap := Fin.elim0
    a := a
    b := b
    initEdge := d.adj
    childEdge i := i.elim0
    avoid i := i.elim0
    covers := by simpa [List.ofFn_succ] using hc }
  exact ⟨r, rfl⟩

/-- Each oriented edge contributes at least `(n-1)!` initial records. -/
theorem base_lower {n : ℕ} (hn : 2 ≤ n) (P : Shape 0) (G : SimpleGraph (Fin n))
    [Finite (Record P G)] :
    2 * G.edgeSet.ncard * (n - 1).factorial ≤ Nat.card (Record P G) := by
  classical
  -- There are `k` unused labels, or `k + 1` labels if the delimiter is included.
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  let (d : G.Dart) : Finite (Arrangements ((List.finRange (k + 2)).erase d.fst)) :=
    finite_arrangements _
  have hcard (d : G.Dart) : Nat.card (Arrangements ((List.finRange (k + 2)).erase d.fst)) =
      (k + 1).factorial := by
    simp [card_arrangements ((List.nodup_finRange (k + 2)).erase d.fst)]
  have hdart : Fintype.card G.Dart = 2 * G.edgeSet.ncard := by
    rw [G.dart_card_eq_twice_card_edges, ← G.coe_edgeFinset, Set.ncard_coe_finset]
  calc
    2 * G.edgeSet.ncard * (k + 1).factorial = Nat.card (BaseCode G) := by
      rw [BaseCode, Nat.card_sigma]
      simp only [hcard, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id, hdart]
    _ ≤ Nat.card (Record P G) := Nat.card_le_card_of_surjective _ (baseCode_surjective P G)

end Erdos548.Counting
