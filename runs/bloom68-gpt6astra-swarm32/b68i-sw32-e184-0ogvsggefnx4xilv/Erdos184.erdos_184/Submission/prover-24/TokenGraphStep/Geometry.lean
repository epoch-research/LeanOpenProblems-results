import Submission.TokenGraphStep.Basic
import Submission.KeyedAuxiliary25

/-!
# Concrete clearing geometry for short original-path tokens

An occupied candidate rectangle in the current key-injective store yields an
actual auxiliary cycle. Its selected tokens have disjoint interiors avoiding
all cycle terminals. The clean-cycle lift therefore gives a genuine connected,
2-regular original subgraph with exactly the selected resource union, and one
of its auxiliary edges frees an admissible candidate key.

Only the current label frequencies are bounded. No global separation of
terminal and interior roles, finite token type, or clearing oracle is assumed.
-/

namespace TokenGraphStep

variable {V T : Type*} {G : SimpleGraph V} {l : ℕ}

open scoped Classical in
/-- A fully occupied large rectangle clears at least `M` currently stored path
tokens as one genuine original cycle and frees a distinct-endpoint `A`--`B` key.
The labels and resources are the actual interiors and edges of `D`'s paths. -/
theorem exists_clearing_batch [Fintype V] [DecidableEq V] [DecidableEq T]
    (D : TokenPath.PathData G T l) (hl2 : 2 ≤ l) (hl4 : l ≤ 4)
    (stored : Finset T) (hkey : Set.InjOn D.key (stored : Set T))
    (A B : Finset V) (M : ℕ) (hM : 3 ≤ M)
    (hA : 64 * M ≤ A.card) (hB : 64 * M ≤ B.card)
    (hfreq : ∀ v, (stored.filter (fun t => v ∈ D.labels t)).card ≤ M)
    (hoccupied : ∀ a ∈ A, ∀ b ∈ B, a ≠ b → s(a, b) ∈ stored.image D.key) :
    ClearingBatch D stored A B M := by
  classical
  have hl : 0 < l := by omega
  have hloop : ∀ t ∈ stored, ¬ (D.key t).IsDiag := by
    intro t _
    simpa only [TokenPath.PathData.key, Sym2.mk_isDiag_iff] using D.endpoints_ne hl t
  have hsize : ∀ t ∈ stored, (D.labels t).card ≤ 3 := by
    intro t _
    rw [D.labels_card]
    omega
  obtain ⟨n, hn, q, hq, ha, hAB, K, _hK, hqK, hcard, hpair, havoid, _hfresh, htinj⟩ :=
    KeyedAuxiliary25.exists_clearing_batch stored D.key D.labels hkey hloop A B
      hM hA hB (fun a ha b hb hab => Finset.mem_image.mp (hoccupied a ha b hb hab))
      (fun t _ => D.labels_nonempty hl2 t) hsize (fun v => by
        convert hfreq v using 1
        congr 1
        ext x
        simp only [Finset.mem_filter])
  let t : Fin n → T := KeyedAuxiliary25.cycleToken stored D.key q ha
  let batch : Finset T := KeyedAuxiliary25.batch stored D.key (KeyedAuxiliary25.cycleKeys q)
  have hbatch : batch = Finset.univ.image t := by
    convert KeyedAuxiliary25.batch_cycleKeys_eq stored D.key hkey q ha using 1
    ext x
    simp only [Finset.mem_image, t]
  have ht : ∀ j, t j ∈ batch := by
    intro j
    rw [hbatch]
    exact Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have htkey : ∀ j, D.key (t j) = s(q j, q (finRotate n j)) :=
    KeyedAuxiliary25.key_cycleToken stored D.key q ha
  have hdisj : Pairwise (fun j k => Disjoint (D.labels (t j)) (D.labels (t k))) := by
    intro j k hjk
    exact hpair (ht j) (ht k) (fun h => hjk (htinj h))
  have havoid' : ∀ j k, q k ∉ D.labels (t j) := by
    intro j k hv
    exact Finset.disjoint_left.mp (havoid (t j) (ht j)) hv (hqK k)
  have hgood : TokenPath.GoodBatch D batch := by
    rw [hbatch]
    exact (TokenPath.goodBatch_of_clean_cycle D (hM.trans hn) hl hq t
      htkey hdisj havoid').1
  have hbatchcard : batch.card = n := hcard
  refine ⟨batch, KeyedAuxiliary25.batch_subset stored D.key _,
    Finset.card_pos.mp (by omega), hgood, by omega, ?_⟩
  let j : Fin n := ⟨0, by omega⟩
  rcases hAB j with h | h
  · exact ⟨q j, h.1, q (finRotate n j), h.2, (ha j).ne, t j, ht j, htkey j⟩
  · exact ⟨q (finRotate n j), h.2, q j, h.1, (ha j).ne.symm,
      t j, ht j, (htkey j).trans Sym2.eq_swap⟩

end TokenGraphStep
