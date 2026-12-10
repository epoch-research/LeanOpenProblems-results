import Submission.OnlinePairing.Cycles
import Submission.RainbowCliquePartition

/-! # Free all pairs of a large unmatched clique at bounded cost -/

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

namespace OnlinePairing

open SimpleGraph ColoredLift RainbowCliquePartition
open scoped Classical

variable {A W I : Type*}

lemma MatchingOn.finset_sup (s : Finset I) (P : I → SimpleGraph A) (U : I → Finset A)
    (hm : ∀ i ∈ s, MatchingOn (P i) (U i))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (U i) (U j)) :
    MatchingOn (s.sup P) (s.biUnion U) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (MatchingOn.empty (A := A))
  | @insert i s hi ih =>
    have hs := ih (fun j hj => hm j (Finset.mem_insert_of_mem hj))
      (fun j hj k hk hjk => hd j (Finset.mem_insert_of_mem hj)
        k (Finset.mem_insert_of_mem hk) hjk)
    have hd' : Disjoint (U i) (s.biUnion U) := by
      rw [Finset.disjoint_biUnion_right]
      intro j hj
      exact hd i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
        (by intro hij; exact hi (hij ▸ hj))
    simpa only [Finset.sup_insert, Finset.biUnion_insert] using
      (hm i (Finset.mem_insert_self _ _)).sup hs hd'

lemma graph_finset_sup (s : Finset I) (K : I → SimpleGraph A) (c : Sym2 A → W) :
    graph (s.sup K) c = s.sup (fun i => graph (K i) c) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [Finset.sup_insert, ih]

/-- Properness on an actual clique is properness of its complete edge coloring. -/
lemma proper_on_clique {H : SimpleGraph A} {c : Sym2 A → W}
    (hp : Proper H c) (T : Finset A) (hc : H.IsClique (T : Set A)) :
    RainbowHamilton.Proper (fun e : Sym2 T => c (Sym2.map Subtype.val e)) := by
  intro v a b hav hbv hcol
  have ha : H.Adj v.val a.val := hc v.property a.property
    (fun h => hav (Subtype.ext h.symm))
  have hb : H.Adj v.val b.val := hc v.property b.property
    (fun h => hbv (Subtype.ext h.symm))
  have he := hp ha hb (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _) hcol
  apply Subtype.ext
  exact (Sym2.mkEmbedding v.val).injective he

/-- Assemble any finite family of even rainbow cycles with disjoint supports. -/
theorem rainbow_family_frees_matching [Fintype A] [Fintype W] [Fintype I]
    (H : SimpleGraph A) (c : Sym2 A → W) (hp : Proper H c)
    (T : Finset A) (hc : H.IsClique (T : Set A))
    (C : I → EvenRainbowCycle (fun e : Sym2 T => c (Sym2.map Subtype.val e)))
    (hdisj : Pairwise (fun i j => Disjoint (C i).support (C j).support))
    (hcover : Finset.univ.biUnion (fun i => (C i).support) = Finset.univ) :
    ∃ K P : SimpleGraph A, K ≤ H ∧ P ≤ K ∧ MatchingOn P T ∧
      Paid (graph K c) (Fintype.card I) := by
  classical
  let f : T ↪ A := Function.Embedding.subtype (fun a => a ∈ T)
  let q (i : I) : Fin (C i).length ↪ A :=
    (C i).vertex.trans f
  let U (i : I) : Finset A := (C i).support.map f
  have hU (i : I) :
      Finset.univ.map (q i) = U i := by
    simp [q, U, EvenRainbowCycle.support, Finset.map_map]
  have hUdisj : Pairwise (fun i j => Disjoint (U i) (U j)) := by
    intro i j hij
    exact (Finset.disjoint_map f).mpr (hdisj hij)
  have hUcover : Finset.univ.biUnion U = T := by
    ext a
    constructor
    · intro ha
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp ha
      obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hi
      exact v.property
    · intro ha
      have hv : (⟨a, ha⟩ : T) ∈ Finset.univ.biUnion (fun i => (C i).support) := by
        rw [hcover]
        exact Finset.mem_univ _
      obtain ⟨i, hi, hv⟩ := Finset.mem_biUnion.mp hv
      exact Finset.mem_biUnion.mpr ⟨i, hi,
        Finset.mem_map.mpr ⟨⟨a, ha⟩, hv, rfl⟩⟩
  have hex (i : I) :
      ∃ K P : SimpleGraph A, K ≤ H ∧ P ≤ K ∧ MatchingOn P (U i) ∧
        (∀ ⦃a b⦄, K.Adj a b → a ∈ U i) ∧ Paid (graph K c) 1 := by
    have ha (j : Fin (C i).length) : H.Adj (q i j) (q i (finRotate (C i).length j)) := by
      apply hc ((C i).vertex j).property ((C i).vertex _).property
      exact fun h => (C i).vertex_ne_next j (Subtype.ext h)
    have hr : Function.Injective (fun j => c s(q i j, q i (finRotate (C i).length j))) :=
      (C i).rainbow
    simpa only [hU] using rainbow_cycle_frees_matching H c (q i)
      (by have := (C i).length_ge_four; omega) (C i).even_length ha hr
  choose K P hKH hPK hPM hKU hPaid using hex
  let Kall := Finset.univ.sup K
  let Pall := Finset.univ.sup P
  have hKall : Kall ≤ H := Finset.sup_le (fun i _ => hKH i)
  have hPKall : Pall ≤ Kall := Finset.sup_le (fun i hi =>
    (hPK i).trans (Finset.le_sup hi))
  have hKdisj : Pairwise (fun i j => Disjoint (K i) (K j)) := by
    intro i j hij
    apply SimpleGraph.disjoint_left.mpr
    intro a b ha hb
    exact Finset.disjoint_left.mp (hUdisj hij) (hKU i ha) (hKU j hb)
  refine ⟨Kall, Pall, hKall, hPKall, ?_, ?_⟩
  · rw [← hUcover]
    exact MatchingOn.finset_sup _ P U (fun i _ => hPM i)
      (fun i _ j _ hij => hUdisj hij)
  · dsimp [Kall]
    rw [graph_finset_sup]
    have hd (i) (_ : i ∈ (Finset.univ : Finset (I)))
        (j) (_ : j ∈ (Finset.univ : Finset (I))) (hij : i ≠ j) :
        Disjoint (graph (K i) c) (graph (K j) c) :=
      ColoredLift.graph_disjoint hp (hKH i) (hKH j) (hKdisj hij)
    simpa using Paid.finset_sup Finset.univ (fun i => graph (K i) c) (fun _ => 1)
      (fun i _ => hPaid i) hd


/-- Large even cliques have a bounded-cost exact deletion that frees a
perfect matching of the entire clique. Colors shared by different emitted
cycles are harmless: properness makes their incidence lifts edge-disjoint. -/
theorem clique_frees_matching [Fintype A] [Fintype W]
    (H : SimpleGraph A) (c : Sym2 A → W) (hp : Proper H c)
    (T : Finset A) (hc : H.IsClique (T : Set A)) (he : Even T.card)
    (hn : threshold ≤ T.card) :
    ∃ K P : SimpleGraph A, K ≤ H ∧ P ≤ K ∧ MatchingOn P T ∧
      Paid (graph K c) RainbowPartitionSampling.partCount := by
  classical
  obtain ⟨C, hdisj, hcover⟩ := exists_rainbow_partition
    (fun e : Sym2 T => c (Sym2.map Subtype.val e))
    (proper_on_clique hp T hc) (by simpa using he) (by simpa using hn)
  simpa only [Fintype.card_fin] using
    rainbow_family_frees_matching H c hp T hc C hdisj (by
      simp only [Finset.ext_iff, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true] at hcover ⊢
      exact hcover)

end OnlinePairing
