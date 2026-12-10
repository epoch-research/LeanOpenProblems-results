import Submission.Short184Strands
import Submission.JourneySeal184Words

/-! # Closing two disjoint strands of one ordered type

Travel along the first strand, through the destination-core connection, and
back along the reversed second strand. The source-core connection closes
this simple word. Interior vertices of the first connection cannot lie on
any strand (wrong label) or on the other connection (disjoint cores).
-/

namespace EG184.Routing.ShortPaths

variable {I V : Type*}

private theorem reverse_edges (p : List V) : wordEdges p.reverse = wordEdges p := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    cases p with
    | nil => rfl
    | cons b t =>
      calc
        wordEdges (a :: b :: t).reverse = wordEdges (t.reverse ++ [b,a]) := by
          simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
        _ = wordEdges (b :: t).reverse + wordEdges [b,a] := by
          simpa only [List.reverse_cons] using JourneySeal.wordEdges_cut t.reverse b [a]
        _ = wordEdges (b :: t) + {s(b,a)} := by rw [ih]; rfl
        _ = wordEdges (a :: b :: t) := by rw [Sym2.eq_swap (a := b), add_comm, Multiset.singleton_add]; rfl

private theorem local_middle {C : I → Finset V} {lab : V → Label} {c : Col} {i : I}
    {x y : V} {d : List V} (h : Local C lab c i x y d) (hne : x ≠ y) :
    ∃ m : List V, d = x :: (m ++ [y]) ∧ m.Nodup ∧ ∀ z ∈ m, lab z = (c,true) ∧ z ∈ C i := by
  obtain ⟨t,rfl⟩ := List.head?_eq_some_iff.mp h.1.2.1
  rcases t.eq_nil_or_concat' with rfl | ⟨m,b,rfl⟩
  · exact (hne (Option.some.inj h.1.2.2)).elim
  have he : b = y := Option.some.inj ((List.getLast?_concat (l := x :: m) (a := b)).symm.trans h.1.2.2)
  subst b
  obtain ⟨hx,ht⟩ := List.nodup_cons.mp h.1.1
  refine ⟨m,rfl,ht.of_append_left,?_⟩
  intro z hz
  have hm := List.mem_append_left [y] hz
  have hd := List.mem_cons_of_mem x hm
  exact ⟨h.2.2 z hd (fun e ↦ hx (e ▸ hm))
    (fun e ↦ List.disjoint_of_nodup_append ht hz (by simp [e])), h.2.1 z hd⟩

/-- Word-level assembly, independent of the representation of the two requests. -/
theorem close_pair {C : I → Finset V} {lab : V → Label} {p q : Strand I V}
    (hp : p.Valid C lab) (hq : q.Valid C lab) (hc : q.col = p.col)
    (hd : Disjoint (C p.src) (C p.dst)) (sep : List.Disjoint p.word q.word)
    {u d : List V} (hu : Local C lab p.col p.src q.a p.a u)
    (hdst : Local C lab p.col p.dst p.b q.b d) :
    ∃ D : Multiset (List V), wordSum D = (p.raw + q.raw) + (wordEdges u + wordEdges d) ∧
      (∀ w ∈ D, good w) ∧ D.card ≤ 2 := by
  have nb : p.b ≠ q.b := fun e ↦ sep p.right_mem (e ▸ q.right_mem)
  obtain ⟨m, hm, hmn, hmc⟩ := local_middle hdst nb
  let whole := (p.word ++ m) ++ q.word.reverse
  have qavoid {z : V} (hz : z ∈ q.word) : lab z ≠ (p.col,true) := hc ▸ hq.nonroute hz
  have hwhole : path whole := by
    refine ⟨List.nodup_append'.mpr ⟨List.nodup_append'.mpr ⟨hp.nodup,hmn,?_⟩,
      List.nodup_reverse.mpr hq.nodup,?_⟩, ?_⟩
    · intro z hz hmz; exact hp.nonroute hz (hmc z hmz).1
    · intro z hz hqz
      rcases List.mem_append.mp hz with hpz | hmz
      · exact sep hpz (List.mem_reverse.mp hqz)
      · exact qavoid (List.mem_reverse.mp hqz) (hmc z hmz).1
    · have := hp.path.2
      simp only [whole, List.length_append]; omega
  have hh : whole.head? = some p.a := by simp [whole, List.head?_append]
  have hl : whole.getLast? = some q.a := by
    dsimp only [whole]
    rw [List.getLast?_append_of_ne_nil _ (List.reverse_ne_nil_iff.mpr (by simp [Strand.word]))]
    simp
  have hedges : wordEdges whole = p.raw + wordEdges d + q.raw := by
    dsimp only [whole]
    rw [JourneySeal.wordEdges_connect p.last (List.head?_reverse.trans q.last), reverse_edges, hm]
  obtain ⟨D,hD,hg,hn⟩ := JourneySeal.close_words hwhole hu.1.1 (hu.1.2.1.trans hl.symm)
    (hu.1.2.2.trans hh.symm) (by
      intro z hz hw
      by_cases ha : z = q.a
      · exact Or.inl ((congrArg some ha).trans hu.1.2.1.symm)
      by_cases hb : z = p.a
      · exact Or.inr ((congrArg some hb).trans hu.1.2.2.symm)
      have hcol := hu.2.2 z hz ha hb
      rcases List.mem_append.mp hw with h | h
      · rcases List.mem_append.mp h with h | h
        · exact (hp.nonroute h hcol).elim
        · exact (Finset.disjoint_left.mp hd (hu.2.1 z hz) (hmc z h).2).elim
      · exact (qavoid (List.mem_reverse.mp h) hcol).elim)
  refine ⟨D, ?_, hg, hn⟩
  rw [hD, hedges]; ac_rfl

end EG184.Routing.ShortPaths
