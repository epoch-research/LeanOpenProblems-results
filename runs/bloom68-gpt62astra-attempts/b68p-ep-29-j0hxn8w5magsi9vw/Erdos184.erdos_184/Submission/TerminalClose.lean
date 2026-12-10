import Submission.TerminalPayload

/-! # Close a payload partition through its missing pool

The pool walk may be a point. Joining vertex lists supplies the base access;
the closing edge supplies the tip access. Unused reservations are paid singly. -/

namespace EG184.Terminal
open Finset SimpleGraph Routing

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {U : Bool → Finset V}
    {j : Bool} {E : Finset (Sym2 V)} {q L l b : ℕ} {a : Slot V → V}

/-- Sufficient integer budgets for reservations and simultaneous routing. Both
pools use the same bounds; the two families route in disjoint domains. -/
structure Budget (n q L l b : ℕ) : Prop where
  reserve : 8*n < (q - (8+l))*l
  cap_pos : 0 < b
  degree : 2*b + l ≤ q/10
  saturated : 2*n*L/b ≤ q/10

namespace Payload
variable (P : Payload U j E)

/-- A routing in the actual host, with one group per path index. -/
theorem route (pool : Pools.IsPool G (U j) q L) (A : Reserved G U l (eligible U) a)
    (h : Budget (Fintype.card V) q L l b) :
    ∃ w : Routes G (P.requests a), IsRouting (fun _ => U j) (P.requests a) L b l w := by
  apply Routing.exists_routing (T := 2*Fintype.card V) (g := 1) (A := 0) pool.route
    (fun i => ⟨(A.anchor (P.port (true,i))).1, (A.anchor (P.port (false,i))).1⟩) h.cap_pos
    (by simpa using P.number) (P.terminal_bound A) _ (fun _ => le_rfl) h.degree
  · simpa using h.saturated
  · intro i
    classical
    have he : groupMembers (P.requests a) i = {i} := by
      ext k
      simp only [groupMembers, mem_filter, mem_univ, true_and, mem_singleton]
      rfl
    simp [he]

private def access (a : Slot V → V) (i : Fin P.k) : Multiset (Sym2 V) :=
  {s((P.path i).base,(P.requests a i).src)} + {s((P.path i).tip,(P.requests a i).dst)}

/-- The four terms in the ledger form one circuit, including when both
anchors agree. There are at least two payload vertices and one pool vertex. -/
private theorem good_close (i : Fin P.k) (w : G.Walk (P.requests a i).src (P.requests a i).dst)
    (hw : w.IsPath) (hin : ∀ x ∈ w.support, x ∈ U j) :
    GoodPiece ((P.path i).edges + P.access a i + (w.edges : Multiset (Sym2 V))) := by
  let c := (P.path i).join (Strand.ofWalk w)
  have hs : c.vertices.Nodup := by
    rw [show c.vertices = (P.path i).vertices ++ w.support by simp [c], List.nodup_append']
    exact ⟨P.simple i, hw.support_nodup, fun x hx hy => P.outside i x hx (hin x hy)⟩
  have hl : 3 ≤ c.vertices.length := by
    simp only [c, Strand.vertices_join, Strand.vertices_ofWalk, List.length_append, Walk.length_support]
    have := P.length i; omega
  have eq : c.circuit = (P.path i).edges + P.access a i + (w.edges : Multiset (Sym2 V)) := by
    simp only [c, Strand.circuit, Strand.base_join, Strand.tip_join, Strand.edges_join, Strand.base_ofWalk,
      Strand.tip_ofWalk, Strand.edges_ofWalk, access, ← Multiset.singleton_add]
    rw [Sym2.eq_swap (a := (P.requests a i).dst) (b := (P.path i).tip)]
    ac_rfl
  exact eq ▸ GoodPiece.of_circuit hs hl

end Payload

omit [Fintype V] in
theorem disjoint_sym2 {X Y : Finset V} (h : Disjoint X Y) : Disjoint X.sym2 Y.sym2 := by
  apply Finset.disjoint_left.mpr
  intro e hx hy
  induction e using Sym2.inductionOn with | _ x y =>
    exact Finset.disjoint_left.mp h (mk_mem_sym2_iff.mp hx).1 (mk_mem_sym2_iff.mp hy).1

private theorem val_union {α : Type*} [DecidableEq α] {S T : Finset α} (h : Disjoint S T) :
    (S ∪ T).val = S.val + T.val := by rw [← disjUnion_eq_union S T h]; rfl

open scoped Classical in
/-- Close the assigned payload `E`, paying *all* reservations for this pool
(used in cycles or unused as singletons). `I` consists just of the pool edges
committed by this routing, not all the induced edges. -/
theorem close_payload (hd : Disjoint (U false) (U true)) (pool : Pools.IsPool G (U j) q L)
    (A : Reserved G U l (eligible U) a) (h : Budget (Fintype.card V) q L l b)
    (hs : E ⊆ (U j)ᶜ.sym2) (he : E ⊆ G.edgeFinset) (hdER : Disjoint E (reservedEdges U a j)) :
    ∃ I : Finset (Sym2 V), I ⊆ G.edgeFinset ∧ I ⊆ (U j).sym2 ∧
      Packs (E ∪ reservedEdges U a j ∪ I) (6 * Fintype.card V) := by
  classical
  obtain ⟨P⟩ := exists_payload hs (fun _ hm => G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (he hm)))
  obtain ⟨w, sol⟩ := P.route pool A h
  let I := (usedGraph univ w).edgeFinset
  have hI : I ⊆ (U j).sym2 := by
    intro e hm
    induction e using Sym2.inductionOn with | _ x y =>
      have hxy : (usedGraph univ w).Adj x y := mem_edgeFinset.mp hm
      exact mk_mem_sym2_iff.mpr ⟨sol.supported (fun _ => Subset.rfl) hxy,
        sol.supported (fun _ => Subset.rfl) hxy.symm⟩
  let R := reservedEdges U a j
  have hdI : Disjoint (E ∪ R) I := disjoint_union_left.mpr
    ⟨(disjoint_sym2 disjoint_compl_left).mono hs hI, (A.external hd j j).mono_right hI⟩
  let used := ∑ i, P.access a i
  have hu : used ≤ R.val := P.access_bound A
  let off := R.val - used
  have ledger : off + used = R.val := tsub_add_cancel_of_le hu
  let singles := (off.map fun e => ({e} : Multiset (Sym2 V))).toList
  let closed := List.ofFn fun i => (P.path i).edges + P.access a i + ((w i).edges : Multiset _)
  refine ⟨I, edgeFinset_mono (usedGraph_le ..), hI, singles ++ closed, ?_, ?_, ?_⟩
  · intro M hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨e, hmem, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toList.mp hm)
      have hr : e ∈ R := Multiset.mem_of_le (Multiset.sub_le_self ..) hmem
      exact GoodPiece.singleton (G.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp (A.real j hr)))
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hm
      exact P.good_close i (w i) (sol.simple i) (sol.inside i)
  · rw [List.sum_append, val_union hdI, val_union hdER]
    simp only [singles, Multiset.sum_toList, Multiset.sum_map_singleton, closed, List.sum_ofFn, sum_add_distrib,
      P.ledger, I, sol.used_edges, edgeSum]
    change off + (E.val + used + _) = E.val + R.val + _
    rw [← ledger]; ac_rfl
  · have hoff : off.card ≤ R.card := Multiset.card_le_card (Multiset.sub_le_self ..)
    have hR := card_reservedEdges U a j
    change R.card ≤ _ at hR
    have hk := P.number
    simp only [List.length_append, singles, Multiset.length_toList, Multiset.card_map, closed, List.length_ofFn]
    omega

end EG184.Terminal
