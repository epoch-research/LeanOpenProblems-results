import Submission.PackBasic
import Submission.Routing

/-!
# Closing the exceptional bipartite payload

Partition the graph on the actual subtype `D ∪ X`, trim its path ends in `X`, and
close each surviving path by a fresh return inside `D`. `Payload.ledger` keeps the
trimmed singletons and the surviving paths with their exact edge multiplicities.
The return ledger is a subgraph of the supplied host; the host itself need not be
edge-disjoint from the payload.
-/

namespace EG184.Exceptional
open Finset SimpleGraph Routing

variable {V : Type*} {E G : SimpleGraph V} {D X : Finset V}

/-- Drop at most the first edge. A point need not have its tip in `D`, since
it will not be routed. The base is unchanged even in the one-edge case. -/
private theorem trim_tip (hE : E.IsBipartiteWith D X) (p : Strand V)
    (hs : p.vertices.Nodup) (he : ∀ e ∈ p.edges, e ∈ E.edgeSet) :
    ∃ (q : Strand V) (off : Multiset (Sym2 V)), q.vertices.Nodup ∧ q.base = p.base ∧
      (q.edges ≠ 0 → q.tip ∈ D) ∧ off.card ≤ 1 ∧ q.edges + off = p.edges := by
  cases p with
  | point x => exact ⟨.point x, 0, hs, rfl, by simp, by simp, by simp⟩
  | cons x p =>
    by_cases hx : x ∈ D
    · exact ⟨.cons x p, 0, hs, rfl, fun _ => hx, by simp, by simp⟩
    · have adj : E.Adj x p.tip := he _ (Multiset.mem_cons_self ..)
      have ht := ((hE.mem_of_adj adj).resolve_left (fun h => hx h.1)).2
      exact ⟨p, {s(x,p.tip)}, (List.nodup_cons.mp hs).2, rfl, fun _ => ht, by simp,
        by rw [add_comm, Multiset.singleton_add]; rfl⟩

/-- Trim one end, turn around, and trim the other. The offcuts are added, not
unioned; in particular the unique edge of a one-edge path is never paid twice. -/
private theorem trim (hE : E.IsBipartiteWith D X) (p : Strand V)
    (hs : p.vertices.Nodup) (he : ∀ e ∈ p.edges, e ∈ E.edgeSet) :
    ∃ (q : Strand V) (off : Multiset (Sym2 V)), q.vertices.Nodup ∧
      (q.edges ≠ 0 → q.tip ∈ D ∧ q.base ∈ D) ∧ off.card ≤ 2 ∧ q.edges + off = p.edges := by
  obtain ⟨t, a, hts, _, ht, ha, hta⟩ := trim_tip hE p hs he
  have hte : ∀ e ∈ t.rev.edges, e ∈ E.edgeSet := by
    rw [Strand.edges_rev]
    exact fun e hm => he e (hta ▸ Multiset.mem_add.mpr (Or.inl hm))
  obtain ⟨q, c, hqs, hbase, hq, hc, hqc⟩ := trim_tip hE t.rev (by simpa using hts) hte
  rw [Strand.edges_rev] at hqc
  rw [Strand.base_rev] at hbase
  refine ⟨q, c + a, hqs, fun hn => ⟨hq hn, hbase ▸ ht ?_⟩, by simp only [Multiset.card_add]; omega, ?_⟩
  · intro h0
    have hle : q.edges ≤ t.edges := hqc ▸ le_self_add
    exact hn (le_antisymm (h0 ▸ hle) zero_le)
  · rw [← add_assoc, hqc, hta]

open scoped Classical in
/-- In an alternating strand there is at most one excess `D` vertex, and
there cannot even be that excess when starting outside `D`. -/
private theorem alternates (hE : E.IsBipartiteWith D X) (p : Strand V)
    (hs : p.vertices.Nodup) (he : ∀ e ∈ p.edges, e ∈ E.edgeSet) :
    (p.vertices.toFinset ∩ D).card ≤ (p.vertices.toFinset ∩ X).card +
      (if p.tip ∈ D then 1 else 0) := by
  classical
  induction p with
  | point x => by_cases hx : x ∈ D <;> simp [hx]
  | cons x p ih =>
    obtain ⟨hnew, hs⟩ := List.nodup_cons.mp hs
    have adj : E.Adj x p.tip := he _ (Multiset.mem_cons_self ..)
    have h := ih hs (fun e hm => he e (Multiset.mem_cons_of_mem hm))
    rcases hE.mem_of_adj adj with ⟨hx, ht⟩ | ⟨hx, ht⟩
    · have hn : x ∉ X := Set.disjoint_left.mp hE.disjoint hx
      have hn' : p.tip ∉ D := Set.disjoint_right.mp hE.disjoint ht
      have hx' : x ∈ D := hx
      simp [hx', hn, hn', hnew] at h ⊢
      exact h
    · have hn : x ∉ D := Set.disjoint_right.mp hE.disjoint hx
      have hx' : x ∈ X := hx
      have ht' : p.tip ∈ D := ht
      simpa [hx', hn, ht', hnew] using h

private theorem sum_get {α β : Type*} (L : List α) (f : α → Multiset β) :
    (∑ i : Fin L.length, f (L.get i)) = (L : Multiset α).bind f := by
  rw [← List.sum_ofFn]
  change (List.ofFn (f ∘ L.get)).sum = _
  rw [← List.map_ofFn, List.ofFn_get]
  rfl

/-- Lift the weak Lovász partition without paying for ambient isolates. -/
private theorem partition_on [Fintype E.edgeSet] (S : Finset V) (hS : E.edgeFinset ⊆ S.sym2) :
    ∃ (m : ℕ) (p : Fin m → Strand V), m ≤ 2 * S.card ∧
      (∀ i, (p i).vertices.Nodup) ∧ (∑ i, (p i).edges) = E.edgeFinset.val := by
  classical
  let J := pieceGraph S E.edgeFinset
  obtain ⟨L, hL, hlen, -⟩ := exists_bounded_path_partition J
  let f : S → V := Subtype.val
  refine ⟨L.length, fun i => (L.get i).map f, by simpa using hlen, ?_, ?_⟩
  · intro i
    rw [Strand.vertices_map]
    exact List.Nodup.map Subtype.val_injective (hL.simple _ (L.get_mem i))
  · simp only [Strand.edges_map]
    rw [sum_get L (fun p => p.edges.map (Sym2.map f)), ← Multiset.map_bind, hL.partition]
    exact congrArg Finset.val (map_pieceGraph_edgeFinset hS
      (fun e he => E.not_isDiag_of_mem_edgeSet (mem_edgeFinset.mp he)))

/-- The paid single edges and the *positive* trimmed paths, before asking the
router anything. `ledger` rules out overlap both within and between these columns. -/
structure Payload (E : SimpleGraph V) (D X : Finset V) [Fintype E.edgeSet] where
  k : ℕ
  core : Fin k → Strand V
  offcuts : Multiset (Sym2 V)
  ledger : (∑ i, (core i).edges) + offcuts = E.edgeFinset.val
  simple : ∀ i, (core i).vertices.Nodup
  positive : ∀ i, (core i).edges ≠ 0
  ends : ∀ i, (core i).tip ∈ D ∧ (core i).base ∈ D
  number_le : k ≤ 2 * (D.card + X.card)
  offcuts_le : offcuts.card ≤ 4 * (D.card + X.card)

/-- Apply the checked weak Lovász partition on `D ∪ X` and discard zero-edge
cores. In particular the request type will be empty when the payload is empty. -/
theorem exists_payload [Fintype E.edgeSet] (hE : E.IsBipartiteWith D X) :
    Nonempty (Payload E D X) := by
  classical
  have hS : E.edgeFinset ⊆ (D ∪ X).sym2 := by
    intro e he
    induction e using Sym2.inductionOn with | _ x y =>
    have h := hE.mem_of_adj (mem_edgeFinset.mp he : E.Adj x y)
    apply mem_sym2_iff.mpr
    intro z hz
    rcases Sym2.mem_iff.mp hz with rfl | rfl <;> apply mem_union.mpr <;> tauto
  obtain ⟨m, p, hm, hs, hsum⟩ := partition_on (D ∪ X) hS
  have hdis : Disjoint D X := Finset.disjoint_left.mpr (Set.disjoint_left.mp hE.disjoint)
  rw [card_union_of_disjoint hdis] at hm
  have he (i : Fin m) (e) (he : e ∈ (p i).edges) : e ∈ E.edgeSet := by
    apply mem_edgeFinset.mp
    change e ∈ E.edgeFinset.val
    rw [← hsum]
    exact Multiset.mem_sum.mpr ⟨i, mem_univ _, he⟩
  choose c a hcs hends ha hc using fun i => trim hE (p i) (hs i) (he i)
  let Active := {i : Fin m // (c i).edges ≠ 0}
  let f := (Fintype.equivFin Active).symm
  refine ⟨⟨Fintype.card Active, fun j => c (f j).val, ∑ i, a i, ?_, fun j => hcs _,
    fun j => (f j).property, fun j => hends _ (f j).property, ?_, ?_⟩⟩
  · rw [f.sum_comp (fun j : Active => (c j.val).edges)]
    have h := Fintype.sum_subtype_add_sum_subtype (fun i => (c i).edges ≠ 0) (fun i => (c i).edges)
    have hz : (∑ i : {i : Fin m // ¬(c i).edges ≠ 0}, (c i.val).edges) = 0 :=
      sum_eq_zero fun i _ => not_not.mp i.property
    rw [hz, add_zero] at h
    rw [h, ← sum_add_distrib, ← hsum]
    exact sum_congr rfl fun i _ => hc i
  · have h := Fintype.card_subtype_le (fun i : Fin m => (c i).edges ≠ 0)
    exact (h.trans (Fintype.card_fin m).le).trans hm
  · rw [Multiset.card_sum]
    calc ∑ i, (a i).card ≤ ∑ _ : Fin m, 2 := sum_le_sum fun i _ => ha i
      _ ≤ _ := by simp; omega

/-- The *used* router edges cannot be payload edges. There is deliberately
no hypothesis that the whole router host misses `E`. -/
theorem disjoint_of_supported {U : SimpleGraph V} [Fintype E.edgeSet] [Fintype U.edgeSet]
    (hE : E.IsBipartiteWith D X) (sup : ∀ ⦃x y⦄, U.Adj x y → x ∈ D) :
    Disjoint E.edgeFinset U.edgeFinset := by
  apply Finset.disjoint_left.mpr
  intro e he hu
  induction e using Sym2.inductionOn with | _ x y =>
  have ha : U.Adj x y := mem_edgeFinset.mp hu
  have hb : E.Adj x y := mem_edgeFinset.mp he
  exact Set.disjoint_left.mp hE.disjoint (sup ha.symm) (hE.mem_of_mem_adj (sup ha) hb)

namespace Payload

variable [Fintype E.edgeSet] (A : Payload E D X)

/-- The surviving path ledger is a submultiset of the original simple graph. -/
theorem core_edges_le : (∑ i, (A.core i).edges) ≤ E.edgeFinset.val :=
  A.ledger ▸ le_self_add

theorem in_graph (i : Fin A.k) (e : Sym2 V) (he : e ∈ (A.core i).edges) : e ∈ E.edgeSet :=
  mem_edgeFinset.mp <| Multiset.mem_of_le A.core_edges_le (Multiset.mem_sum.mpr ⟨i, mem_univ _, he⟩)

theorem distinct (i : Fin A.k) : (A.core i).base ≠ (A.core i).tip := by
  apply (A.core i).base_ne_tip (A.simple i)
  rw [Strand.length_vertices]
  have := Multiset.card_pos.mpr (A.positive i)
  omega

open scoped Classical in
/-- One return, in the direction opposite to the core, in a group of its own.
The ban includes both endpoints: the oracle enforces it only on interiors. -/
noncomputable def requests (i : Fin A.k) : Request V (Fin A.k) :=
  ⟨(A.core i).base, (A.core i).tip, i, (A.core i).vertices.toFinset ∩ D⟩

theorem group_eq (i : Fin A.k) : groupMembers A.requests i = {i} := by
  ext j
  simp only [groupMembers, mem_filter, mem_univ, true_and, mem_singleton]
  rfl

/-- Alternation and simplicity bound the number of *domain* vertices to avoid,
not the number of exceptional paths meeting the domain. -/
theorem ban_card (hE : E.IsBipartiteWith D X) (i : Fin A.k) :
    (A.requests i).ban.card ≤ X.card + 1 := by
  classical
  have h := alternates hE (A.core i) (A.simple i) (A.in_graph i)
  rw [if_pos (A.ends i).1] at h
  exact h.trans (Nat.add_le_add_right (card_le_card inter_subset_right) _)

open scoped Classical in
private theorem tip_charge (p : Strand V) (hn : p.edges ≠ 0) : 1 ≤ p.edges.countP (p.tip ∈ ·) := by
  apply Nat.succ_le_of_lt
  cases p with
  | point => simp at hn
  | cons v p => exact Multiset.countP_pos_of_mem (Multiset.mem_cons_self ..) (Sym2.mem_iff.mpr (Or.inl rfl))

/-- Charge terminals to *surviving* edges. At a fixed vertex the two ends of
one core cannot both charge, and the different cores spend disjoint edges. -/
theorem terminal_le_degree (v : V) [Fintype (E.neighborSet v)] :
    terminalUses A.requests univ v ≤ E.degree v := by
  classical
  calc
    _ ≤ ∑ i, (A.core i).edges.countP (v ∈ ·) := by
      apply sum_le_sum
      intro i _
      by_cases h : v = (A.core i).base
      · subst v
        have ht := tip_charge (A.core i).rev (by simpa using A.positive i)
        simpa [requests, endsAt, A.distinct i] using ht
      · by_cases h' : v = (A.core i).tip
        · subst v
          simpa [requests, endsAt, h] using tip_charge _ (A.positive i)
        · simp [requests, endsAt, h, h']
    _ = (∑ i, (A.core i).edges).countP (v ∈ ·) :=
      (map_sum (Multiset.countPAddMonoidHom (v ∈ ·)) (fun i => (A.core i).edges) univ).symm
    _ ≤ E.edgeFinset.val.countP (v ∈ ·) := Multiset.countP_le_of_le _ A.core_edges_le
    _ = E.degree v := by
      rw [← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter, Multiset.countP_eq_card_filter]
      rfl

/-- Only vertices of `D` are terminals, and all their payload neighbors lie
in `X`. This is slightly stronger than adding the original four-end load to
the number of offcuts incident with a terminal. -/
theorem terminal_bound [Fintype V] (hE : E.IsBipartiteWith D X) (v : V) :
    terminalUses A.requests univ v ≤ X.card := by
  classical
  by_cases hv : v ∈ D
  · exact (A.terminal_le_degree v).trans (card_le_card (isBipartiteWith_neighborFinset_subset hE hv))
  · suffices terminalUses A.requests univ v = 0 by omega
    apply sum_eq_zero
    intro i _
    simp [requests, endsAt, (ne_of_mem_of_not_mem (A.ends i).1 hv).symm, (ne_of_mem_of_not_mem (A.ends i).2 hv).symm]

/-- The number of requests is bounded in terms of the ambient order too. -/
theorem number_le_order [Fintype V] (hE : E.IsBipartiteWith D X) : A.k ≤ 2 * Fintype.card V := by
  classical
  have hd : Disjoint D X := Finset.disjoint_left.mpr (Set.disjoint_left.mp hE.disjoint)
  have h := card_le_univ (D ∪ X)
  rw [card_union_of_disjoint hd] at h
  exact A.number_le.trans (Nat.mul_le_mul_left _ h)

/-- Requestwise routing with the actual number of positive cores in the
saturation term, and with no overhead for peers. -/
theorem route [Fintype V] (hE : E.IsBipartiteWith D X) {h F Δ b load : ℕ}
    (oracle : ShortPathOracle G D h F Δ) (hb : 0 < b) (hl : X.card ≤ load)
    (hΔ : 2*b + load ≤ Δ) (hF : X.card + 1 + A.k*h/b ≤ F) :
    ∃ w : Routes G A.requests, IsRouting (fun _ => D) A.requests h b load w := by
  apply exists_routing (g := 1) (T := A.k) oracle (fun i => (A.ends i).symm) hb (by simp)
    (fun v => (A.terminal_bound hE v).trans hl) (fun i => by rw [A.group_eq]; simp)
    (A.ban_card hE) hΔ
  simpa using hF

private theorem ne_start_of_mem_tail {x y v : V} {p : G.Walk x y} (hp : p.IsPath)
    (hv : v ∈ p.support.tail) : v ≠ x := by
  rintro rfl
  have hs := hp.support_nodup
  rw [← p.cons_tail_support] at hs
  exact (List.nodup_cons.mp hs).1 hv

/-- Close a single trimmed core. Simplicity and the designated ban separate
the tails, and a positive `D`–`D` path in `E` has at least two edges. The
common graph for `GoodPiece.of_paths` is `E ⊔ G`, not necessarily `G`. -/
theorem good_return (hE : E.IsBipartiteWith D X) (i : Fin A.k)
    (w : G.Walk (A.core i).base (A.core i).tip) (hw : w.IsPath)
    (inside : ∀ v ∈ w.support, v ∈ D) (avoid : Disjoint (interior w) (A.requests i).ban) :
    GoodPiece ((A.core i).edges + (w.edges : Multiset (Sym2 V))) := by
  classical
  let p := (A.core i).toWalk E (A.in_graph i)
  have hp : p.IsPath := (Walk.isPath_def _).mpr (by simpa [p] using A.simple i)
  have hd : p.support.tail.Disjoint w.support.tail := by
    intro v hv ht
    have hmem := List.mem_of_mem_tail ht
    apply Finset.disjoint_left.mp avoid (mem_interior.mpr
      ⟨hmem, ne_start_of_mem_tail hw ht, ne_start_of_mem_tail hp hv⟩)
    have hm : v ∈ (A.core i).vertices := by
      simpa only [p, Strand.support_toWalk] using (List.mem_of_mem_tail hv)
    exact mem_inter.mpr ⟨List.mem_toFinset.mpr hm, inside v hmem⟩
  have hl : 1 < p.length := by
    have h0 : p.length ≠ 0 := fun h => A.distinct i (Walk.eq_of_length_eq_zero h).symm
    have h1 : p.length ≠ 1 := fun h => Set.disjoint_left.mp hE.disjoint (A.ends i).2
      (hE.mem_of_mem_adj (A.ends i).1 (Walk.adj_of_length_eq_one h))
    omega
  have eL : E ≤ E ⊔ G := le_sup_left
  have gL : G ≤ E ⊔ G := le_sup_right
  have hc := GoodPiece.of_paths (hp.mapLe eL) (hw.mapLe gL)
    (by simpa only [Walk.support_mapLe_eq_support] using hd)
    (Or.inl (by simpa only [Walk.length_mapLe] using hl))
  simpa only [Walk.edges_mapLe_eq_edges, p, Strand.edges_toWalk] using hc

/-- Any successful routing of the prepared requests packs precisely the
original payload and the subgraph committed by those returns. Offcuts are paid
singly; each positive core and its own return together cost one piece. -/
theorem packs_of_routing [Fintype V] [DecidableEq (Sym2 V)] (hE : E.IsBipartiteWith D X)
    {h b load : ℕ} {w : Routes G A.requests} [Fintype (usedGraph univ w).edgeSet]
    (sol : IsRouting (fun _ => D) A.requests h b load w) :
    Packs (E.edgeFinset ∪ (usedGraph univ w).edgeFinset) (A.offcuts.card + A.k) := by
  classical
  let singles := (A.offcuts.map fun e => ({e} : Multiset (Sym2 V))).toList
  let closed := List.ofFn fun i => (A.core i).edges + ((w i).edges : Multiset (Sym2 V))
  have hd := disjoint_of_supported hE (U := usedGraph univ w)
    (fun _ _ ha => sol.supported (fun _ => Subset.rfl) ha)
  refine ⟨singles ++ closed, ?_, ?_, ?_⟩
  · intro M hM
    rcases List.mem_append.mp hM with hm | hm
    · obtain ⟨e, he, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toList.mp hm)
      apply GoodPiece.singleton (E.not_isDiag_of_mem_edgeSet ?_)
      apply mem_edgeFinset.mp
      change e ∈ E.edgeFinset.val
      rw [← A.ledger]
      exact Multiset.mem_add.mpr (Or.inr he)
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hm
      exact A.good_return hE i (w i) (sol.simple i) (sol.inside i) (sol.avoids i)
  · rw [List.sum_append, ← disjUnion_eq_union _ _ hd]
    change singles.sum + closed.sum = E.edgeFinset.val + (usedGraph univ w).edgeFinset.val
    simp only [singles, Multiset.sum_toList, Multiset.sum_map_singleton, closed, List.sum_ofFn,
      sum_add_distrib, ← A.ledger, sol.used_edges, edgeSum]
    ac_rfl
  · simp [singles, closed]

end Payload

open scoped Classical in
/-- Exceptional edge packing (independent audit §3). Here `n = Fintype.card V`.
The constant in the piece budget is six. The arithmetic assumptions allow
slack: the designated bans actually cost at most `|X|+1`, and there are at
most `2n` positive cores. Neither `E ≤ G` nor `Disjoint E.edgeFinset G.edgeFinset`
is required. Only the real used subgraph `U` is consumed from `G`. -/
theorem exists_packs [Fintype V] [Fintype E.edgeSet] [DecidableEq (Sym2 V)]
    (hE : E.IsBipartiteWith D X) {h F Δ b load : ℕ} (oracle : ShortPathOracle G D h F Δ)
    (hb : 0 < b) (hl : X.card ≤ load) (hΔ : 2*b + load ≤ Δ)
    (hF : (X.card + 2) + 4 * Fintype.card V * h / b ≤ F) :
    ∃ U ≤ G, (∀ ⦃x y⦄, U.Adj x y → x ∈ D) ∧ (∀ v, U.degree v ≤ 2*b + load) ∧
      Disjoint E.edgeFinset U.edgeFinset ∧ Packs (E.edgeFinset ∪ U.edgeFinset) (6 * (D.card + X.card)) := by
  classical
  obtain ⟨A⟩ := exists_payload hE
  have hn : A.k ≤ 4 * Fintype.card V := (A.number_le_order hE).trans (by omega)
  have hsat := Nat.div_le_div_right (c := b) (Nat.mul_le_mul_right h hn)
  obtain ⟨w, sol⟩ := A.route hE oracle hb hl hΔ (by omega)
  have sup : ∀ ⦃x y⦄, (usedGraph univ w).Adj x y → x ∈ D :=
    fun _ _ ha => sol.supported (fun _ => Subset.rfl) ha
  refine ⟨usedGraph univ w, usedGraph_le _ _, sup, fun v => sol.degree_le v, disjoint_of_supported hE sup,
    (A.packs_of_routing hE sol).mono ?_⟩
  have hk := A.number_le
  have hcut := A.offcuts_le
  omega

end EG184.Exceptional
