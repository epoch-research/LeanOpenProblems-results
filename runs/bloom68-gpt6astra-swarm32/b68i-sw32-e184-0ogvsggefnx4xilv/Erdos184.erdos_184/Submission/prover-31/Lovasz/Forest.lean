import Submission.Lovasz.Basic

/-!
# Path decomposition of a finite forest

The edges of a finite forest can be partitioned into nonempty simple paths,
with exactly one path endpoint at each odd-degree vertex and none elsewhere.
The induction removes a leaf edge. It either starts a new path or extends the
path having its endpoint at the leaf's neighbor.
-/

open SimpleGraph
open scoped BigOperators

namespace Lovasz

/- Keep finite neighbor and edge sets uniform when a graph is replaced by an
edge deletion. The instance is local to this file and unfolds to the usual
classical adjacency decision. -/
private noncomputable local instance (priority := 2000) forestAdjDecidable
    {W : Type*} (G : SimpleGraph W) : DecidableRel G.Adj :=
  fun _ _ => Classical.propDecidable _

namespace ForestAux

variable {V : Type*} [DecidableEq V]

/-- The endpoint contribution of one path. -/
def ends (p : PathPiece V) (x : V) : ℕ :=
  (if p.first = x then 1 else 0) + (if p.last = x then 1 else 0)

lemma endpointCount_eq_sum {k : ℕ} (P : Fin k → PathPiece V) (x : V) :
    endpointCount P x = ∑ i, ends (P i) x := rfl

/-- A single edge as a nonempty path in the fixed ambient graph. -/
def edgePiece (u v : V) (h : u ≠ v) : PathPiece V where
  first := u
  last := v
  walk := (show (⊤ : SimpleGraph V).Adj u v from h).toWalk
  simple := (show (⊤ : SimpleGraph V).Adj u v from h).isPath_toWalk
  nontrivial := h

@[simp] lemma edgePiece_edges (u v : V) (h : u ≠ v) :
    (edgePiece u v h).edgeFinset = {s(u, v)} := by
  simp [edgePiece, PathPiece.edgeFinset, SimpleGraph.Adj.toWalk]

@[simp] lemma edgePiece_ends (u v x : V) (h : u ≠ v) :
    ends (edgePiece u v h) x =
      (if u = x then 1 else 0) + (if v = x then 1 else 0) := rfl

/-- Extending a path at either endpoint moves that endpoint to the new vertex. -/
lemma extend_piece (p : PathPiece V) {u v : V}
    (hu : p.first = u ∨ p.last = u) (hv : v ∉ p.walk.support) :
    ∃ q : PathPiece V,
      q.edgeFinset = insert s(u, v) p.edgeFinset ∧
      ∀ x, ends q x + (if u = x then 1 else 0) =
        ends p x + (if v = x then 1 else 0) := by
  rcases hu with rfl | rfl
  · have hvf : v ≠ p.first := fun h => hv (h ▸ p.walk.start_mem_support)
    have hvl : v ≠ p.last := fun h => hv (h ▸ p.walk.end_mem_support)
    let q : PathPiece V :=
      ⟨v, p.last, p.walk.cons hvf, p.simple.cons hv, hvl⟩
    refine ⟨q, ?_, ?_⟩
    · simp [q, PathPiece.edgeFinset, Sym2.eq_swap]
    · intro x
      simp only [ends, q]
      omega
  · have hvf : v ≠ p.first := fun h => hv (h ▸ p.walk.start_mem_support)
    have hvl : p.last ≠ v := fun h => hv (h.symm ▸ p.walk.end_mem_support)
    let q : PathPiece V :=
      ⟨p.first, v, p.walk.concat hvl, p.simple.concat hv hvl, hvf.symm⟩
    refine ⟨q, ?_, ?_⟩
    · simp [q, PathPiece.edgeFinset]
    · intro x
      simp only [ends, q]
      omega

/-- Replacing one path by the same edge set together with a fresh edge preserves
edge-disjointness and adds precisely that edge to the covered set. -/
lemma covers_update {k : ℕ} {P : Fin k → PathPiece V} {S : Finset (Sym2 V)}
    (hP : Covers P S) (i : Fin k) (q : PathPiece V) {e : Sym2 V}
    (he : e ∉ S) (hq : q.edgeFinset = insert e (P i).edgeFinset) :
    Covers (Function.update P i q) (insert e S) := by
  classical
  have hmem (j : Fin k) (d : Sym2 V) :
      d ∈ (Function.update P i q j).edgeFinset ↔
        (j = i ∧ d = e) ∨ d ∈ (P j).edgeFinset := by
    by_cases hji : j = i
    · subst j
      simp [hq]
    · simp [hji]
  constructor
  · intro d
    simp_rw [hmem]
    rw [Finset.mem_insert, hP.1 d]
    constructor
    · rintro (rfl | ⟨j, hj⟩)
      · exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨j, Or.inr hj⟩
    · rintro ⟨j, (⟨_, rfl⟩ | hj)⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨j, hj⟩
  · intro a b hab
    rw [Finset.disjoint_left]
    intro d hda hdb
    rw [hmem] at hda hdb
    rcases hda with ⟨rfl, rfl⟩ | hda
    · rcases hdb with ⟨rfl, _⟩ | hdb
      · exact hab rfl
      · exact he ((hP.1 _).2 ⟨b, hdb⟩)
    · rcases hdb with ⟨rfl, rfl⟩ | hdb
      · exact he ((hP.1 _).2 ⟨a, hda⟩)
      · exact Finset.disjoint_left.mp (hP.2 a b hab) hda hdb

lemma endpointCount_update {k : ℕ} (P : Fin k → PathPiece V)
    (i : Fin k) (q : PathPiece V) (x : V) :
    endpointCount (Function.update P i q) x + ends (P i) x =
      endpointCount P x + ends q x := by
  classical
  have hsum :
      (∑ j, (ends (Function.update P i q j) x +
        if j = i then ends (P i) x else 0)) =
      ∑ j, (ends (P j) x + if j = i then ends q x else 0) := by
    apply Finset.sum_congr rfl
    intro j _
    by_cases hji : j = i
    · subst j
      simp [Nat.add_comm]
    · simp [hji]
  simpa only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, ← endpointCount_eq_sum] using hsum

lemma exists_endpoint {k : ℕ} (P : Fin k → PathPiece V) {u : V}
    (hu : 0 < endpointCount P u) :
    ∃ i, (P i).first = u ∨ (P i).last = u := by
  by_contra h
  push Not at h
  have : endpointCount P u = 0 := by
    simp [endpointCount, fun i => (h i).1, fun i => (h i).2]
  omega

lemma extend_family {k : ℕ} {P : Fin k → PathPiece V} {S : Finset (Sym2 V)}
    (hP : Covers P S) {u v : V} (he : s(u, v) ∉ S) (i : Fin k)
    (hu : (P i).first = u ∨ (P i).last = u)
    (hv : v ∉ (P i).walk.support) :
    ∃ Q : Fin k → PathPiece V, Covers Q (insert s(u, v) S) ∧
      ∀ x, endpointCount Q x + (if u = x then 1 else 0) =
        endpointCount P x + (if v = x then 1 else 0) := by
  obtain ⟨q, hq, hend⟩ := extend_piece (P i) hu hv
  refine ⟨Function.update P i q, covers_update hP i q he hq, ?_⟩
  intro x
  have h₁ := endpointCount_update P i q x
  have h₂ := hend x
  omega

lemma covers_cons_edge {k : ℕ} {P : Fin k → PathPiece V} {S : Finset (Sym2 V)}
    (hP : Covers P S) {u v : V} (huv : u ≠ v) (he : s(u, v) ∉ S) :
    Covers (Fin.cons (edgePiece u v huv) P) (insert s(u, v) S) := by
  constructor
  · intro e
    simp only [Finset.mem_insert, Fin.exists_fin_succ, Fin.cons_zero, edgePiece_edges,
      Finset.mem_singleton, Fin.cons_succ]
    rw [hP.1 e]
  · intro i j
    refine Fin.cases ?_ (fun a => ?_) i
    · refine Fin.cases ?_ (fun b => ?_) j
      · intro hij
        exact (hij rfl).elim
      · intro _
        simp only [Fin.cons_zero, Fin.cons_succ, edgePiece_edges,
          Finset.disjoint_singleton_left]
        intro h
        exact he ((hP.1 _).2 ⟨b, h⟩)
    · refine Fin.cases ?_ (fun b => ?_) j
      · intro _
        simp only [Fin.cons_zero, Fin.cons_succ, edgePiece_edges,
          Finset.disjoint_singleton_right]
        intro h
        exact he ((hP.1 _).2 ⟨a, h⟩)
      · intro hij
        simp only [Fin.cons_succ]
        apply hP.2 a b
        intro hab
        apply hij
        exact congrArg Fin.succ hab

lemma endpointCount_cons_edge {k : ℕ} (P : Fin k → PathPiece V)
    (u v : V) (huv : u ≠ v) (x : V) :
    endpointCount (Fin.cons (edgePiece u v huv) P) x =
      endpointCount P x + (if u = x then 1 else 0) + (if v = x then 1 else 0) := by
  simp [endpointCount, Fin.sum_univ_succ, edgePiece, Nat.add_comm, Nat.add_left_comm,
    Nat.add_assoc]

variable [Fintype V]

open scoped Classical in
lemma not_mem_support_of_isolated {k : ℕ} {P : Fin k → PathPiece V}
    {G : SimpleGraph V} (hP : Covers P G.edgeFinset) {v : V} (hv : G.IsIsolated v)
    (i : Fin k) : v ∉ (P i).walk.support := by
  intro h
  obtain ⟨e, he, hve⟩ :=
    (Walk.mem_support_iff_exists_mem_edges_of_not_nil
      (Walk.not_nil_of_ne (P i).nontrivial)).mp h
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
  have hmem : s(v, w) ∈ G.edgeFinset :=
    (hP.1 _).2 ⟨i, by simpa [PathPiece.edgeFinset] using he⟩
  exact hv w (by simpa using hmem)

open scoped Classical in
/-- A nonempty finite forest has a leaf, even when it has isolated vertices. -/
lemma exists_leaf (G : SimpleGraph V) (hG : G.IsAcyclic) (hne : G ≠ ⊥) :
    ∃ v, G.degree v = 1 := by
  obtain ⟨a, b, hab⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp hne
  let : Nonempty V := ⟨a⟩
  obtain ⟨u, v, p, hp, hmax⟩ := Walk.exists_isPath_forall_isPath_length_le_length G
  have hlen : 1 ≤ p.length := by
    simpa using hmax a b hab.toWalk hab.isPath_toWalk
  have hnil : ¬p.Nil := by
    intro h
    have : p.length = 0 := h.length_eq_zero
    omega
  refine ⟨u, degree_eq_one_iff_existsUnique_adj.mpr ⟨p.snd, p.adj_snd hnil, ?_⟩⟩
  intro w huw
  apply hG.eq_snd_of_adj_start hp huw
  by_contra hw
  have hpath := hp.cons hw (h := huw.symm)
  have hle := hmax w v (p.cons huw.symm) hpath
  simp only [Walk.length_cons] at hle
  omega

open scoped Classical in
lemma edgeFinset_delete_singleton (G : SimpleGraph V) (e : Sym2 V) :
    (G.deleteEdges {e}).edgeFinset = G.edgeFinset.erase e := by
  ext d
  simp [SimpleGraph.edgeSet_deleteEdges, and_comm]

open scoped Classical in
lemma degree_delete_edge_left (G : SimpleGraph V) {u v : V} (huv : G.Adj u v) :
    G.degree u = (G.deleteEdges {s(u, v)}).degree u + 1 := by
  let H := G.deleteEdges {s(u, v)}
  have hneighbor : G.neighborFinset u = insert v (H.neighborFinset u) := by
    ext w
    simp only [mem_neighborFinset, Finset.mem_insert, H, deleteEdges_adj,
      Set.mem_singleton_iff]
    constructor
    · intro huw
      by_cases hw : w = v
      · exact Or.inl hw
      · exact Or.inr ⟨huw, by simpa [Sym2.eq_iff, huv.ne] using hw⟩
    · rintro (rfl | ⟨hw, _⟩)
      · exact huv
      · exact hw
  have hvnot : v ∉ H.neighborFinset u := by simp [H]
  change G.degree u = H.degree u + 1
  rw [← card_neighborFinset_eq_degree, hneighbor, Finset.card_insert_of_notMem hvnot]
  rfl

open scoped Classical in
omit [DecidableEq V] in
lemma degree_delete_edge_of_ne (G : SimpleGraph V) {u v x : V}
    (hxu : x ≠ u) (hxv : x ≠ v) :
    (G.deleteEdges {s(u, v)}).degree x = G.degree x := by
  unfold degree
  congr 1
  ext w
  simp [deleteEdges_adj, hxu, hxv]

omit [DecidableEq V] [Fintype V] in
lemma isolated_delete_leaf (G : SimpleGraph V) {u v : V}
    (hleaf : ∀ w, G.Adj v w → w = u) :
    (G.deleteEdges {s(u, v)}).IsIsolated v := by
  intro w hw
  obtain ⟨hvw, hne⟩ := deleteEdges_adj.mp hw
  have hwu := hleaf w hvw
  subst w
  exact hne (by simp [Sym2.eq_swap])

end ForestAux

open scoped Classical in
/-- A finite forest admits an edge partition into nonempty simple paths with one
endpoint at each odd-degree vertex and no endpoints at its even-degree vertices. -/
theorem forest_path_decomposition {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : G.IsAcyclic) :
    ∃ k, ∃ P : Fin k → PathPiece V, Covers P G.edgeFinset ∧
      ∀ v, endpointCount P v = (if Odd (G.degree v) then 1 else 0) := by
  classical
  induction hn : G.edgeFinset.card using Nat.strong_induction_on generalizing G with
  | h n ih =>
    by_cases hbot : G = ⊥
    · subst G
      refine ⟨0, (fun i => Fin.elim0 i), ?_, ?_⟩ <;>
        simp [Covers, endpointCount]
    obtain ⟨v, hv⟩ := ForestAux.exists_leaf G hG hbot
    obtain ⟨u, hvu, hunique⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
    let H := G.deleteEdges {s(u, v)}
    have hE : H.edgeFinset = G.edgeFinset.erase s(u, v) :=
      ForestAux.edgeFinset_delete_singleton G s(u, v)
    have he : s(u, v) ∈ G.edgeFinset := by simpa using hvu.symm
    have hlt : H.edgeFinset.card < n := by
      rw [hE, ← hn]
      exact Finset.card_erase_lt_of_mem he
    have hH : H.IsAcyclic := hG.anti (G.deleteEdges_le _)
    obtain ⟨k, P, hP, hend⟩ := ih H.edgeFinset.card hlt H hH rfl
    have hnew : s(u, v) ∉ H.edgeFinset := by simp [hE]
    have hrestore : insert s(u, v) H.edgeFinset = G.edgeFinset := by
      rw [hE, Finset.insert_erase he]
    have hiso : H.IsIsolated v := ForestAux.isolated_delete_leaf G hunique
    have hzero : H.degree v = 0 := hiso.degree_eq_zero
    have hdu : G.degree u = H.degree u + 1 :=
      ForestAux.degree_delete_edge_left G hvu.symm
    have hdx (x : V) (hxu : x ≠ u) (hxv : x ≠ v) : H.degree x = G.degree x :=
      ForestAux.degree_delete_edge_of_ne G hxu hxv
    have hpv : endpointCount P v = 0 := by simpa [hzero] using hend v
    by_cases hodd : Odd (H.degree u)
    · have hpu : endpointCount P u = 1 := by simpa [hodd] using hend u
      obtain ⟨i, hi⟩ := ForestAux.exists_endpoint P (by omega : 0 < endpointCount P u)
      obtain ⟨Q, hQ, hbalance⟩ := ForestAux.extend_family hP hnew i hi
        (ForestAux.not_mem_support_of_isolated hP hiso i)
      refine ⟨k, Q, hrestore ▸ hQ, ?_⟩
      intro x
      have hb := hbalance x
      by_cases hux : u = x
      · subst x
        have hnot : ¬Odd (G.degree u) := by simp [hdu, Nat.odd_add_one, hodd]
        simpa [hpu, hvu.ne, hnot] using hb
      · by_cases hvx : v = x
        · subst x
          simpa [hux, hpv, hv] using hb
        · have hd := hdx x (Ne.symm hux) (Ne.symm hvx)
          simpa [hux, hvx, hend x, hd] using hb
    · let Q : Fin (k + 1) → PathPiece V :=
        Fin.cons (ForestAux.edgePiece u v hvu.ne.symm) P
      have hQ : Covers Q (insert s(u, v) H.edgeFinset) :=
        ForestAux.covers_cons_edge hP hvu.ne.symm hnew
      refine ⟨k + 1, Q, hrestore ▸ hQ, ?_⟩
      intro x
      have hb := ForestAux.endpointCount_cons_edge P u v hvu.ne.symm x
      change endpointCount Q x = _ at hb
      have hpu : endpointCount P u = 0 := by simpa [hodd] using hend u
      by_cases hux : u = x
      · subst x
        have hoddu : Odd (G.degree u) := by simpa [hdu, Nat.odd_add_one] using hodd
        simpa [hpu, hvu.ne, hoddu] using hb
      · by_cases hvx : v = x
        · subst x
          simpa [hux, hpv, hv] using hb
        · have hd := hdx x (Ne.symm hux) (Ne.symm hvx)
          simpa [hux, hvx, hend x, hd] using hb

end Lovasz
