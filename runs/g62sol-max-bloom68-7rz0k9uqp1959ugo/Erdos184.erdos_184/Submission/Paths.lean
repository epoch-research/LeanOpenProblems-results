import FormalConjecturesUtil
import Submission.PathsOdd

/-!
# Simple paths with bounded endpoint multiplicity

Add one private leaf to each even-degree vertex. The enlarged graph is all-odd,
so it has a path decomposition in which each vertex is used as an endpoint
exactly once. Erasing the private leaf edges leaves a path decomposition in
which a vertex can be an endpoint only on its own account or on account of its
private leaf.
-/

namespace Erdos184.Paths

open SimpleGraph
open scoped BigOperators

universe u

variable {V : Type u} {S : Set V} {G : SimpleGraph V}

private abbrev LeafVerts (S : Set V) := V ⊕ {v // v ∈ S}

private abbrev withLeaves (G : SimpleGraph V) (S : Set V) : SimpleGraph (LeafVerts S) where
  Adj a b := match a, b with
    | .inl a, .inl b => G.Adj a b
    | .inl a, .inr b => a = b.val
    | .inr a, .inl b => b = a.val
    | .inr _, .inr _ => False
  symm := by
    constructor
    intro a b h
    cases a <;> cases b
    · exact (G.adj_comm _ _).mp h
    · exact h
    · exact h
    · exact h
  loopless := by
    constructor
    intro a
    cases a
    · exact G.loopless.irrefl _
    · exact not_false

private abbrev owner : LeafVerts S → V
  | .inl a => a
  | .inr a => a.val

/-- Erase the leaf edges of a walk, by mapping both of their vertices to the
original vertex. -/
private def projectWalk {a b : LeafVerts S} :
    (withLeaves G S).Walk a b → G.Walk (owner a) (owner b)
  | .nil => .nil
  | .cons (u := .inl a) (v := .inl c) h p => .cons h (projectWalk p)
  | .cons (u := .inl a) (v := .inr c) h p => (projectWalk p).copy (show c.val = a from (show a = c.val from h).symm) rfl
  | .cons (u := .inr a) (v := .inl c) h p => (projectWalk p).copy (show c = a.val from h) rfl
  | .cons (u := .inr _) (v := .inr _) h _ => (show False from h).elim

private lemma project_support {a b : LeafVerts S} (p : (withLeaves G S).Walk a b) {w : V}
    (hw : w ∈ (projectWalk p).support) : Sum.inl w ∈ p.support ∨ w = owner a := by
  induction p with
  | nil => exact Or.inr (by simpa [projectWalk] using hw)
  | @cons a c b h p ih =>
    rcases a with a | a <;> rcases c with c | c
    · rw [projectWalk, Walk.support_cons, List.mem_cons] at hw
      rcases hw with hw | hw
      · exact Or.inr hw
      · rcases ih hw with ht | ht
        · exact Or.inl (List.mem_cons_of_mem _ ht)
        · have ht' : Sum.inl w ∈ p.support := ht.symm ▸ p.start_mem_support
          exact Or.inl (List.mem_cons_of_mem _ ht')
    · rw [projectWalk, Walk.support_copy] at hw
      rcases ih hw with ht | ht
      · exact Or.inl (List.mem_cons_of_mem _ ht)
      · exact Or.inr (ht.trans (show a = c.val from h).symm)
    · rw [projectWalk, Walk.support_copy] at hw
      rcases ih hw with ht | ht
      · exact Or.inl (List.mem_cons_of_mem _ ht)
      · exact Or.inr (ht.trans (show c = a.val from h))
    · exact (show False from h).elim

private lemma project_simple {a b : LeafVerts S} {p : (withLeaves G S).Walk a b} (hp : p.IsPath) :
    (projectWalk p).IsPath := by
  induction p with
  | nil => exact Walk.IsPath.nil
  | @cons a c b h p ih =>
    rcases a with a | a <;> rcases c with c | c
    · rw [projectWalk]
      apply (ih hp.of_cons).cons
      intro hm
      rcases project_support p hm with h' | h'
      · exact (Walk.cons_isPath_iff _ _).mp hp |>.2 h'
      · exact h.ne (congrArg Sum.inl h')
    · rw [projectWalk, Walk.isPath_copy]
      exact ih hp.of_cons
    · rw [projectWalk, Walk.isPath_copy]
      exact ih hp.of_cons
    · exact (show False from h).elim

private abbrev liftEdge (S : Set V) (e : Sym2 V) : Sym2 (LeafVerts S) := Sym2.map Sum.inl e

private lemma liftEdge_mem_iff (G : SimpleGraph V) (S : Set V) (e : Sym2 V) :
    liftEdge S e ∈ (withLeaves G S).edgeSet ↔ e ∈ G.edgeSet := by
  obtain ⟨⟨a, b⟩, rfl⟩ := e.exists_rep
  rfl

open scoped Classical in
private lemma project_edge_count {a b : LeafVerts S} (p : (withLeaves G S).Walk a b) (e : Sym2 V) :
    ((projectWalk p).edges : Multiset (Sym2 V)).count e =
      (p.edges : Multiset (Sym2 (LeafVerts S))).count (liftEdge S e) := by
  classical
  have hm (c : V) (d : {v // v ∈ S}) : liftEdge S e ≠ s(Sum.inl c, Sum.inr d) := by
    obtain ⟨⟨a, b⟩, rfl⟩ := e.exists_rep
    change s(Sum.inl a, Sum.inl b) ≠ s(Sum.inl c, Sum.inr d)
    simp
  induction p with
  | nil => rfl
  | @cons a c b h p ih =>
    rcases a with a | a <;> rcases c with c | c
    · have hiff : liftEdge S e = s(Sum.inl a, Sum.inl c) ↔ e = s(a, c) := by
        change liftEdge S e = liftEdge S s(a, c) ↔ e = s(a, c)
        exact (Sym2.map.injective Sum.inl_injective).eq_iff
      change ({s(a, c)} + ((projectWalk p).edges : Multiset (Sym2 V))).count e =
        ({s(Sum.inl a, Sum.inl c)} + (p.edges : Multiset (Sym2 (LeafVerts S)))).count (liftEdge S e)
      simp only [Multiset.count_add, Multiset.count_singleton, hiff, ih]
    · rw [projectWalk, Walk.edges_copy, ih]
      change _ = ({s(Sum.inl a, Sum.inr c)} + (p.edges : Multiset (Sym2 (LeafVerts S)))).count (liftEdge S e)
      simp only [Multiset.count_add, Multiset.count_singleton, if_neg (hm a c), zero_add]
    · rw [projectWalk, Walk.edges_copy, ih]
      have hn : liftEdge S e ≠ s(Sum.inr a, Sum.inl c) := by rw [Sym2.eq_swap]; exact hm _ _
      change _ = ({s(Sum.inr a, Sum.inl c)} + (p.edges : Multiset (Sym2 (LeafVerts S)))).count (liftEdge S e)
      simp only [Multiset.count_add, Multiset.count_singleton, if_neg hn, zero_add]
    · exact (show False from h).elim

open scoped Classical in
private lemma degree_indicator {W : Type u} [Fintype W] (H : SimpleGraph W) (w : W) :
    H.degree w = ∑ z, if H.Adj w z then 1 else 0 := by
  classical
  rw [← H.card_neighborFinset_eq_degree, H.neighborFinset_eq_filter, Finset.card_filter]

open scoped Classical in
private lemma degree_inl [Fintype V] (G : SimpleGraph V) (S : Set V) [Fintype {w // w ∈ S}] (v : V) :
    (withLeaves G S).degree (.inl v) = G.degree v + if v ∈ S then 1 else 0 := by
  classical
  rw [degree_indicator, degree_indicator G, Fintype.sum_sum_type]
  change _ + (∑ w : {w // w ∈ S}, if v = w.val then 1 else 0) = _
  congr 1
  by_cases h : v ∈ S
  · have hiff (w : {w // w ∈ S}) : v = w.val ↔ (⟨v, h⟩ : {w // w ∈ S}) = w :=
      ⟨fun he => Subtype.ext he, fun he => congrArg Subtype.val he⟩
    simp only [if_pos h, hiff]
    simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro w _
    exact if_neg (fun e : v = w.val => h (e.symm ▸ w.property))

open scoped Classical in
private lemma degree_inr [Fintype V] (G : SimpleGraph V) (S : Set V) [Fintype {w // w ∈ S}]
    (w : {w // w ∈ S}) :
    (withLeaves G S).degree (.inr w) = 1 := by
  classical
  rw [degree_indicator, Fintype.sum_sum_type]
  simp

open scoped Classical in
private lemma leaves_all_odd [Fintype V] (G : SimpleGraph V) :
    ∀ v, Odd ((withLeaves G {w | Even (G.degree w)}).degree v) := by
  classical
  intro v
  cases v with
  | inl a =>
    rw [degree_inl]
    simp only [Set.mem_ofPred_eq]
    by_cases ha : Even (G.degree a)
    · rw [if_pos ha, Nat.odd_add_one]
      exact Nat.not_odd_iff_even.mpr ha
    · simpa [ha] using (Nat.not_even_iff_odd.mp ha)
  | inr a =>
    rw [degree_inr]
    decide

open scoped Classical in
private lemma owner_fiber [Fintype V] (S : Set V) [Fintype {x // x ∈ S}] (v : V) :
    (Finset.univ.filter (fun w : LeafVerts S => owner w = v)).card ≤ if v ∈ S then 2 else 1 := by
  classical
  let C := Finset.univ.filter (fun w : LeafVerts S => owner w = v)
  have hc {w : LeafVerts S} (hw : w ∈ C) : owner w = v := (Finset.mem_filter.mp hw).2
  by_cases hv : v ∈ S
  · rw [if_pos hv]
    have hsub : C ⊆ {Sum.inl v, Sum.inr ⟨v, hv⟩} := by
      intro w hw
      have he := hc hw
      cases w with
      | inl w =>
        change w = v at he
        simp [he]
      | inr w =>
        have he' : w = ⟨v, hv⟩ := Subtype.ext he
        simp [he']
    exact (Finset.card_le_card hsub).trans (by simp)
  · rw [if_neg hv]
    have hsub : C ⊆ {Sum.inl v} := by
      intro w hw
      have he := hc hw
      cases w with
      | inl w => exact Finset.mem_singleton.mpr (congrArg Sum.inl he)
      | inr w =>
        have he' : w.val = v := he
        exact (hv (he' ▸ w.property)).elim
    exact (Finset.card_le_card hsub).trans (by simp)

private abbrev Retained {m : ℕ} (P : Fin m → Piece (withLeaves G S)) :=
  { j : Fin m // owner (P j).start ≠ owner (P j).finish }

private def projected {m : ℕ} (P : Fin m → Piece (withLeaves G S)) (j : Retained P) : Piece G :=
  ⟨owner (P j.val).start, owner (P j.val).finish,
    projectWalk (P j.val).walk, project_simple (P j.val).simple, j.property⟩

private lemma projected_endpoint {m : ℕ} (P : Fin m → Piece (withLeaves G S))
    (j : Retained P) (b : Bool) : (projected P j).endpoint b = owner ((P j.val).endpoint b) := by
  cases b <;> rfl

open scoped Classical in
private theorem trim [Fintype V] [Fintype {v // v ∈ S}] {m : ℕ} (P : Fin m → Piece (withLeaves G S))
    (hP : IsDecomposition P) (hends : ∀ w, endpointCount P w = 1) :
    ∃ (k : ℕ) (Q : Fin k → Piece G), IsDecomposition Q ∧ k ≤ m ∧
      ∀ v, endpointCount Q v ≤ if v ∈ S then 2 else 1 := by
  classical
  let T := Retained P
  let E := Fintype.equivFin T
  let Q : Fin (Fintype.card T) → Piece G := fun j => projected P (E.symm j)
  have hk : Fintype.card T ≤ m := (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin m)
  refine ⟨Fintype.card T, Q, ?_, hk, ?_⟩
  · unfold IsDecomposition at hP ⊢
    have hcounts (e : Sym2 V) : (edgeBag Q).count e = (edgeBag P).count (liftEdge S e) := by
      simp only [edgeBag, Multiset.count_sum']
      calc
        _ = ∑ j : T, ((P j.val).edges).count (liftEdge S e) := by
          apply Fintype.sum_equiv E.symm
          intro j
          exact project_edge_count (P (E.symm j).val).walk e
        _ = _ := by
          let U := Finset.univ.filter (fun j : Fin m => owner (P j).start ≠ owner (P j).finish)
          rw [← Finset.sum_subtype U (p := fun j => owner (P j).start ≠ owner (P j).finish)
            (fun j => by simp [U]) (fun j => ((P j).edges).count (liftEdge S e))]
          apply Finset.sum_subset (Finset.subset_univ _)
          intro j _ hj
          have hj' : owner (P j).start = owner (P j).finish := by simpa [U] using hj
          have hnil := (project_simple (P j).simple).nil_iff_eq.mpr hj'
          have hemp := Walk.edges_eq_nil.mpr hnil
          change ((P j).walk.edges : Multiset (Sym2 (LeafVerts S))).count (liftEdge S e) = 0
          rw [← project_edge_count (P j).walk e, hemp]
          rfl
    apply Multiset.ext.mpr
    intro e
    rw [hcounts, hP]
    by_cases he : e ∈ G.edgeSet
    · have hl := (liftEdge_mem_iff G S e).mpr he
      rw [Multiset.count_eq_one_of_mem ((withLeaves G S).edgeFinset.nodup) ((withLeaves G S).mem_edgeFinset.mpr hl),
        Multiset.count_eq_one_of_mem G.edgeFinset.nodup (G.mem_edgeFinset.mpr he)]
    · have hl : liftEdge S e ∉ (withLeaves G S).edgeSet := fun h => he ((liftEdge_mem_iff G S e).mp h)
      rw [Multiset.count_eq_zero.mpr (show liftEdge S e ∉ (withLeaves G S).edgeFinset from
          fun h => hl ((withLeaves G S).mem_edgeFinset.mp h)),
        Multiset.count_eq_zero.mpr (show e ∉ G.edgeFinset from fun h => he (G.mem_edgeFinset.mp h))]
  · intro v
    rw [endpointCount_eq_card]
    apply le_trans ?_ (owner_fiber S v)
    let f (s : Fin (Fintype.card T) × Bool) : LeafVerts S := (P (E.symm s.1).val).endpoint s.2
    apply Finset.card_le_card_of_injOn f
    · intro s hs
      simpa [f, Q, ← projected_endpoint] using (Finset.mem_filter.mp hs).2
    · intro s _ t _ hst
      let w := f s
      have hC := (endpointCount_eq_card P w).symm.trans (hends w)
      have heq := Finset.card_le_one_iff.mp (le_of_eq hC)
        ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
          ⟨Finset.mem_univ ((E.symm s.1).val, s.2), rfl⟩)
        ((@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).mpr
          ⟨Finset.mem_univ ((E.symm t.1).val, t.2), hst.symm⟩)
      exact Prod.ext (E.symm.injective (Subtype.ext (congrArg Prod.fst heq)))
        (congrArg (fun r : Fin m × Bool => r.2) heq)

open scoped Classical in
/-- A finite simple graph decomposes into at most `|V|` nonempty simple paths.
An odd-degree vertex is an endpoint at most once, and every other vertex at most twice.
In fact twice the path count is at most `|V|` plus the number of even-degree vertices. -/
theorem exists_decomposition_endpoint_bound [Fintype V] (G : SimpleGraph V) :
    ∃ (k : ℕ) (P : Fin k → Piece G), IsDecomposition P ∧ k ≤ Fintype.card V ∧
      2 * k ≤ Fintype.card V + Fintype.card {v // Even (G.degree v)} ∧
      ∀ v, endpointCount P v ≤ if Even (G.degree v) then 2 else 1 := by
  classical
  let S : Set V := {v | Even (G.degree v)}
  obtain ⟨m, P, hP, hm, hends⟩ := exists_decomposition_of_odd (withLeaves G S) (leaves_all_odd G)
  obtain ⟨k, Q, hQ, hk, hcounts⟩ := trim (S := S) P hP hends
  have hS : Fintype.card {v // Even (G.degree v)} ≤ Fintype.card V := Fintype.card_subtype_le _
  have hm' : 2 * m = Fintype.card V + Fintype.card {v // Even (G.degree v)} := by
    simpa [LeafVerts, S, Fintype.card_sum] using hm
  refine ⟨k, Q, hQ, by omega, by omega, ?_⟩
  intro v
  by_cases hv : Even (G.degree v) <;> simpa [S, hv] using hcounts v

/-- A finite simple graph has an edge partition into at most `|V|` nonempty simple
paths, with at most two endpoints at any vertex. -/
theorem exists_decomposition_le_card [Fintype V] (G : SimpleGraph V) :
    ∃ (k : ℕ) (P : Fin k → Piece G), IsDecomposition P ∧ k ≤ Fintype.card V ∧
      ∀ v, endpointCount P v ≤ 2 := by
  classical
  obtain ⟨k, P, hP, hk, _, hends⟩ := exists_decomposition_endpoint_bound G
  refine ⟨k, P, hP, hk, fun v => (hends v).trans ?_⟩
  split <;> decide

/-- Edge-set formulation: every graph edge occurs in exactly one of the paths. -/
theorem exists_path_partition [Fintype V] (G : SimpleGraph V) :
    ∃ (k : ℕ) (P : Fin k → Piece G), k ≤ Fintype.card V ∧
      (∀ e ∈ G.edgeSet, ∃! j, e ∈ (P j).walk.edgeSet) ∧
      ∀ v, endpointCount P v ≤ 2 := by
  obtain ⟨k, P, hP, hk, hends⟩ := exists_decomposition_le_card G
  exact ⟨k, P, hk, fun _ he => hP.existsUnique he, hends⟩

end Erdos184.Paths
