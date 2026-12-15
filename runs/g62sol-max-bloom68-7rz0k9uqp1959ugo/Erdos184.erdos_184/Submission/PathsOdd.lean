import Submission.PathsFan

/-!
# Path decomposition of an all-odd graph

In a forest, delete a longest path and induct: its ends have degree one, and
internal degrees change by two. In an all-odd graph we can delete a cycle
without changing degree parities, apply induction, and then restore the cycle
edge by edge using the augmentation lemma. While restoring a cycle, there is
one missing endpoint at the starting vertex and one surplus endpoint at the
current end. Thus the augmentation hypothesis holds at every step.
-/

namespace Erdos184.Paths

open SimpleGraph
open scoped BigOperators

universe u i

variable {V : Type u} {G : SimpleGraph V} {I : Type i} [Fintype I]

open scoped Classical in
private lemma augmentation_criterion [Fintype V] (P : I → Piece G) (B : Multiset V) {r a : V}
    (hB : ∀ v, B.count v = 1) (hends : endBag P + {r} = B + {a}) :
    (Finset.univ.filter (fun v => endpointCount P v = 0)).card < endpointCount P a := by
  classical
  have he (w : V) : endpointCount P w + (if w = r then 1 else 0) = 1 + (if w = a then 1 else 0) := by
    simpa only [Multiset.count_add, Multiset.count_singleton, hB, endpointCount] using
      congrArg (Multiset.count w) hends
  by_cases h : a = r
  · have hall (w : V) : endpointCount P w = 1 := by have := he w; simp only [h] at this; omega
    simp [hall]
  · have ha : endpointCount P a = 2 := by simpa [h] using he a
    have hz : (Finset.univ.filter (fun v => endpointCount P v = 0)).card ≤ 1 := by
      have hsub : Finset.univ.filter (fun v => endpointCount P v = 0) ⊆ ({r} : Finset V) := by
        intro w hw
        by_contra hh
        have hwr : w ≠ r := by simpa using hh
        have h0 := (Finset.mem_filter.mp hw).2
        have h' := he w
        simp only [hwr, if_false, h0, Nat.zero_add] at h'
        omega
      simpa using Finset.card_le_card hsub
    omega

open scoped Classical in
private lemma extend_trail_aux [Fintype V] (r : V) (B : Multiset V) (hB : ∀ v, B.count v = 1)
    {a b : V} (p : G.Walk a b) (hp : p.IsTrail) (P : I → Piece G)
    (hn : (edgeBag P).Nodup) (hdis : ∀ e ∈ p.edges, e ∉ edgeBag P)
    (hends : endBag P + {r} = B + {a}) :
    ∃ Q : I → Piece G, edgeBag Q = edgeBag P + p.edges ∧ endBag Q + {r} = B + {b} := by
  classical
  induction p generalizing P with
  | nil => exact ⟨P, by simp, hends⟩
  | @cons a x b h p ih =>
    have hx : s(x, a) ∉ edgeBag P := by
      rw [Sym2.eq_swap]
      exact hdis _ (by simp)
    obtain ⟨P', hP', he'⟩ := extend_edge P h.symm hn hx (augmentation_criterion P B hB hends)
    have hPnodup : (edgeBag P').Nodup := by
      rw [hP']
      simp [Multiset.nodup_add, Multiset.disjoint_right, hn, hx]
    have hp' : p.IsTrail ∧ s(a, x) ∉ p.edges := (Walk.isTrail_cons _ _).mp hp
    have hd' : ∀ e ∈ p.edges, e ∉ edgeBag P' := by
      intro e hem
      rw [hP', Multiset.mem_add]
      rintro (he | he)
      · exact hdis _ (by simp [hem]) he
      · have he' : e = s(a, x) := by simpa [Sym2.eq_swap] using he
        exact hp'.2 (he' ▸ hem)
    have hb' : endBag P' + {r} = B + {x} := by
      apply add_right_cancel (b := ({a} : Multiset V))
      calc
        _ = (endBag P' + {a}) + {r} := by ac_rfl
        _ = (endBag P + {x}) + {r} := by rw [he']
        _ = (endBag P + {r}) + {x} := by ac_rfl
        _ = _ := by rw [hends]; ac_rfl
    obtain ⟨Q, hQ, hQb⟩ := ih hp'.1 P' hPnodup hd' hb'
    refine ⟨Q, ?_, hQb⟩
    rw [hQ, hP', Walk.edges_cons, add_assoc, Sym2.eq_swap (a := x) (b := a)]
    rfl

/-- A closed trail disjoint from the current edges can be absorbed without changing
any endpoint multiplicity, if all vertices are currently endpoints exactly once. -/
theorem absorb_closed_trail [Fintype V] (P : I → Piece G) {a : V} (p : G.Walk a a) (hp : p.IsTrail)
    (hn : (edgeBag P).Nodup) (hdis : ∀ e ∈ p.edges, e ∉ edgeBag P)
    (hends : ∀ v, endpointCount P v = 1) :
    ∃ Q : I → Piece G, edgeBag Q = edgeBag P + p.edges ∧ endBag Q = endBag P := by
  obtain ⟨Q, hQ, hQa⟩ := extend_trail_aux a (endBag P) hends p hp P hn hdis rfl
  exact ⟨Q, hQ, add_right_cancel hQa⟩

open scoped Classical in
private noncomputable def degreeIn (E : Finset (Sym2 V)) (v : V) : ℕ := (E.filter (v ∈ ·)).card

open scoped Classical in
private lemma degreeIn_eq_count (E : Finset (Sym2 V)) (v : V) :
    degreeIn E v = Multiset.countP (v ∈ ·) E.val := by
  rw [Multiset.countP_eq_card_filter, ← Finset.filter_val]
  rfl

open scoped Classical in
private lemma degreeIn_edges [Fintype V] (G : SimpleGraph V) (v : V) :
    degreeIn G.edgeFinset v = G.degree v := by
  rw [← G.card_incidenceFinset_eq_degree, G.incidenceFinset_eq_filter]
  rfl

open scoped Classical in
private lemma walk_incidence_parity (v : V) {a b : V} (p : G.Walk a b) :
    (Multiset.countP (v ∈ ·) (p.edges : Multiset (Sym2 V))) % 2 =
      (({a} + {b} : Multiset V).count v) % 2 := by
  classical
  induction p with
  | @nil a =>
    change 0 = (({a} + {a} : Multiset V).count v) % 2
    rw [Multiset.count_add, Multiset.count_singleton]
    split <;> decide
  | @cons a x b h p ih =>
    rw [Walk.edges_cons]
    change (Multiset.countP (v ∈ ·) ({s(a, x)} + (p.edges : Multiset (Sym2 V)))) % 2 = _
    have hstep : Multiset.countP (v ∈ ·) ({s(a, x)} : Multiset (Sym2 V)) =
        (if v = a then 1 else 0) + (if v = x then 1 else 0) := by
      by_cases hva : v = a <;> by_cases hvx : v = x
      · exact (h.ne (hva.symm.trans hvx)).elim
      all_goals simp [Multiset.countP_eq_card_filter, Multiset.filter_singleton, Sym2.mem_iff,
        hva, hvx, h.ne, h.ne.symm]
    simp only [Multiset.countP_add, Multiset.count_add, Multiset.count_singleton] at ih ⊢
    rw [hstep]
    omega

open scoped Classical in
private lemma sdiff_edges {E : Finset (Sym2 V)} {a b : V} {p : G.Walk a b} (hp : p.IsTrail)
    (hE : ∀ e ∈ p.edges, e ∈ E) : (E \ p.edges.toFinset).val + p.edges = E.val := by
  classical
  have hs : p.edges.toFinset ⊆ E := fun e he => hE e (List.mem_toFinset.mp he)
  have hv : p.edges.toFinset.val = (p.edges : Multiset (Sym2 V)) := by
    change (p.edges : Multiset (Sym2 V)).toFinset.val = _
    rw [Multiset.toFinset_val, Multiset.dedup_eq_self.mpr (Multiset.coe_nodup.mpr hp.edges_nodup)]
  rw [← hv, Finset.sdiff_val]
  exact tsub_add_cancel_of_le (Finset.val_le_iff.mpr hs)

open scoped Classical in
private lemma sdiff_edges_card_lt {E : Finset (Sym2 V)} {a b : V} {p : G.Walk a b}
    (hp : ¬p.Nil) (hE : ∀ e ∈ p.edges, e ∈ E) : (E \ p.edges.toFinset).card < E.card := by
  apply Finset.card_lt_card
  apply Finset.sdiff_ssubset (fun e he => hE e (List.mem_toFinset.mp he))
  rw [List.toFinset_nonempty_iff]
  exact fun he => hp (Walk.edges_eq_nil.mp he)

private def ForestIn (G : SimpleGraph V) (E : Finset (Sym2 V)) : Prop :=
  ∀ (a : V) (p : G.Walk a a), p.IsCycle → ¬∀ e ∈ p.edges, e ∈ E

private lemma exists_longest (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, e ∈ G.edgeSet)
    (hn : E.Nonempty) :
    ∃ p : Piece G, (∀ e ∈ p.walk.edges, e ∈ E) ∧
      ∀ q : Piece G, (∀ e ∈ q.walk.edges, e ∈ E) → q.walk.length ≤ p.walk.length := by
  classical
  let Good (n : ℕ) : Prop := ∃ p : Piece G, (∀ e ∈ p.walk.edges, e ∈ E) ∧ p.walk.length = n
  have hbound (p : Piece G) (hp : ∀ e ∈ p.walk.edges, e ∈ E) : p.walk.length ≤ E.card := by
    have h : p.walk.edges.toFinset ⊆ E := fun e he => hp e (List.mem_toFinset.mp he)
    simpa only [List.toFinset_card_of_nodup p.simple.edges_nodup, Walk.length_edges] using
      Finset.card_le_card h
  obtain ⟨e, he⟩ := hn
  obtain ⟨⟨a, b⟩, rfl⟩ := e.exists_rep
  have ha : G.Adj a b := hE _ he
  let q : Piece G := ⟨a, b, ha.toWalk, ha.isPath_toWalk, ha.ne⟩
  have hq : ∀ e ∈ q.walk.edges, e ∈ E := by simp [q, he]
  obtain ⟨p, hp, hlen⟩ := Nat.findGreatest_spec (P := Good) (hbound q hq) ⟨q, hq, rfl⟩
  refine ⟨p, hp, fun p' hp' => ?_⟩
  rw [hlen]
  exact Nat.le_findGreatest (P := Good) (hbound p' hp') ⟨p', hp', rfl⟩

private lemma longest_end_incident {E : Finset (Sym2 V)} (hE : ∀ e ∈ E, e ∈ G.edgeSet)
    (hF : ForestIn G E) (p : Piece G) (hp : ∀ e ∈ p.walk.edges, e ∈ E)
    (hmax : ∀ q : Piece G, (∀ e ∈ q.walk.edges, e ∈ E) → q.walk.length ≤ p.walk.length)
    {e : Sym2 V} (he : e ∈ E) (hin : p.start ∈ e) : e ∈ p.walk.edges := by
  classical
  obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hin
  have h : G.Adj p.start w := hE _ he
  by_cases hw : w ∈ p.walk.support
  · by_contra he'
    let q := p.walk.takeUntil w hw
    have hq : (q.cons h.symm).IsCycle := by
      apply (Walk.cons_isCycle_iff _ _).mpr
      refine ⟨p.simple.takeUntil hw, ?_⟩
      rw [Sym2.eq_swap]
      exact fun hem => he' (p.walk.edges_takeUntil_subset_edges hw hem)
    apply hF _ _ hq
    intro f hf
    rw [Walk.edges_cons, List.mem_cons] at hf
    rcases hf with rfl | hf
    · rwa [Sym2.eq_swap]
    · exact hp _ (p.walk.edges_takeUntil_subset_edges hw hf)
  · let q : Piece G := ⟨w, p.finish, .cons h.symm p.walk, p.simple.cons hw,
      fun heq => hw (heq ▸ p.walk.end_mem_support)⟩
    have hq : ∀ f ∈ q.walk.edges, f ∈ E := by
      intro f hf
      change f ∈ s(w, p.start) :: p.walk.edges at hf
      rcases List.mem_cons.mp hf with rfl | hf
      · rwa [Sym2.eq_swap]
      · exact hp f hf
    have hh := hmax q hq
    change p.walk.length + 1 ≤ p.walk.length at hh
    omega

open scoped Classical in
private theorem forest_decomp (E : Finset (Sym2 V)) (hE : ∀ e ∈ E, e ∈ G.edgeSet)
    (hF : ForestIn G E) :
    ∃ (k : ℕ) (P : Fin k → Piece G), edgeBag P = E.val ∧
      ∀ v, endpointCount P v = degreeIn E v % 2 := by
  classical
  induction hcard : E.card using Nat.strongRec generalizing E with
  | ind n ih =>
    rcases E.eq_empty_or_nonempty with he | he
    · subst E
      exact ⟨0, Fin.elim0, by simp [edgeBag], by simp [endpointCount, endBag, degreeIn]⟩
    obtain ⟨p, hp, hmax⟩ := exists_longest E hE he
    let E' := E \ p.walk.edges.toFinset
    have hsub : E' ⊆ E := Finset.sdiff_subset
    have ht : E'.card < n := hcard ▸ sdiff_edges_card_lt p.not_nil hp
    obtain ⟨k, P, hP, hcount⟩ := ih _ ht E' (fun e he => hE e (hsub he))
      (fun a q hq hqe => hF a q hq (fun e he => hsub (hqe e he))) rfl
    have hsplit : E'.val + p.edges = E.val := sdiff_edges p.simple.isTrail hp
    refine ⟨k + 1, cons p P, by rw [edgeBag_cons, hP, add_comm, hsplit], ?_⟩
    have hz (v : V) (hin : v = p.start ∨ v = p.finish) : degreeIn E' v = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨he', hve⟩ := Finset.mem_filter.mp he
      have hnot := (Finset.mem_sdiff.mp he').2
      apply hnot
      apply List.mem_toFinset.mpr
      rcases hin with rfl | rfl
      · exact longest_end_incident hE hF p hp hmax (hsub he') hve
      · have hr : ∀ e ∈ p.reverse.walk.edges, e ∈ E := by simpa [Piece.reverse, Walk.edges_reverse] using hp
        have hm : ∀ q : Piece G, (∀ e ∈ q.walk.edges, e ∈ E) → q.walk.length ≤ p.reverse.walk.length := by
          simpa [Piece.reverse] using hmax
        simpa [Piece.reverse, Walk.edges_reverse] using longest_end_incident hE hF p.reverse hr hm (hsub he') hve
    intro v
    have h := congrArg (Multiset.countP (v ∈ ·)) hsplit
    simp only [Multiset.countP_add, ← degreeIn_eq_count] at h
    have hpar := walk_incidence_parity v p.walk
    have he (w : V) : endpointCount (cons p P) w = p.ends.count w + endpointCount P w := by
      simp [endpointCount, Multiset.count_add]
    rw [he, hcount]
    change degreeIn E' v + Multiset.countP (v ∈ ·) (p.walk.edges : Multiset (Sym2 V)) = degreeIn E v at h
    by_cases hin : v = p.start ∨ v = p.finish
    · have hzero := hz v hin
      have hone : p.ends.count v = 1 := by
        rcases hin with rfl | rfl <;> simp [Piece.ends, p.ne, p.ne.symm]
      change (Multiset.countP (v ∈ ·) (p.walk.edges : Multiset (Sym2 V))) % 2 = p.ends.count v % 2 at hpar
      omega
    · have hzero : p.ends.count v = 0 := by
        push Not at hin
        simp [Piece.ends, hin.1, hin.2]
      change (Multiset.countP (v ∈ ·) (p.walk.edges : Multiset (Sym2 V))) % 2 = p.ends.count v % 2 at hpar
      omega

open scoped Classical in
private theorem all_odd_decomp [Fintype V] (E : Finset (Sym2 V))
    (hE : ∀ e ∈ E, e ∈ G.edgeSet) (hodd : ∀ v, Odd (degreeIn E v)) :
    ∃ (k : ℕ) (P : Fin k → Piece G), edgeBag P = E.val ∧ ∀ v, endpointCount P v = 1 := by
  classical
  induction hcard : E.card using Nat.strongRec generalizing E with
  | ind n ih =>
    by_cases hF : ForestIn G E
    · obtain ⟨k, P, hP, hcount⟩ := forest_decomp E hE hF
      exact ⟨k, P, hP, fun v => (hcount v).trans (Nat.odd_iff.mp (hodd v))⟩
    unfold ForestIn at hF
    push Not at hF
    obtain ⟨a, p, hp, he⟩ := hF
    let E' := E \ p.edges.toFinset
    have hsub : E' ⊆ E := Finset.sdiff_subset
    have ht : E'.card < n := hcard ▸ sdiff_edges_card_lt hp.not_nil he
    have hsplit : E'.val + p.edges = E.val := sdiff_edges hp.isTrail he
    have ho (v : V) : Odd (degreeIn E' v) := by
      have heq := congrArg (Multiset.countP (v ∈ ·)) hsplit
      simp only [Multiset.countP_add, ← degreeIn_eq_count] at heq
      have hmod := walk_incidence_parity v p
      simp only [Multiset.count_add, Multiset.count_singleton] at hmod
      have heven : ((if v = a then 1 else 0) + (if v = a then 1 else 0)) % 2 = 0 := by
        split <;> decide
      have hv := Nat.odd_iff.mp (hodd v)
      apply Nat.odd_iff.mpr
      omega
    obtain ⟨k, P, hP, hcount⟩ := ih _ ht E' (fun e he => hE e (hsub he)) ho rfl
    have hdis (e : Sym2 V) (hem : e ∈ p.edges) : e ∉ edgeBag P := by
      rw [hP]
      intro he'
      exact (Finset.mem_sdiff.mp he').2 (List.mem_toFinset.mpr hem)
    obtain ⟨Q, hQ, hQend⟩ := absorb_closed_trail P p hp.isTrail (hP ▸ E'.nodup) hdis hcount
    refine ⟨k, Q, by rw [hQ, hP, hsplit], ?_⟩
    intro v
    simpa [endpointCount, hQend] using hcount v

open scoped Classical in
/-- An all-odd graph decomposes into exactly `|V| / 2` nonempty simple paths,
with each vertex an endpoint exactly once. -/
theorem exists_decomposition_of_odd [Fintype V] (G : SimpleGraph V) (hodd : ∀ v, Odd (G.degree v)) :
    ∃ (k : ℕ) (P : Fin k → Piece G), IsDecomposition P ∧ 2 * k = Fintype.card V ∧
      ∀ v, endpointCount P v = 1 := by
  classical
  obtain ⟨k, P, hP, hcount⟩ := all_odd_decomp G.edgeFinset (fun e he => G.mem_edgeFinset.mp he)
    (fun v => (degreeIn_edges G v).symm ▸ hodd v)
  refine ⟨k, P, hP, ?_, hcount⟩
  simpa [hcount] using (sum_endpointCount P).symm

end Erdos184.Paths
