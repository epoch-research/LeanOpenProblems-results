import Submission.JourneyDefs
import Submission.Pack184Channels

/-! # A simple return chain of full ordered core pairs

Read the edges of the main path from its last vertex back to its first.
Consecutive core visits are separated by at most one exterior vertex. If
those visits change cores, their connecting word witnesses a completed test.
-/

namespace EG184.Routing.FindJourney

variable {V I : Type*} [Fintype I]
variable {C : I → Finset V} {E : Finset (Sym2 V)} {U bad : Finset V}
  {H : I → Col → Finset (Sym2 V)} {B : Batch I V} {s : ℕ}

abbrev Full (B : Batch I V) (N : ℕ) (i j : I) : Prop := (B (i,j)).card = 4096 * N

theorem mem_scope {x : V} : x ∈ scope C ↔ ∃ i, x ∈ C i := by
  classical
  simp [scope]

private theorem main_edge {e : Sym2 V} (he : e ∈ mainNet E C H B bad) :
    e ∈ E ∧ (∃ x ∈ e, x ∈ scope C) ∧ e ∉ batchEdges B ∧ (∀ x ∈ e, x ∉ bad) := by
  classical
  obtain ⟨hi, hn⟩ := Finset.mem_sdiff.mp he
  obtain ⟨he', ht⟩ := Finset.mem_filter.mp hi
  exact ⟨he', ht, fun h ↦ hn (Finset.mem_union_left _ (Finset.mem_union_right _ h)),
    fun x hx hb ↦ hn (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he', x, hx, hb⟩))⟩

/-- A channel has no isolated entry in its word. -/
private theorem has_edge {ij : I × I} {p : List V} (hc : channel C ij p) {x : V} (hx : x ∈ p) :
    ∃ e ∈ footprint p, x ∈ e := by
  classical
  obtain ⟨_, a, _, b, _, rfl | ⟨z, _, rfl⟩⟩ := hc
  · simpa [footprint, edges, Sym2.mem_iff] using hx
  · simpa [footprint, edges, Finset.exists_mem_insert, Sym2.mem_iff, or_assoc] using hx

private theorem crossing {i j : I} {p : List V} (pack : Packed C E U B bad s)
    (hc : i ≠ j → channel C (i,j) p) (he : footprint p ⊆ mainNet E C H B bad) :
    Relation.ReflTransGen (Full B U.card) i j := by
  classical
  by_cases hij : i = j
  · subst j; exact .refl
  apply Relation.ReflTransGen.single
  apply pack.rich (i,j) p (hc hij) (fun _ h ↦ (main_edge (he h)).1)
  · exact Finset.disjoint_left.mpr fun _ h ↦ (main_edge (he h)).2.2.1
  · intro x hx
    obtain ⟨e, h, hx⟩ := has_edge (hc hij) hx
    exact (main_edge (he h)).2.2.2 x hx

/-- Edges in the order in which we will traverse each consecutive pair. -/
private theorem backward_edges {F : Finset (Sym2 V)} {p : List V} (hp : footprint p ⊆ F) :
    p.IsChain (fun a b ↦ s(b,a) ∈ F) := by
  classical
  induction p with
  | nil => exact .nil
  | cons a l ih =>
    cases l with
    | nil => exact .singleton _
    | cons b l =>
      simp only [footprint, edges, List.toFinset_cons, Finset.insert_subset_iff] at hp
      exact .cons_cons (Sym2.eq_swap ▸ hp.1) (ih hp.2)

/-- Scan from the end: solve the suffix first, then return across one
core-to-core transition (or stay at the same core). -/
private theorem back_reachable (pack : Packed C E U B bad s)
    (hd : Pairwise fun i j ↦ Disjoint (C i) (C j)) {j : I} {y : V} (hy : y ∈ C j)
    {a : V} (t : List V) {i : I} (ha : a ∈ C i) (hl : (a :: t).getLast? = some y)
    (hm : (a :: t).IsChain (fun v w ↦ s(w,v) ∈ mainNet E C H B bad)) :
    Relation.ReflTransGen (Full B U.card) j i := by
  classical
  cases t with
  | nil =>
    obtain rfl : a = y := Option.some.inj hl
    by_cases hji : j = i
    · subst i; exact .refl
    · exact (Finset.disjoint_left.mp (hd hji) hy ha).elim
  | cons b t =>
    by_cases hb : b ∈ scope C
    · obtain ⟨k, hk⟩ := mem_scope.mp hb
      apply (back_reachable pack hd hy t hk (List.getLast?_cons_cons.symm.trans hl) hm.tail).trans
      apply crossing (H := H) (p := [b,a]) pack (fun h ↦ ⟨h, b, hk, a, ha, Or.inl rfl⟩)
      simpa [footprint, edges] using hm.rel
    · cases t with
      | nil =>
        obtain rfl : b = y := Option.some.inj hl
        exact (hb (mem_scope.mpr ⟨j, hy⟩)).elim
      | cons c t =>
        have he : s(c,b) ∈ mainNet E C H B bad := hm.tail.rel
        obtain ⟨v, hv, hvS⟩ := (main_edge he).2.1
        have hc : c ∈ scope C := by
          rcases Sym2.mem_iff.mp hv with rfl | rfl
          · exact hvS
          · exact (hb hvS).elim
        obtain ⟨k, hk⟩ := mem_scope.mp hc
        apply (back_reachable pack hd hy t hk (by simpa only [List.getLast?_cons_cons] using hl)
          hm.tail.tail).trans
        apply crossing (H := H) (p := [c,b,a]) pack (fun h ↦ ⟨h, c, hk, a, ha, Or.inr ⟨b, hb, rfl⟩⟩)
        simpa [footprint, edges, Finset.insert_subset_iff] using And.intro he hm.rel
termination_by t.length

omit [Fintype I] in
/-- Prepending a repeated index only requires keeping the suffix beginning
at its old occurrence. In particular no symmetry of the relation is needed. -/
private theorem simple_chain {R : I → I → Prop} {i j : I} (h : Relation.ReflTransGen R i j) :
    ∃ t : List I, (i :: t).Nodup ∧ (i :: t).IsChain R ∧ (i :: t).getLast? = some j := by
  classical
  refine Relation.ReflTransGen.head_induction_on h ?_ ?_
  · exact ⟨[], List.nodup_singleton _, .singleton _, rfl⟩
  · intro a b hab _ ih
    obtain ⟨t, hn, hc, hl⟩ := ih
    by_cases ha : a ∈ b :: t
    · obtain ⟨l, r, he⟩ := List.append_of_mem ha
      rw [he] at hn hc hl
      exact ⟨r, hn.of_append_right, hc.right_of_append,
        (List.getLast?_append_of_ne_nil l (List.cons_ne_nil _ _)).symm.trans hl⟩
    · exact ⟨b :: t, List.nodup_cons.mpr ⟨ha, hn⟩, .cons_cons hab hc, List.getLast?_cons_cons.trans hl⟩

/-- The ordered indices run from the **last** main-path terminal to the first. -/
theorem return_chain (pack : Packed C E U B bad s) (hd : Pairwise fun i j ↦ Disjoint (C i) (C j))
    {p : List V} (hm : footprint p ⊆ mainNet E C H B bad) {x y : V} {i j : I}
    (hx : x ∈ C i) (hy : y ∈ C j) (hl : p.getLast? = some x) (hh : p.head? = some y) :
    ∃ t : List I, (i :: t).Nodup ∧ (i :: t).IsChain (Full B U.card) ∧ (i :: t).getLast? = some j := by
  obtain ⟨l, rfl⟩ := List.head?_eq_some_iff.mp hh
  exact simple_chain (back_reachable pack hd hx l hy hl (backward_edges hm))

end EG184.Routing.FindJourney
