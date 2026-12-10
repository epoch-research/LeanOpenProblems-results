import Submission.CFSTypes

/-! # A short-boundary chunk in a graph of bounded circumference

This is the unweighted specialization of the shared `SCSeparatorChunk` argument.
We explore the graph with a simple path as a boundary for the unexplored set.
When deleting the next pivot from a connected unexplored set, any far contact
with the path would close a long cycle. Thus at most `L + 1` boundary vertices
need to be kept. Across a disconnected cut we can instead shrink the set
without changing its boundary path.
-/

namespace EG.CFS.Avg

variable {V : Type*} [DecidableEq V]

/-- All simple cycles have at most `L` vertices. -/
def ShortCycles (E : Finset (Sym2 V)) (L : ℕ) : Prop :=
  ∀ l : List V, l.Nodup → 3 ≤ l.length → cycEdges l ⊆ E → l.length ≤ L

/-- The outside neighbours of `S` within `X`. -/
noncomputable def boundary (E : Finset (Sym2 V)) (X S : Finset V) : Finset V := by
  classical
  exact (X \ S).filter (fun b ↦ ∃ a ∈ S, adj E a b)

@[simp] theorem mem_boundary {E : Finset (Sym2 V)} {X S : Finset V} {b : V} :
    b ∈ boundary E X S ↔ b ∈ X ∧ b ∉ S ∧ ∃ a ∈ S, adj E a b := by
  classical
  simp [boundary, and_assoc]

omit [DecidableEq V] in
private theorem adj_flip {E : Finset (Sym2 V)} {a b : V} (h : adj E a b) : adj E b a := by
  simpa only [adj, Sym2.eq_swap (a := b) (b := a)] using h

private theorem chain_edges {E : Finset (Sym2 V)} {p : List V} (hp : p.IsChain (adj E)) :
    pathEdges p ⊆ E := by
  induction p using List.twoStepInduction with
  | nil => simp [pathEdges]
  | singleton => simp [pathEdges]
  | cons_cons a b t _ ih =>
    rw [pathEdges, Finset.insert_subset_iff]
    exact ⟨hp.rel, ih b hp.tail⟩

/-- `a` can reach the pivot `x` by a simple path inside `A`. -/
private def Seen (E : Finset (Sym2 V)) (A : Finset V) (x a : V) : Prop :=
  ∃ t : List V, (a :: t).getLast? = some x ∧ (a :: t).IsChain (adj E) ∧
    (a :: t).Nodup ∧ ∀ z ∈ a :: t, z ∈ A

omit [DecidableEq V] in
private theorem seen_self {E : Finset (Sym2 V)} {A : Finset V} {x : V} (hx : x ∈ A) :
    Seen E A x x := ⟨[], rfl, .singleton _, by simp, by simpa⟩

omit [DecidableEq V] in
private theorem seen_step {E : Finset (Sym2 V)} {A : Finset V} {x a b : V}
    (ha : Seen E A x a) (hb : b ∈ A) (hab : adj E a b) : Seen E A x b := by
  obtain ⟨t, ht, hc, hn, hm⟩ := ha
  by_cases h : b ∈ a :: t
  · obtain ⟨u, v, he⟩ := List.append_of_mem h
    have hs : (b :: v) <:+ (a :: t) := ⟨u, he.symm⟩
    refine ⟨v, ?_, hc.suffix hs, hn.sublist hs.sublist, fun z hz ↦ hm z (hs.subset hz)⟩
    simpa only [he, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] using ht
  · exact ⟨a :: t, ht, .cons_cons (adj_flip hab) hc, List.nodup_cons.mpr ⟨h, hn⟩,
      by simpa only [List.forall_mem_cons] using And.intro hb hm⟩

omit [DecidableEq V] in
private theorem attach_suffix {E : Finset (Sym2 V)} {A : Finset V} (hne : A.Nonempty)
    {p : List V} (hc : p.IsChain (adj E)) :
    ∃ x ∈ A, ∃ s : List V, s <:+ p ∧ (x :: s).IsChain (adj E) ∧
      ∀ b ∈ p, (∃ a ∈ A, adj E a b) → b ∈ s := by
  induction p with
  | nil =>
    obtain ⟨x,hx⟩ := hne
    exact ⟨x, hx, [], List.suffix_rfl, .singleton _, by simp⟩
  | cons c p ih =>
    by_cases h : ∃ x ∈ A, adj E x c
    · obtain ⟨x,hx,he⟩ := h
      exact ⟨x, hx, c :: p, List.suffix_rfl, .cons_cons he hc, fun _ hb _ ↦ hb⟩
    · obtain ⟨x,hx,s,hs,hc',hb⟩ := ih hc.tail
      refine ⟨x, hx, s, hs.trans (List.suffix_cons _ _), hc', ?_⟩
      intro b hmem ha
      rcases List.mem_cons.mp hmem with rfl|hmem
      · contradiction
      · exact hb b hmem ha

/-- An edge to `b` on the spine closes a cycle through `x`, `b`, and `a`. -/
private theorem near_contact {E : Finset (Sym2 V)} {A : Finset V} {x a b : V}
    {s : List V} {L : ℕ} (hcirc : ShortCycles E L)
    (hc : (x :: s).IsChain (adj E)) (hn : (x :: s).Nodup)
    (haway : ∀ z ∈ s, z ∉ A) (ha : Seen E A x a) (hne : a ≠ x)
    (hb : b ∈ s) (hab : adj E a b) : b ∈ (x :: s).take (L+1) := by
  obtain ⟨u,v,rfl⟩ := List.append_of_mem hb
  obtain ⟨t, ht, htc, htn, htm⟩ := ha
  have hlast : t.getLast? = some x := by
    cases t with
    | nil => simp at ht; contradiction
    | cons z t => exact ht
  obtain ⟨m,rfl⟩ := List.getLast?_eq_some_iff.mp hlast
  let p := x :: (u ++ [b])
  let r := a :: m
  have hp : p <+: x :: (u ++ b :: v) := ⟨v, by simp [p]⟩
  have ht' : (r ++ [x]).Nodup := htn
  have hc' : (r ++ [x]).IsChain (adj E) := htc
  have hmA : ∀ z ∈ r, z ∈ A := fun z hz ↦ htm z (List.mem_append_left [x] hz : z ∈ r ++ [x])
  have hdn : (p ++ r).Nodup := by
    apply (hn.sublist hp.sublist).append ht'.of_append_left
    intro z hz hz'
    rcases List.mem_cons.mp hz with rfl|hz
    · exact ht'.disjoint hz' (by simp)
    · exact haway z (by simpa using (List.mem_append_left v hz : z ∈ (u ++ [b]) ++ v)) (hmA z hz')
  have hclosed : ((p ++ r) ++ [x]).IsChain (adj E) := by
    rw [List.append_assoc]
    apply (hc.prefix hp).append hc'
    have hpLast : p.getLast? = some b := List.getLast?_concat (l := x :: u)
    simpa [hpLast, r] using adj_flip hab
  have hedges : cycEdges (p ++ r) ⊆ E := chain_edges (p := (p ++ r) ++ [x]) hclosed
  have hlen := hcirc (p ++ r) hdn (by simp [p,r]; omega) hedges
  have hu : u.length + 2 ≤ L := by simp [p,r] at hlen; omega
  have hple : p.length ≤ L+1 := by simp [p]; omega
  have hpTake := List.prefix_take_iff.mpr ⟨hp, hple⟩
  exact hpTake.subset (by simp [p])

private structure Frame (E : Finset (Sym2 V)) (X A : Finset V) (p : List V) (L : ℕ) : Prop where
  sub : A ⊆ X
  away : ∀ a ∈ A, a ∉ p
  chain : p.IsChain (adj E)
  nodup : p.Nodup
  short : p.length ≤ L+1
  closed : ∀ a ∈ A, ∀ b ∈ X, adj E a b → b ∈ A ∨ b ∈ p

omit [DecidableEq V] in
private theorem Frame.cut {E : Finset (Sym2 V)} {X A B : Finset V} {p : List V} {L : ℕ}
    (hf : Frame E X A p L) (hBA : B ⊆ A) (hcut : ∀ a ∈ B, ∀ b ∈ A, adj E a b → b ∈ B) :
    Frame E X B p L := by
  refine ⟨hBA.trans hf.sub, fun a ha ↦ hf.away a (hBA ha), hf.chain, hf.nodup, hf.short, ?_⟩
  intro a ha b hb hab
  exact (hf.closed a (hBA ha) b hb hab).imp (fun hbA ↦ hcut a ha b hbA hab) id

private theorem Frame.pivot {E : Finset (Sym2 V)} {X A : Finset V} {p s : List V} {L : ℕ}
    (hcirc : ShortCycles E L)
    (hf : Frame E X A p L) {x : V} (hx : x ∈ A) (hs : s <:+ p) (hc : (x :: s).IsChain (adj E))
    (hkeep : ∀ b ∈ p, (∃ a ∈ A, adj E a b) → b ∈ s) (hall : ∀ a ∈ A, Seen E A x a) :
    Frame E X (A.erase x) ((x :: s).take (L+1)) L := by
  have haway : ∀ z ∈ s, z ∉ A := fun z hz hA ↦ hf.away z hA (hs.subset hz)
  have hn : (x :: s).Nodup := List.nodup_cons.mpr
    ⟨fun h ↦ haway x h hx, hf.nodup.sublist hs.sublist⟩
  refine ⟨(Finset.erase_subset _ _).trans hf.sub, ?_, hc.take _,
    hn.sublist (List.take_sublist _ _), by simp, ?_⟩
  · intro z hz hmem
    have h := (List.take_sublist _ _).subset hmem
    rcases List.mem_cons.mp h with he|hs'
    · exact (Finset.mem_erase.mp hz).1 he
    · exact haway z hs' (Finset.mem_erase.mp hz).2
  · intro a ha b hb hab
    obtain ⟨hax, haA⟩ := Finset.mem_erase.mp ha
    rcases hf.closed a haA b hb hab with hbA|hbp
    · by_cases h : b = x
      · subst b; exact Or.inr (by simp)
      · exact Or.inl (Finset.mem_erase.mpr ⟨h,hbA⟩)
    · exact Or.inr (near_contact hcirc hc hn haway (hall a haA) hax (hkeep b hbp ⟨a,haA,hab⟩) hab)

/-- Peel between `q` and `2*q` vertices, with at most `L+1` outside neighbours. -/
theorem short_boundary_chunk (E : Finset (Sym2 V)) (X : Finset V) (L q : ℕ)
    (hq : 0 < q) (hw : q ≤ X.card) (hcirc : ShortCycles E L) :
    ∃ S ⊆ X, q ≤ S.card ∧ S.card ≤ 2*q ∧ (boundary E X S).card ≤ L+1 := by
  classical
  suffices aux : ∀ A : Finset V, ∀ p : List V, Frame E X A p L → q ≤ A.card →
      ∃ S ⊆ X, q ≤ S.card ∧ S.card ≤ 2*q ∧ (boundary E X S).card ≤ L+1 by
    exact aux X [] ⟨Finset.Subset.rfl, by simp, .nil, by simp, by simp, fun _ _ _ hb _ ↦ Or.inl hb⟩ hw
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro p hf hqA
    by_cases hsmall : A.card ≤ 2*q
    · refine ⟨A, hf.sub, hqA, hsmall, ?_⟩
      have hsub : boundary E X A ⊆ p.toFinset := by
        intro b hb
        obtain ⟨hbX,hbA,a,ha,hab⟩ := mem_boundary.mp hb
        exact List.mem_toFinset.mpr ((hf.closed a ha b hbX hab).resolve_left hbA)
      exact (Finset.card_le_card hsub).trans (p.toFinset_card_le.trans hf.short)
    have hne := Finset.card_pos.mp (hq.trans_le hqA)
    obtain ⟨x,hx,s,hs,hc,hkeep⟩ := attach_suffix hne hf.chain
    let R := A.filter (Seen E A x)
    have hxR : x ∈ R := Finset.mem_filter.mpr ⟨hx,seen_self hx⟩
    have hRA : R ⊆ A := Finset.filter_subset _ _
    by_cases he : R = A
    · have hall : ∀ a ∈ A, Seen E A x a := by
        intro a ha
        exact (Finset.mem_filter.mp (he.symm ▸ ha : a ∈ R)).2
      apply ih _ (Finset.erase_ssubset hx) _ (hf.pivot hcirc hx hs hc hkeep hall)
      have := Finset.pred_card_le_card_erase (s := A) (a := x)
      omega
    · have hcut : ∀ a ∈ R, ∀ b ∈ A, adj E a b → b ∈ R := by
        intro a ha b hb hab
        exact Finset.mem_filter.mpr ⟨hb,seen_step (Finset.mem_filter.mp ha).2 hb hab⟩
      by_cases hr : q ≤ R.card
      · exact ih R (Finset.ssubset_iff_subset_ne.mpr ⟨hRA,he⟩) p (hf.cut hRA hcut) hr
      · have hcut' : ∀ a ∈ A \ R, ∀ b ∈ A, adj E a b → b ∈ A \ R := by
          intro a ha b hb hab
          exact Finset.mem_sdiff.mpr ⟨hb,fun hbR ↦ (Finset.mem_sdiff.mp ha).2
            (hcut b hbR a (Finset.mem_sdiff.mp ha).1 (adj_flip hab))⟩
        apply ih _ (Finset.sdiff_ssubset hRA ⟨x,hxR⟩) p (hf.cut Finset.sdiff_subset hcut')
        have := Finset.card_sdiff_add_card_eq_card hRA
        omega

end EG.CFS.Avg
