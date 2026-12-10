import Submission.EGBase

/-! # Peeling a prescribed weight in a graph of bounded circumference

A candidate set has its outside neighbourhood on a short path. We shrink a large
candidate across an anticomplete cut, or delete one vertex of a connected candidate
and add it to the path. A long-range contact with the path would close a long cycle.
The shrinking stops with between `q` and `2*q` distinguished vertices.
-/

namespace EG.SC

variable {V : Type*} [DecidableEq V]

/-- The neighbours outside `S` in the ambient set `X`. -/
noncomputable def outerBoundary (E : Finset (Sym2 V)) (X S : Finset V) : Finset V := by
  classical
  exact (X \ S).filter (fun b ↦ ∃ a ∈ S, adj E a b)

@[simp] theorem mem_outerBoundary {E : Finset (Sym2 V)} {X S : Finset V} {b : V} :
    b ∈ outerBoundary E X S ↔ b ∈ X ∧ b ∉ S ∧ ∃ a ∈ S, adj E a b := by
  classical
  simp [outerBoundary, and_assoc]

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

/-- A simple path in `A` from `a` back to the pivot `x`. -/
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
/-- Walk towards the old end of a path until the first contact with `A`, or discard
all of the path if it has no contact. This keeps every boundary vertex on the suffix. -/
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

/-- A contact `a-b`, with `a` in the component of `x` and `b` on the spine after
`x`, closes the two paths into a simple cycle. Thus `b` lies in the short window. -/
private theorem near_contact {E : Finset (Sym2 V)} {A : Finset V} {x a b : V}
    {s : List V} {L : ℕ}
    (hcirc : ∀ l : List V, l.Nodup → 3 ≤ l.length → cycEdges l ⊆ E → l.length ≤ L)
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
  have hedges : cycEdges (p ++ r) ⊆ E := by
    exact chain_edges (p := (p ++ r) ++ [x]) hclosed
  have hlen := hcirc (p ++ r) hdn (by simp [p,r]; omega) hedges
  have hu : u.length + 2 ≤ L := by simp [p,r] at hlen; omega
  have hple : p.length ≤ L+1 := by simp [p]; omega
  have hpTake : p <+: (x :: (u ++ b :: v)).take (L+1) := by
    exact List.prefix_take_iff.mpr ⟨hp, hple⟩
  exact hpTake.subset (by simp [p])

/-- The complement and the chunk partition the marked vertices of the ambient set. -/
theorem card_marked_split {S X : Finset V} (Y : Finset V) (hS : S ⊆ X) :
    ((X \ S) ∩ Y).card + (S ∩ Y).card = (X ∩ Y).card := by
  have he : (X \ S) ∩ Y = (X ∩ Y) \ (S ∩ Y) := by
    ext z
    simp only [Finset.mem_inter, Finset.mem_sdiff]
    tauto
  rw [he]
  exact Finset.card_sdiff_add_card_eq_card (Finset.inter_subset_inter_right hS)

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
    (hcirc : ∀ l : List V, l.Nodup → 3 ≤ l.length → cycEdges l ⊆ E → l.length ≤ L)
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

/-- One peel: find between `q` and `2*q` distinguished vertices in a subset whose
outside neighbourhood has at most `L+1` vertices. No connectedness, simplicity, or
cover hypothesis is required. -/
theorem weighted_chunk (E : Finset (Sym2 V)) (X Y : Finset V) (L q : ℕ)
    (hq : 0 < q) (hw : q ≤ (X ∩ Y).card)
    (hcirc : ∀ l : List V, l.Nodup → 3 ≤ l.length → cycEdges l ⊆ E → l.length ≤ L) :
    ∃ S ⊆ X, q ≤ (S ∩ Y).card ∧ (S ∩ Y).card ≤ 2*q ∧ (outerBoundary E X S).card ≤ L+1 := by
  classical
  suffices aux : ∀ A : Finset V, ∀ p : List V, Frame E X A p L → q ≤ (A ∩ Y).card →
      ∃ S ⊆ X, q ≤ (S ∩ Y).card ∧ (S ∩ Y).card ≤ 2*q ∧ (outerBoundary E X S).card ≤ L+1 by
    exact aux X [] ⟨Finset.Subset.rfl, by simp, .nil, by simp, by simp, fun _ _ _ hb _ ↦ Or.inl hb⟩ hw
  intro A
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    intro p hf hqA
    by_cases hsmall : (A ∩ Y).card ≤ 2*q
    · refine ⟨A, hf.sub, hqA, hsmall, ?_⟩
      have hsub : outerBoundary E X A ⊆ p.toFinset := by
        intro b hb
        obtain ⟨hbX,hbA,a,ha,hab⟩ := mem_outerBoundary.mp hb
        exact List.mem_toFinset.mpr ((hf.closed a ha b hbX hab).resolve_left hbA)
      exact (Finset.card_le_card hsub).trans (p.toFinset_card_le.trans hf.short)
    have hne : A.Nonempty :=
      (Finset.card_pos.mp (hq.trans_le hqA)).mono Finset.inter_subset_left
    obtain ⟨x,hx,s,hs,hc,hkeep⟩ := attach_suffix hne hf.chain
    let R := A.filter (Seen E A x)
    have hxR : x ∈ R := Finset.mem_filter.mpr ⟨hx,seen_self hx⟩
    have hRA : R ⊆ A := Finset.filter_subset _ _
    by_cases he : R = A
    · have hall : ∀ a ∈ A, Seen E A x a := by
        intro a ha
        exact (Finset.mem_filter.mp (he.symm ▸ ha : a ∈ R)).2
      apply ih _ (Finset.erase_ssubset hx) _ (hf.pivot hcirc hx hs hc hkeep hall)
      rw [Finset.erase_inter]
      have := Finset.pred_card_le_card_erase (s := A ∩ Y) (a := x)
      omega
    · have hcut : ∀ a ∈ R, ∀ b ∈ A, adj E a b → b ∈ R := by
        intro a ha b hb hab
        exact Finset.mem_filter.mpr ⟨hb,seen_step (Finset.mem_filter.mp ha).2 hb hab⟩
      by_cases hr : q ≤ (R ∩ Y).card
      · exact ih R (Finset.ssubset_iff_subset_ne.mpr ⟨hRA,he⟩) p (hf.cut hRA hcut) hr
      · have hcut' : ∀ a ∈ A \ R, ∀ b ∈ A, adj E a b → b ∈ A \ R := by
          intro a ha b hb hab
          exact Finset.mem_sdiff.mpr ⟨hb,fun hbR ↦ (Finset.mem_sdiff.mp ha).2
            (hcut b hbR a (Finset.mem_sdiff.mp ha).1 (adj_flip hab))⟩
        apply ih _ (Finset.sdiff_ssubset hRA ⟨x,hxR⟩) p (hf.cut Finset.sdiff_subset hcut')
        have := card_marked_split Y hRA
        omega

end EG.SC
