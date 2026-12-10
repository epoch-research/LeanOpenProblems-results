import FormalConjecturesUtil

/-! # Rooted tree schedules for the Erdős–Sós counting argument

A schedule records each edge of a growing rooted tree as a pair
(parent, new child). Rerooting the tree at any of its vertices gives
a new schedule. This moves exactly one parent slot from the old root
to the new root in the multiset of parent labels.
-/

namespace Erdos548.Scan
universe u
variable {α : Type u}

/-- Vertex labels listed in their order of insertion. -/
def nodes (r : α) (L : List (α × α)) : List α := r :: L.map Prod.snd

/-- A list of edges in parent-before-child order, building a tree from root `r`. -/
inductive Valid (r : α) : List (α × α) → Prop where
  | nil : Valid r []
  | snoc {L : List (α × α)} {p c : α} :
    Valid r L → p ∈ nodes r L → c ∉ nodes r L → Valid r (L ++ [(p,c)])

@[simp] theorem nodes_nil (r : α) : nodes r [] = [r] := rfl

@[simp] theorem nodes_cons (r p c : α) (L : List (α × α)) :
    nodes r ((p,c)::L) = r :: nodes c L := rfl

@[simp] theorem nodes_snoc (r p c : α) (L : List (α × α)) :
    nodes r (L ++ [(p,c)]) = nodes r L ++ [c] := by simp [nodes]

theorem Valid.nodup {r : α} {L : List (α × α)} (h : Valid r L) : (nodes r L).Nodup := by
  induction h with
  | nil => simp
  | @snoc L p c h hp hc ih =>
      rw [nodes_snoc, List.nodup_append]
      refine ⟨ih, by simp, ?_⟩
      rintro a ha b hb hab
      have : b = c := by simpa using hb
      exact hc ((hab.trans this) ▸ ha)

/-- Prepend a fresh root with an edge to the old root. -/
theorem Valid.prepend {p : α} {M : List (α × α)} (h : Valid p M) (c : α)
    (hc : c ∉ nodes p M) : Valid c ((c,p)::M) := by
  induction h with
  | nil =>
      have hcp : p ≠ c := by simpa [ne_comm] using hc
      exact .snoc .nil (by simp) (by simpa using hcp)
  | @snoc L q d h hq hd ih =>
      simp only [nodes_snoc, List.mem_append, List.mem_singleton, not_or] at hc
      exact Valid.snoc (ih hc.1) (by simp [hq])
        (by simp [hd, Ne.symm hc.2])

/-- Reorient a growing tree at a new root. All old parent slots are preserved
except one slot lost at the old root and gained at the new root. -/
theorem Valid.reroot {r : α} {L : List (α × α)} (h : Valid r L) (z : α)
    (hz : z ∈ nodes r L) :
    ∃ M : List (α × α), Valid z M ∧ (nodes z M).Perm (nodes r L) ∧
      (r :: M.map Prod.fst).Perm (z :: L.map Prod.fst) ∧
      ∀ e ∈ M, e ∈ L ∨ e.swap ∈ L := by
  induction h generalizing z with
  | nil =>
      have hz' : z = r := by simpa using hz
      subst z
      exact ⟨[], .nil, .rfl, .rfl, by simp⟩
  | @snoc L p c h hp hc ih =>
      simp only [nodes_snoc, List.mem_append, List.mem_singleton] at hz
      rcases hz with hz | hzc
      · obtain ⟨M, hM, hnodes, hslots, hE⟩ := ih z hz
        refine ⟨M ++ [(p,c)], .snoc hM (hnodes.mem_iff.mpr hp) (fun h => hc (hnodes.mem_iff.mp h)), ?_, ?_, ?_⟩
        · simp only [nodes_snoc]; exact hnodes.append_right _
        · simpa using hslots.append_right [p]
        · intro e he
          simp only [List.mem_append, List.mem_singleton] at he ⊢
          rcases he with he | rfl
          · exact (hE e he).imp Or.inl Or.inl
          · exact Or.inl (Or.inr rfl)
      · subst z
        obtain ⟨M, hM, hnodes, hslots, hE⟩ := ih p hp
        refine ⟨(c,p)::M, hM.prepend c (fun h => hc (hnodes.mem_iff.mp h)), ?_, ?_, ?_⟩
        · simp only [nodes_cons, nodes_snoc]
          exact (hnodes.cons c).trans (List.perm_append_comm (l₁ := [c]) (l₂ := nodes r L))
        · simp only [List.map_cons, List.map_append]
          exact (List.Perm.swap ..).trans <| (hslots.cons c).trans <|
            (List.perm_append_comm (l₁ := [p]) (l₂ := L.map Prod.fst)).cons c
        · intro e he
          rcases List.mem_cons.mp he with rfl | he
          · right; simp
          · exact (hE e he).imp (fun h => List.mem_append_left _ h) (fun h => List.mem_append_left _ h)

/-- Every earlier part is a valid tree schedule. -/
theorem Valid.take {r : α} {L : List (α × α)} (h : Valid r L) (i : ℕ) :
    Valid r (L.take i) := by
  induction h with
  | nil => simp [Valid.nil]
  | @snoc L p c h hp hc ih =>
      by_cases hi : i ≤ L.length
      · simpa only [List.take_append_of_le_length hi] using ih
      · have hi' : (L ++ [(p,c)]).length ≤ i := by simp; omega
        rw [List.take_of_length_le hi']
        exact .snoc h hp hc

/-- The next edge has an earlier parent and a fresh child. -/
theorem Valid.step {r : α} {L : List (α × α)} (h : Valid r L) (i : ℕ) (hi : i < L.length) :
    L[i].1 ∈ nodes r (L.take i) ∧ L[i].2 ∉ nodes r (L.take i) := by
  induction h with
  | nil => simp at hi
  | @snoc L p c h hp hc ih =>
      by_cases hlt : i < L.length
      · simpa only [List.getElem_append_left hlt, List.take_append_of_le_length hlt.le] using ih hlt
      · have heq : i = L.length := by simp at hi; omega
        subst i
        simpa using And.intro hp hc

/-- Distinct slot identifiers, with the same list of labels, can look up their
matched slots by a function. -/
private theorem reindex_map_eq {ι : Type*} (p : ι → α) {new old : List ι} (hn : new.Nodup)
    (he : new.map p = old.map p) :
    ∃ f : ι → ι, new.map f = old ∧ ∀ t ∈ new, p (f t) = p t := by
  classical
  induction new generalizing old with
  | nil =>
      cases old with
      | nil => exact ⟨id, rfl, by simp⟩
      | cons t ts => simp at he
  | cons t ts ih =>
      cases old with
      | nil => simp at he
      | cons s ss =>
          obtain ⟨hhead, htail⟩ := List.cons.inj he
          obtain ⟨f, hlist, hpar⟩ := ih hn.of_cons htail
          let g := fun u => if u = t then s else f u
          have hneq (u) (hu : u ∈ ts) : u ≠ t := fun e => (List.nodup_cons.mp hn).1 (e ▸ hu)
          have hg (u) (hu : u ∈ ts) : g u = f u := if_neg (hneq u hu)
          refine ⟨g, ?_, ?_⟩
          · rw [List.map_cons, List.map_congr_left hg, hlist]; simp [g]
          · intro u hu
            rcases List.mem_cons.mp hu with rfl | hu
            · simpa [g] using hhead.symm
            · simpa only [hg u hu] using hpar u hu

/-- Reindex slots across an arbitrary permutation of a list of labels. -/
theorem reindex_of_perm {ι : Type*} (p : ι → α) {new old : List ι} (hn : new.Nodup)
    (he : (new.map p).Perm (old.map p)) :
    ∃ f : ι → ι, (new.map f).Perm old ∧ ∀ t ∈ new, p (f t) = p t := by
  obtain ⟨old', hmap, hperm⟩ : Relation.Comp (· = List.map p ·) List.Perm (new.map p) old := by
    simpa only [List.eq_map_comp_perm] using he
  obtain ⟨f, hlist, hpar⟩ := reindex_map_eq p hn hmap
  exact ⟨f, hlist ▸ hperm, hpar⟩

/-- Fixed output schedule and slot reindexing for a prefix ending at a mark.
The last displayed child `w` has an edge from `r` rather than its nominal parent `z`.
The decoder for the new order, rooted at `z`, can identify each rejection block
by consulting exactly its original parent. -/
theorem Valid.reroot_mark {r : α} {P : List (α × α)} (h : Valid r P) {z w : α}
    (hz : z ∈ nodes r P) (hw : w ∉ nodes r P) :
    ∃ (M : List (α × α)) (f : α × α → α × α),
      Valid z M ∧ (nodes z M).Perm (nodes r (P ++ [(z,w)])) ∧
      (M.map f).Perm (P ++ [(z,w)]) ∧
      (∀ e ∈ M, (f e).1 = e.1) ∧
      (∀ e ∈ M, e ∈ P ∨ e.swap ∈ P ∨ e = (r,w)) := by
  obtain ⟨M, hM, hnodes, hslots, hE⟩ := h.reroot z hz
  have hv := hM.snoc (hnodes.mem_iff.mpr (by simp [nodes] : r ∈ nodes r P))
    (fun he => hw (hnodes.mem_iff.mp he))
  have hnp : (nodes z (M ++ [(r,w)])).Perm (nodes r (P ++ [(z,w)])) := by
    simpa using hnodes.append_right [w]
  have hsp : ((M ++ [(r,w)]).map Prod.fst).Perm ((P ++ [(z,w)]).map Prod.fst) := by
    simp only [List.map_append, List.map_cons, List.map_nil]
    exact (List.perm_append_comm (l₁ := M.map Prod.fst) (l₂ := [r])).trans <|
      hslots.trans <| List.perm_append_comm (l₁ := [z]) (l₂ := P.map Prod.fst)
  have hnd : (M ++ [(r,w)]).Nodup := List.Nodup.of_map Prod.snd hv.nodup.of_cons
  obtain ⟨f, hmf, hfp⟩ := reindex_of_perm Prod.fst hnd hsp
  refine ⟨M ++ [(r,w)], f, hv, hnp, hmf, hfp, ?_⟩
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact (hE e he).imp id Or.inl
  · exact Or.inr <| Or.inr (List.mem_singleton.mp he)

end Erdos548.Scan
