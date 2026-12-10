import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# An edge-join presentation of a finite rooted tree

A join connects the two roots by one edge, retaining the left root. A leaf
can be inserted at any named vertex in this syntax. Growing the syntax along
boundary edges presents *every* finite tree,
with any requested first vertex. The presentation is independent of all laws.
-/

namespace Erdos548.Diffuse.Apex
open SimpleGraph
variable {V : Type*}

inductive Shape (V : Type*) where
  | leaf (v : V)
  | join (a b : Shape V)
  deriving Inhabited

namespace Shape

def root : Shape V → V
  | .leaf v => v
  | .join a _ => a.root

def tail : Shape V → List V
  | .leaf _ => []
  | .join a b => a.tail ++ b.root :: b.tail

def verts (s : Shape V) := s.root :: s.tail

@[simp] lemma verts_leaf (v : V) : (leaf v).verts = [v] := rfl
@[simp] lemma verts_join (a b : Shape V) : (join a b).verts = a.verts ++ b.verts := rfl

/-- The undirected edge relation of the presentation. -/
def Link : Shape V → V → V → Prop
  | .leaf _, _, _ => False
  | .join a b, u, v => a.Link u v ∨ b.Link u v ∨
      u = a.root ∧ v = b.root ∨ u = b.root ∧ v = a.root

lemma root_mem (s : Shape V) : s.root ∈ s.verts := List.mem_cons_self

lemma link_mem {s : Shape V} {u v : V} (h : s.Link u v) : u ∈ s.verts ∧ v ∈ s.verts := by
  induction s with
  | leaf => exact h.elim
  | join a b iha ihb =>
    simp only [verts_join, List.mem_append]
    rcases h with h | h | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨Or.inl (iha h).1, Or.inl (iha h).2⟩
    · exact ⟨Or.inr (ihb h).1, Or.inr (ihb h).2⟩
    · exact ⟨Or.inl a.root_mem, Or.inr b.root_mem⟩
    · exact ⟨Or.inr b.root_mem, Or.inl a.root_mem⟩

/-- The presentation is in parent-first order: every non-root vertex has an
adjacent predecessor. This statement concerns actual indices in the exposure list. -/
theorem parent_before [DecidableEq V] (s : Shape V) (hn : s.verts.Nodup) {v : V}
    (hv : v ∈ s.verts) (hne : v ≠ s.root) :
    ∃ u, s.Link u v ∧ s.verts.idxOf u < s.verts.idxOf v := by
  induction s with
  | leaf r => exact (hne (by simpa [root] using hv)).elim
  | join a b iha ihb =>
    rw [verts_join] at hn hv ⊢
    have hh := List.nodup_append.mp hn
    rcases List.mem_append.mp hv with h | h
    · obtain ⟨u,he,lt⟩ := iha hh.1 h hne
      exact ⟨u, Or.inl he, by rwa [List.idxOf_append_of_mem (link_mem he).1,List.idxOf_append_of_mem h]⟩
    · have out {i : V} (hi : i ∈ b.verts) : i ∉ a.verts := fun ha => hh.2.2 i ha i hi rfl
      rw [List.idxOf_append_of_notMem (out h)]
      by_cases hr : v = b.root
      · subst v; refine ⟨a.root,Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)),?_⟩
        rw [List.idxOf_append_of_mem a.root_mem]
        have := List.idxOf_lt_length_of_mem a.root_mem; omega
      · obtain ⟨u,he,lt⟩ := ihb hh.2.1 h hr
        exact ⟨u, Or.inr (Or.inl he), by rw [List.idxOf_append_of_notMem (out (link_mem he).1)]; omega⟩

private theorem attach (s : Shape V) {u : V} (hu : u ∈ s.verts) (v : V) :
    ∃ t : Shape V, t.root = s.root ∧ t.verts.length = s.verts.length + 1 ∧
      (∀ x, x ∈ t.verts ↔ x ∈ s.verts ∨ x = v) ∧
      ∀ x y, t.Link x y ↔ s.Link x y ∨ x = u ∧ y = v ∨ x = v ∧ y = u := by
  induction s with
  | leaf w =>
    have he : u = w := by simpa using hu
    subst w
    exact ⟨.join (.leaf u) (.leaf v), rfl,rfl,by simp [or_comm],by simp [Link,root]⟩
  | join a b iha ihb =>
    rw [verts_join] at hu
    rcases List.mem_append.mp hu with h | h
    · obtain ⟨z,hr,hl,hm,he⟩ := iha h
      refine ⟨.join z b, hr, by simp [hl]; omega, ?_, ?_⟩
      · simp only [verts_join,List.mem_append,hm]; tauto
      · simp only [Link,he,hr]; tauto
    · obtain ⟨z,hr,hl,hm,he⟩ := ihb h
      refine ⟨.join a z, rfl, by simp [hl, Nat.add_assoc], ?_, ?_⟩
      · simp only [verts_join,List.mem_append,hm]; tauto
      · simp only [Link,he,hr]; tauto

/-- A boundary vertex has only one parent in a connected subtree: the joining edge is a bridge. -/
private lemma boundary {T : SimpleGraph V} (hT : T.IsTree) {s : Set V}
    (hs : (T.induce s).Connected) (hn : s ≠ Set.univ) :
    ∃ u : s, ∃ v ∉ s, T.Adj u v ∧ ∀ z : s, T.Adj z v → z = u := by
  classical
  obtain ⟨a⟩ := hs.nonempty
  obtain ⟨b,hb⟩ := (Set.ne_univ_iff_exists_notMem _).mp hn
  obtain ⟨p⟩ := hT.connected (a : V) b
  obtain ⟨e,_,hin,hout⟩ := p.exists_boundary_dart s a.property hb
  let u : s := ⟨e.fst,hin⟩
  let v := e.snd
  have huv : T.Adj u v := e.adj
  refine ⟨u,v,hout,huv,?_⟩
  intro z hz
  by_contra hne
  let H := T.deleteEdges {s(v,(u : V))}
  have outside (i : s) : (i : V) ≠ v := fun he => hout (show v ∈ s from he ▸ i.property)
  let incl : T.induce s →g H := ⟨Subtype.val, fun {i j} hij =>
    deleteEdges_adj.mpr ⟨hij, by simp [outside i, outside j]⟩⟩
  have hvz : H.Adj v z := deleteEdges_adj.mpr ⟨hz.symm, by
    have hval : (z : V) ≠ u := fun h => hne (Subtype.ext h)
    simp [hval,outside z]⟩
  exact (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic huv.symm))
    (hvz.reachable.trans ((hs z u).map incl))

/-- A shape naming every vertex once, with exactly the original edges. -/
theorem of_tree [Fintype V] {T : SimpleGraph V} (hT : T.IsTree) (r : V) :
    ∃ s : Shape V, s.root = r ∧ s.verts.Nodup ∧ (∀ x, x ∈ s.verts) ∧
      ∀ x y, s.Link x y ↔ T.Adj x y := by
  classical
  let Goal := ∃ s : Shape V, s.root = r ∧ s.verts.Nodup ∧ (∀ x, x ∈ s.verts) ∧
    ∀ x y, s.Link x y ↔ T.Adj x y
  have grow (a : Set V) (hs : (T.induce a).Connected) (s : Shape V) (hr : s.root = r)
      (hl : s.verts.length = a.ncard) (hm : ∀ x, x ∈ s.verts ↔ x ∈ a)
      (he : ∀ x y, s.Link x y ↔ x ∈ a ∧ y ∈ a ∧ T.Adj x y) : Goal := by
    induction hh : aᶜ.ncard using Nat.strong_induction_on generalizing a s with
    | h n ih =>
      by_cases ht : a = Set.univ
      · subst a
        have hc : s.verts.toFinset = Finset.univ := by ext x; simp [hm]
        have hd : s.verts.Nodup := (Multiset.toFinset_card_eq_card_iff_nodup (m := (s.verts : Multiset V))).mp (show s.verts.toFinset.card = s.verts.length by simp [hc,hl])
        exact ⟨s,hr,hd,by simpa using hm, by simpa using he⟩
      obtain ⟨u,v,hv,huv,uniq⟩ := boundary hT hs ht
      obtain ⟨t,ht,hlen,hmem,hlink⟩ := attach s ((hm _).mpr u.property) v
      have hc : (T.induce (insert v a)).Connected := by
        rw [← Set.singleton_union]
        exact connected_induce_union Preconnected.of_subsingleton hs.preconnected
          (Set.mem_singleton v) u.property huv.symm
      have smaller : (insert v a)ᶜ.ncard < n := (Set.ncard_lt_ncard
        (compl_lt_compl_iff_lt.mpr (Set.ssubset_insert hv))).trans_eq hh
      apply ih _ smaller _ hc t (ht.trans hr) (by rw [hlen,hl,Set.ncard_insert_of_notMem hv])
        (by simp [hmem,hm,or_comm]) _ rfl
      intro x y; rw [hlink,he]
      simp only [Set.mem_insert_iff]
      constructor
      · rintro (⟨hx,hy,ha⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
        · exact ⟨Or.inr hx, Or.inr hy, ha⟩
        · exact ⟨Or.inr u.property, Or.inl rfl, huv⟩
        · exact ⟨Or.inl rfl, Or.inr u.property, huv.symm⟩
      · rintro ⟨hx|hx,hy|hy,ha⟩
        · exact (ha.ne (hx.trans hy.symm)).elim
        · subst x; exact Or.inr (Or.inr ⟨rfl, congrArg Subtype.val (uniq ⟨_,hy⟩ ha.symm)⟩)
        · subst y; exact Or.inr (Or.inl ⟨congrArg Subtype.val (uniq ⟨_,hx⟩ ha),rfl⟩)
        · exact Or.inl ⟨hx,hy,ha⟩
  apply grow {r} Connected.of_subsingleton (.leaf r) rfl (by simp) (by simp)
  intro x y; simp [Link]; rintro rfl rfl; simp

end Shape
end Erdos548.Diffuse.Apex
