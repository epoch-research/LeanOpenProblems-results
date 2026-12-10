import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Tactic

/-! Tree-to-list schedules for the permutation argument. No conjecture is assumed. -/

open SimpleGraph

namespace Erdos548.TreeSchedule

/-- Vertices of a list schedule, definitionally compatible with `Scan.nodes`. -/
abbrev verts {A : Type*} (r : A) (L : List (A × A)) : List A := r :: L.map Prod.snd

/-- Undirected membership in a list of oriented edges. -/
def HasEdge {A : Type*} (L : List (A × A)) (a b : A) : Prop :=
  (a,b) ∈ L ∨ (b,a) ∈ L

private theorem hasEdge_snoc {A : Type*} {L : List (A × A)} {p c a b : A} :
    HasEdge (L ++ [(p,c)]) a b ↔ HasEdge L a b ∨ a = p ∧ b = c ∨ a = c ∧ b = p := by
  simp [HasEdge, Prod.ext_iff]; tauto

private theorem verts_snoc_mem {A : Type*} {L : List (A × A)} {r p c a : A} :
    a ∈ verts r (L ++ [(p,c)]) ↔ a ∈ verts r L ∨ a = c := by
  simp [verts]; tauto

/-- Labeled induction allows recursive calls on subtypes while keeping the schedule slot
    type unchanged. `P` can be `Scan.Valid` with its nil and snoc constructors. -/
theorem exists_labelled_schedule {A V : Type*} [Fintype V]
    (T : SimpleGraph V) (hT : T.IsTree) (r : V) (f : V ↪ A)
    (P : A → List (A × A) → Prop) (hnil : ∀ a, P a [])
    (hsnoc : ∀ {a L p c}, P a L → p ∈ verts a L → c ∉ verts a L → P a (L ++ [(p,c)])) :
    ∃ L, P (f r) L ∧ L.length + 1 = Fintype.card V ∧
      (∀ a, a ∈ verts (f r) L ↔ ∃ v : V, f v = a) ∧
      (∀ a b, HasEdge L a b ↔ ∃ u v : V, T.Adj u v ∧ f u = a ∧ f v = b) := by
  classical
  rcases subsingleton_or_nontrivial V with hV | hV
  · refine ⟨[], hnil _, ?_, ?_, ?_⟩
    · exact (Fintype.card_eq_one_iff.mpr ⟨r,fun u ↦ Subsingleton.elim u r⟩).symm
    · intro a
      simp only [verts, List.map_nil, List.mem_singleton]
      constructor
      · rintro rfl; exact ⟨r, rfl⟩
      · rintro ⟨v, rfl⟩; rw [Subsingleton.elim v r]
    · intro a b
      constructor
      · simp [HasEdge]
      · rintro ⟨u,v,huv,_,_⟩; exact (huv.ne (Subsingleton.elim ..)).elim
  · obtain ⟨v,hvr,hv⟩ : ∃ v ≠ r, T.degree v = 1 := by
      obtain ⟨a,b,hab,ha,hb⟩ := hT.exists_ne_and_degree_eq_one
      by_cases har : a = r
      · exact ⟨b,har ▸ hab.symm,hb⟩
      · exact ⟨a,har,ha⟩
    obtain ⟨p,hvp,hp⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
    let S : Set V := {v}ᶜ
    let T' := T.induce S
    have hT' : T'.IsTree :=
      ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hv, hT.isAcyclic.induce _⟩
    let f' : S ↪ A := (Function.Embedding.subtype (· ∈ S)).trans f
    let r' : S := ⟨r,hvr.symm⟩
    obtain ⟨L,hL,hlen,hmem,hedge⟩ := exists_labelled_schedule T' hT' r' f' P hnil hsnoc
    change P (f r) L at hL
    change ∀ a, a ∈ verts (f r) L ↔ ∃ z : S, f z.val = a at hmem
    change ∀ a b, HasEdge L a b ↔ ∃ u w : S, T.Adj u.val w.val ∧ f u.val = a ∧ f w.val = b at hedge
    have hpm : f p ∈ verts (f r) L := (hmem _).2 ⟨⟨p,hvp.ne'⟩,rfl⟩
    have hvm : f v ∉ verts (f r) L := by
      intro h
      obtain ⟨z,hz⟩ := (hmem _).1 h
      exact (show z.val ≠ v from z.property) (f.injective hz)
    refine ⟨L ++ [(f p,f v)],hsnoc hL hpm hvm,?_,?_,?_⟩
    · have hc : Fintype.card S = Fintype.card V - 1 := by
        exact (Fintype.card_subtype_compl (fun u : V ↦ u = v)).trans
          (congrArg (Fintype.card V - ·) (Fintype.card_subtype_eq v))
      have hpos := Fintype.card_pos (α := V)
      simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
      omega
    · intro a; rw [verts_snoc_mem, hmem]
      constructor
      · rintro (⟨z,hz⟩|rfl)
        · exact ⟨z.val,hz⟩
        · exact ⟨v,rfl⟩
      · rintro ⟨z,rfl⟩; by_cases h : z = v
        · exact Or.inr (congrArg f h)
        · exact Or.inl ⟨⟨z,h⟩,rfl⟩
    · intro a b; rw [hasEdge_snoc, hedge]
      constructor
      · rintro (⟨u,w,hadj,hu,hw⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
        · exact ⟨u.val,w.val,hadj,hu,hw⟩
        · exact ⟨p,v,hvp.symm,rfl,rfl⟩
        · exact ⟨v,p,hvp,rfl,rfl⟩
      · rintro ⟨u,w,hadj,rfl,rfl⟩
        by_cases hu : u = v
        · subst u; exact Or.inr (Or.inr ⟨rfl,congrArg f (hp w hadj)⟩)
        by_cases hw : w = v
        · subst w; exact Or.inr (Or.inl ⟨congrArg f (hp u hadj.symm),rfl⟩)
        · exact Or.inl ⟨⟨u,hu⟩,⟨w,hw⟩,hadj,rfl,rfl⟩
termination_by Fintype.card V
decreasing_by
  classical
  exact Fintype.card_subtype_lt (p := (· ∈ S)) (x := v) (by simp [S])

/-- A schedule rooted at a leaf's parent with that leaf reserved. The last edge
    `(r,leaf)` completes the given tree exactly, including the case of a single edge. -/
theorem exists_leaf_schedule {V : Type*} [Fintype V] [Nontrivial V]
    (T : SimpleGraph V) (hT : T.IsTree)
    (P : V → List (V × V) → Prop) (hnil : ∀ a, P a [])
    (hsnoc : ∀ {a L p c}, P a L → p ∈ verts a L → c ∉ verts a L → P a (L ++ [(p,c)])) :
    ∃ (r leaf : V) (L : List (V × V)), r ≠ leaf ∧ P r L ∧
      L.length + 2 = Fintype.card V ∧ (∀ a, a ∈ verts r L ↔ a ≠ leaf) ∧
      (∀ a b, HasEdge (L ++ [(r,leaf)]) a b ↔ T.Adj a b) ∧
      (∀ e ∈ L, e.1 ≠ leaf ∧ e.2 ≠ leaf) := by
  classical
  obtain ⟨v,hv⟩ := hT.exists_vert_degree_one_of_nontrivial
  obtain ⟨p,hvp,hp⟩ := degree_eq_one_iff_existsUnique_adj.mp hv
  let S : Set V := {v}ᶜ
  have hT' : (T.induce S).IsTree :=
    ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hv, hT.isAcyclic.induce _⟩
  let p' : S := ⟨p,hvp.ne'⟩
  obtain ⟨L,hL,hlen,hmem,hedge⟩ := exists_labelled_schedule (T.induce S) hT' p'
    (Function.Embedding.subtype (· ∈ S)) P hnil hsnoc
  change P p L at hL
  change ∀ a, a ∈ verts p L ↔ ∃ z : S, z.val = a at hmem
  change ∀ a b, HasEdge L a b ↔ ∃ u w : S, T.Adj u.val w.val ∧ u.val = a ∧ w.val = b at hedge
  refine ⟨p,v,L,hvp.ne',hL,?_,?_,?_,?_⟩
  · have hc : Fintype.card S = Fintype.card V - 1 := by
        exact (Fintype.card_subtype_compl (fun u : V ↦ u = v)).trans
          (congrArg (Fintype.card V - ·) (Fintype.card_subtype_eq v))
    have hpos := Fintype.card_pos (α := V)
    omega
  · intro a; rw [hmem]
    constructor
    · rintro ⟨z,rfl⟩; exact z.property
    · intro h; exact ⟨⟨a,h⟩,rfl⟩
  · intro a b; rw [hasEdge_snoc, hedge]
    constructor
    · rintro (⟨u,w,hu,rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact hu
      · exact hvp.symm
      · exact hvp
    · intro hab; by_cases ha : a = v
      · subst a; exact Or.inr (Or.inr ⟨rfl,hp b hab⟩)
      by_cases hb : b = v
      · subst b; exact Or.inr (Or.inl ⟨hp a hab.symm,rfl⟩)
      · exact Or.inl ⟨⟨a,ha⟩,⟨b,hb⟩,hab,rfl,rfl⟩

  · rintro ⟨a,b⟩ he
    obtain ⟨u,w,_,rfl,rfl⟩ := (hedge a b).1 (Or.inl he)
    exact ⟨u.property,w.property⟩

/-- Adjacency on the oriented slots plus the terminal leaf edge suffices for containment. -/
theorem isContained_of_leaf_schedule {V W : Type*} {T : SimpleGraph V} {G : SimpleGraph W}
    {r leaf : V} {L : List (V × V)}
    (hedge : ∀ a b, HasEdge (L ++ [(r,leaf)]) a b ↔ T.Adj a b)
    (f : V → W) (hi : Function.Injective f)
    (hL : ∀ e ∈ L, G.Adj (f e.1) (f e.2)) (hfin : G.Adj (f r) (f leaf)) :
    T.IsContained G := by
  have hdir : ∀ e ∈ L ++ [(r,leaf)], G.Adj (f e.1) (f e.2) := by
    intro e he; rcases List.mem_append.mp he with he|he
    · exact hL e he
    · rw [List.mem_singleton.mp he]; exact hfin
  refine ⟨⟨⟨f, fun {a b} hab ↦ ?_⟩, hi⟩⟩
  rcases (hedge a b).2 hab with ha|ha
  · exact hdir _ ha
  · exact (hdir _ ha).symm

/-- Extend any completed leaf-pruned scan, given as a function injective on its accepted
    labels, by any unused neighbor `w` of the root. Its old value at the leaf is ignored. -/
theorem isContained_of_partial_leaf_schedule {V W : Type*} {T : SimpleGraph V} {G : SimpleGraph W}
    {r leaf : V} {L : List (V × V)} (hrl : r ≠ leaf)
    (hm : ∀ a, a ∈ verts r L ↔ a ≠ leaf)
    (hedge : ∀ a b, HasEdge (L ++ [(r,leaf)]) a b ↔ T.Adj a b)
    (hends : ∀ e ∈ L, e.1 ≠ leaf ∧ e.2 ≠ leaf)
    (f : V → W) (hi : ∀ a ∈ verts r L, ∀ b ∈ verts r L, f a = f b → a = b)
    (hL : ∀ e ∈ L, G.Adj (f e.1) (f e.2)) (w : W) (hfin : G.Adj (f r) w)
    (hfresh : ∀ a ∈ verts r L, f a ≠ w) : T.IsContained G := by
  classical
  let g (a : V) := if a = leaf then w else f a
  have hgi : Function.Injective g := by
    intro a b hab
    by_cases ha : a = leaf
    · by_cases hb : b = leaf
      · exact ha.trans hb.symm
      · exact (hfresh b ((hm _).2 hb) (by simpa [g,ha,hb] using hab.symm)).elim
    · by_cases hb : b = leaf
      · exact (hfresh a ((hm _).2 ha) (by simpa [g,ha,hb] using hab)).elim
      · exact hi _ ((hm _).2 ha) _ ((hm _).2 hb) (by simpa [g,ha,hb] using hab)
  apply isContained_of_leaf_schedule hedge g hgi
  · intro e he
    simpa [g,(hends e he).1,(hends e he).2] using hL e he
  · simpa [g,hrl] using hfin

end Erdos548.TreeSchedule
