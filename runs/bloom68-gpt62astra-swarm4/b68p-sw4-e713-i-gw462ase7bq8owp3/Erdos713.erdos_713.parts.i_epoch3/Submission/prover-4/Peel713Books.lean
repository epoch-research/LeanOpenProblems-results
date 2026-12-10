import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! # Whole nine-page books and finite maximal packings
All graphs and copies are ordinary uncoloured simple graphs. A packed object is
an injection on all twenty roles, and disjointness concerns all 28 edges. -/
namespace Erdos713.Peel
open Finset SimpleGraph
open scoped Classical
noncomputable section

inductive BRole where
  | l | r | a (i : Fin 9) | b (i : Fin 9)
  deriving DecidableEq, Fintype

def arc : BRole → BRole → Prop
  | .l, .r | .l, .a _ | .b _, .r => True
  | .a i, .b j => i = j
  | _, _ => False
instance : DecidableRel arc := by rintro ⟨⟩ ⟨⟩ <;> unfold arc <;> infer_instance

def D9 : SimpleGraph BRole where
  Adj u v := arc u v ∨ arc v u
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨by rintro ⟨⟩ <;> decide +revert⟩

abbrev Book (V : Type*) := BRole ↪ V
abbrev D9Free {V : Type*} (G : SimpleGraph V) := D9.Free G
private def arcs : Finset (BRole × BRole) := univ.filter fun p => arc p.1 p.2
private theorem arcs_card : arcs.card = 28 := by decide
variable {V : Type*}

def bookEdges (b : Book V) : Finset (Sym2 V) := arcs.image fun p => s(b p.1,b p.2)
def ends (b : Book V) : Finset V := {b .l, b .r}
def Valid (G : SimpleGraph V) (b : Book V) := ∀ ⦃u v⦄, arc u v → G.Adj (b u) (b v)

theorem free_iff (G : SimpleGraph V) : D9Free G ↔ ∀ b : Book V, ¬ Valid G b := by
  constructor
  · intro hf b hb; apply hf
    exact ⟨⟨⟨b, fun h => h.elim (fun h => hb h) (fun h => (hb h).symm)⟩, b.injective⟩⟩
  · rintro h ⟨f⟩; exact h ⟨f,f.injective⟩ fun _ _ ha => f.toHom.map_rel (Or.inl ha)

theorem valid_edges_iff (G : SimpleGraph V) (b : Book V) :
    Valid G b ↔ (bookEdges b : Set (Sym2 V)) ⊆ G.edgeSet := by
  constructor
  · intro hv e he; obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    exact hv (mem_filter.mp hp).2
  · intro hs u v huv; change s(b u,b v) ∈ G.edgeSet; apply hs
    exact mem_image.mpr ⟨(u,v),mem_filter.mpr ⟨mem_univ _,huv⟩,rfl⟩

theorem spine_mem (b : Book V) : s(b .l,b .r) ∈ bookEdges b :=
  mem_image.mpr ⟨(.l,.r),mem_filter.mpr ⟨mem_univ _,trivial⟩,rfl⟩

theorem card_bookEdges (b : Book V) : (bookEdges b).card ≤ 28 := card_image_le.trans_eq arcs_card

def IsPacking (G : SimpleGraph V) (P : Finset (Book V)) :=
  (∀ b ∈ P, Valid G b) ∧ (P : Set (Book V)).PairwiseDisjoint bookEdges

theorem IsPacking.mono {G H : SimpleGraph V} {P : Finset (Book V)}
    (hP : IsPacking G P) (h : G ≤ H) : IsPacking H P := ⟨fun b hb _ _ ha => h (hP.1 b hb ha), hP.2⟩

def spineCount (P : Finset (Book V)) (x : V) : ℕ := (P.filter fun b => x ∈ ends b).card

variable [Fintype V]

theorem spineCount_le_degree {G : SimpleGraph V} {P : Finset (Book V)} (hp : IsPacking G P) (x : V) :
    spineCount P x ≤ G.degree x := by
  rw [← G.card_incidenceFinset_eq_degree]
  apply card_le_card_of_injOn (fun b : Book V => s(b .l,b .r))
  · intro b hb; obtain ⟨hmem,hx⟩ := mem_filter.mp hb
    have he := (valid_edges_iff _ _).mp (hp.1 b hmem) (spine_mem b)
    change s(b .l,b .r) ∈ G.incidenceFinset x
    rw [mem_incidenceFinset]; exact ⟨he, by simpa [ends] using hx⟩
  · intro b hb c hc he; by_contra hne
    change s(b .l,b .r) = s(c .l,c .r) at he
    exact Finset.disjoint_left.mp (hp.2 (mem_filter.mp hb).1 (mem_filter.mp hc).1 hne) (spine_mem b) (he.symm ▸ spine_mem c)

omit [Fintype V] in
theorem sum_spineCount (S : Finset V) (P : Finset (Book V)) (hp : ∀ b ∈ P, ends b ⊆ S) :
    ∑ x ∈ S, spineCount P x = 2 * P.card := by
  unfold spineCount; simp_rw [card_filter]; rw [sum_comm]
  calc
    _ = ∑ _b ∈ P, 2 := by
      apply sum_congr rfl; intro b hb; rw [← card_filter]
      have h : S.filter (· ∈ ends b) = ends b := by ext; simp [and_iff_right_of_imp (fun hx => hp b hb hx)]
      rw [h]; exact card_pair (b.injective.ne (by decide : BRole.l ≠ .r))
    _ = _ := by simp [mul_comm]

/-- Extract a maximum packing of actual copies. Deleting its **whole** edge
union costs at most `28 * #P` edges and destroys every copy, including copies
with a different choice of spine or with permuted pages. -/
theorem extract_packing (G : SimpleGraph V) : ∃ (P : Finset (Book V)) (L : SimpleGraph V),
    IsPacking G P ∧ L ≤ G ∧ D9Free L ∧ G.edgeFinset.card ≤ L.edgeFinset.card + 28*P.card := by
  let good := (univ : Finset (Finset (Book V))).filter (IsPacking G)
  have empty : IsPacking G ∅ := ⟨by simp, by simp⟩
  obtain ⟨P,hP,hm⟩ := exists_max_image good card ⟨∅,mem_filter.mpr ⟨mem_univ _,empty⟩⟩
  have hp := (mem_filter.mp hP).2
  let E := P.biUnion bookEdges
  let L := G.deleteEdges (E : Set (Sym2 V))
  refine ⟨P,L,hp,G.deleteEdges_le _,(free_iff _).mpr ?_,?_⟩
  · intro b hb
    have hb' : Valid G b := fun _ _ ha => (deleteEdges_adj.mp (hb ha)).1
    have dis (c : Book V) (hc : c ∈ P) : Disjoint (bookEdges b) (bookEdges c) := by
      apply Finset.disjoint_left.mpr; intro e he he'
      have hd := (valid_edges_iff L b).mp hb he
      rw [edgeSet_deleteEdges] at hd
      exact hd.2 (mem_biUnion.mpr ⟨c,hc,he'⟩)
    have hn : b ∉ P := fun hh => Finset.disjoint_left.mp (dis b hh) (spine_mem b) (spine_mem b)
    have hins : IsPacking G (insert b P) := by
      constructor
      · intro c hc; rcases mem_insert.mp hc with rfl|hc; exact hb'; exact hp.1 _ hc
      · intro c hc d hd hne; rcases mem_insert.mp hc with hc|hc <;> rcases mem_insert.mp hd with hd|hd
        · exact (hne (hc.trans hd.symm)).elim
        · exact hc.symm ▸ dis _ hd
        · exact hd.symm ▸ (dis _ hc).symm
        · exact hp.2 hc hd hne
    have := hm _ (mem_filter.mpr ⟨mem_univ _,hins⟩); rw [card_insert_of_notMem hn] at this; omega
  · dsimp only [L]; rw [edgeFinset_deleteEdges]; have hc : E.card ≤ 28*P.card := by
      simpa [E,mul_comm] using card_biUnion_le_card_mul P bookEdges 28 (fun b _ => card_bookEdges b)
    have ht : G.edgeFinset ⊆ (G.edgeFinset \ E) ∪ E := by intro e he; by_cases h : e ∈ E <;> simp [he,h]
    exact (card_le_card ht).trans ((card_union_le ..).trans (Nat.add_le_add_left hc _))

end
end Erdos713.Peel
