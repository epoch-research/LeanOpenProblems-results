import Submission.Upper.DensEmbedding

/-!
# Dense links in a graph of large minimum degree

Start at `x`, retaining only `q` of its neighbours `A`. All vertices still
have at least `q` neighbours outside `A ∪ {x}`. Count three-edge paths
`x-a-b-y` there, then average over the far endpoint `y`. This trimming both
separates the middle layers and keeps both pivots external to the link.
-/

open SimpleGraph Finset

namespace Erdos571.Densify

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] in
private theorem sum_links (A C : Finset V) :
    ∑ y ∈ C, (G.interedges A (C.filter (G.Adj y))).card =
      ∑ a ∈ A, ∑ b ∈ C.filter (G.Adj a), (C.filter (G.Adj b)).card := by
  classical
  simp only [interedges_def, card_filter, sum_product, sum_filter]
  rw [sum_comm]
  apply sum_congr rfl; intro a _
  rw [sum_comm]
  apply sum_congr rfl; intro b _
  by_cases h : G.Adj a b <;> simp [h, adj_comm]

/-- A small bipartite link, disjoint also from any preassigned bounded set.
The lower bound counts *actual* left-right edges, not homomorphisms with a
possibly noninjective projection. -/
theorem exists_dense_link [Nonempty V] (F : Finset V) {q : ℕ} (hq : 0 < q)
    (hd : ∀ v, 2*q + F.card + 1 ≤ G.degree v) :
    ∃ (x y : V) (A B : Finset V), x ≠ y ∧ x ∉ F ∧ y ∉ F ∧
      A ⊆ G.neighborFinset x ∧ B ⊆ G.neighborFinset y ∧ Disjoint A B ∧
      Disjoint A F ∧ Disjoint B F ∧ y ∉ A ∧ x ∉ B ∧ A.card = q ∧
      q^3 ≤ Fintype.card V * (G.interedges A B).card := by
  classical
  have hF : F.card < Fintype.card V := by
    obtain ⟨v⟩ := ‹Nonempty V›
    have := (hd v).trans_lt (G.degree_lt_card_verts v); omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Fᶜ.card by rw [card_compl]; omega)
  have hxF := mem_compl.mp hx
  obtain ⟨A, hA, hqA⟩ := exists_subset_card_eq
    (show q ≤ ((G.neighborFinset x) \ F).card by
      have := card_le_card_sdiff_add_card (s := G.neighborFinset x) (t := F)
      rw [card_neighborFinset_eq_degree] at this
      have := hd x; omega)
  let D := insert x (A ∪ F)
  let C := Dᶜ
  have hD : D.card ≤ q + F.card + 1 := (card_insert_le ..).trans
    (Nat.add_le_add_right (by simpa [hqA] using card_union_le A F) 1)
  have hc (v : V) : q ≤ (C.filter (G.Adj v)).card := by
    have he : C.filter (G.Adj v) = G.neighborFinset v \ D := by
      ext z; simp [C, and_comm]
    rw [he]
    have := card_le_card_sdiff_add_card (s := G.neighborFinset v) (t := D)
    rw [card_neighborFinset_eq_degree] at this
    have := hd v; omega
  have hsum : q^3 ≤ ∑ y ∈ C, (G.interedges A (C.filter (G.Adj y))).card := by
    rw [sum_links]
    calc
      _ = ∑ _a ∈ A, q*q := by simp [hqA]; ring
      _ ≤ _ := sum_le_sum fun a _ ↦ calc
        _ ≤ (C.filter (G.Adj a)).card * q := Nat.mul_le_mul_right q (hc a)
        _ = ∑ _b ∈ C.filter (G.Adj a), q := by simp
        _ ≤ _ := sum_le_sum fun b _ ↦ hc b
  have hC : C.Nonempty := (card_pos.mp (hq.trans_le (hc x))).mono (filter_subset ..)
  obtain ⟨y,hy,hmax⟩ := C.exists_max_image (fun y ↦ (G.interedges A (C.filter (G.Adj y))).card) hC
  have outside {z} (hz : z ∈ C) : z ≠ x ∧ z ∉ A ∧ z ∉ F := by
    simpa [C,D] using hz
  refine ⟨x,y,A,_, (outside hy).1.symm, hxF, (outside hy).2.2,
    fun _ h ↦ (mem_sdiff.mp (hA h)).1, fun _ h ↦ (G.mem_neighborFinset ..).mpr (mem_filter.mp h).2,
    disjoint_left.mpr (fun _ ha hb ↦ (outside (mem_filter.mp hb).1).2.1 ha),
    disjoint_left.mpr (fun _ ha ↦ (mem_sdiff.mp (hA ha)).2),
    disjoint_left.mpr (fun _ hb ↦ (outside (mem_filter.mp hb).1).2.2),
    (outside hy).2.1, fun hb ↦ (outside (mem_filter.mp hb).1).1 rfl, hqA, hsum.trans ?_⟩
  calc
    _ ≤ ∑ _z ∈ C, (G.interedges A (C.filter (G.Adj y))).card := sum_le_sum hmax
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (G.interedges A (C.filter (G.Adj y))).card C.card_le_univ

/-- The actual bipartite graph between two tagged vertex sets. -/
def cross (A B : Finset V) : SimpleGraph (A ⊕ B) :=
  G.bipartiteDoubleCover.comap (Sum.map Subtype.val Subtype.val)

omit [Fintype V] in
open Classical in
theorem cross_edges (A B : Finset V) : (G.interedges A B).card ≤ (cross G A B).edgeFinset.card := by
  let edges := G.interedges A B
  let f (e : edges) : Sym2 (A ⊕ B) := s(.inl ⟨e.val.1, (G.mem_interedges_iff.mp e.property).1⟩,
    .inr ⟨e.val.2, (G.mem_interedges_iff.mp e.property).2.1⟩)
  let g (e : edges) : (cross G A B).edgeFinset :=
    ⟨f e, mem_edgeFinset.mpr ((G.mem_interedges_iff.mp e.property).2.2)⟩
  have hinj : Function.Injective g := by
    intro i j he
    have heq : f i = f j := congrArg Subtype.val he
    simp only [f, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq, Subtype.mk.injEq,
      reduceCtorEq, and_self, or_false] at heq
    exact Subtype.ext (Prod.ext heq.1 heq.2)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hinj

/-- Embeddings in `cross` project injectively when the sides are disjoint, and
extend to linked copies if the two neighbourhood witnesses are external. -/
theorem linked_of_cross {W : Type*} {H : SimpleGraph W} {x y : V} {A B F : Finset V}
    (hxy : x ≠ y) (hx : x ∉ F) (hy : y ∉ F) (hA : A ⊆ G.neighborFinset x)
    (hB : B ⊆ G.neighborFinset y) (hAB : Disjoint A B) (hAF : Disjoint A F)
    (hBF : Disjoint B F) (hyA : y ∉ A) (hxB : x ∉ B) (h : H ⊑ cross G A B) :
    Nonempty (LinkedCopy H (G.induce (↑F : Set V)ᶜ)) := by
  obtain ⟨e⟩ := h
  let f : A ⊕ B → V := Sum.elim Subtype.val Subtype.val
  have hf : Function.Injective f := Subtype.val_injective.sumElim Subtype.val_injective
    (by rintro a b he; exact disjoint_left.mp hAB a.property (he ▸ b.property))
  have ho : ∀ w, f w ∉ F := by
    rintro (a | b)
    · exact disjoint_left.mp hAF a.property
    · exact disjoint_left.mp hBF b.property
  let E : Copy (cross G A B) (G.induce (↑F : Set V)ᶜ) :=
    ⟨⟨fun w ↦ ⟨f w, ho w⟩, by rintro (a | b) (z | w) had <;> first | exact had | exact False.elim had⟩,
      fun _ _ h ↦ hf (congrArg Subtype.val h)⟩
  let p : Bool → ↥((↑F : Set V)ᶜ) := fun b ↦ if b then ⟨y,hy⟩ else ⟨x,hx⟩
  have hp : Function.Injective p := by
    rintro (_ | _) (_ | _) h <;> first | rfl | exact (hxy (congrArg Subtype.val h)).elim
                                           | exact (hxy (congrArg Subtype.val h.symm)).elim
  let side : (cross G A B).Coloring Bool := Coloring.mk (Sum.elim (fun _ ↦ false) (fun _ ↦ true))
    (by rintro (a | b) (z | w) had <;> first | exact Bool.false_ne_true | exact Ne.symm Bool.false_ne_true | exact False.elim had)
  have fresh (b : Bool) (v : A ⊕ B) : p b ≠ E v := by
    intro he
    have h' := congrArg Subtype.val he
    rcases b with _ | _ <;> rcases v with a | b
    · exact ((G.mem_neighborFinset ..).mp (hA a.property)).ne h'
    · change x = b.val at h'
      exact hxB (h' ▸ b.property)
    · change y = a.val at h'
      exact hyA (h' ▸ a.property)
    · exact ((G.mem_neighborFinset ..).mp (hB b.property)).ne h'
  have hit : ∀ v, (G.induce (↑F : Set V)ᶜ).Adj (p (side v)) (E v) := by
    rintro (a | b)
    · exact (G.mem_neighborFinset ..).mp (hA a.property)
    · exact (G.mem_neighborFinset ..).mp (hB b.property)
  exact ⟨⟨E.comp e, side.comp e.toHom, ⟨p,hp⟩, fun b w ↦ fresh b (e w), fun w ↦ hit (e w)⟩⟩

end Erdos571.Densify
