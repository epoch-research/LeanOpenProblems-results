import Submission.FlowerCore

namespace Erdos571.Flower
open Finset Fintype SimpleGraph Function

/-- A configuration with at most `r` common vertices and `t` distinct ordered
`a`-tuples extending them, having `b` different edges per tuple. In particular a
usual disjoint rooted power with these parameters gives one of these configurations. -/
structure Configuration {V : Type} (G : SimpleGraph V) (r a b t : ℕ) where
  root : Fin r → V
  pet : Fin t → Fin a → V
  pet_inj : Injective pet
  edge : Fin t × Fin b → Sym2 V
  edge_inj : Injective edge
  edge_mem : ∀ e, edge e ∈ G.edgeSet
  vertices : ∀ e v, v ∈ edge e → v ∈ Set.range root ∪ Set.range (pet e.1)

def Configuration.map {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {r a b t : ℕ}
    (q : Configuration G r a b t) (f : G.Copy H) : Configuration H r a b t where
  root := f ∘ q.root
  pet i := f ∘ q.pet i
  pet_inj _ _ h := q.pet_inj (funext fun j ↦ f.injective (congrFun h j))
  edge := Sym2.map f ∘ q.edge
  edge_inj := (Sym2.map.injective f.injective).comp q.edge_inj
  edge_mem _ := f.toHom.map_mem_edgeSet (q.edge_mem _)
  vertices e v hv := by
    change v ∈ Sym2.map f (q.edge e) at hv
    obtain ⟨v,hv0,rfl⟩ := Sym2.mem_map.mp hv
    rcases q.vertices _ _ hv0 with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact .inl ⟨_,rfl⟩
    · exact .inr ⟨_,rfl⟩

def cellGraph {V C : Type} (f : Sym2 V → C) (z : C) : SimpleGraph V where
  Adj x y := x ≠ y ∧ f s(x,y) = z
  symm := ⟨fun x y h ↦ ⟨h.1.symm, (Sym2.eq_swap ▸ h.2 : f s(y,x) = z)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma color_of_mem_cell {V C : Type} {f : Sym2 V → C} {z : C} (e : Sym2 V)
    (he : e ∈ (cellGraph f z).edgeSet) : f e = z := by
  cases e using Sym2.ind with | _ x y => exact he.2

open scoped Classical in
lemma exists_cell_large {V C : Type} [Fintype V] [Fintype C] [Nonempty C] (f : Sym2 V → C) :
    ∃ z : C, (card V).choose 2 ≤ card C * (cellGraph f z).edgeFinset.card := by
  classical
  let edges := (⊤ : SimpleGraph V).edgeFinset
  have hcell (z : C) : (cellGraph f z).edgeFinset = edges.filter (f · = z) := by
    ext e
    induction e using Sym2.ind with
    | _ x y => simp only [mem_edgeFinset, mem_edgeSet, mem_filter, edges, top_adj]; rfl
  obtain ⟨z, -, hz⟩ := exists_max_image (univ : Finset C) (fun z ↦ (cellGraph f z).edgeFinset.card) univ_nonempty
  refine ⟨z, ?_⟩
  calc
    _ = edges.card := card_edgeFinset_top_eq_card_choose_two.symm
    _ = ∑ i : C, (cellGraph f i).edgeFinset.card := by
      simp_rw [hcell]; exact card_eq_sum_card_fiberwise (fun _ _ ↦ mem_univ _)
    _ ≤ ∑ _ : C, (cellGraph f z).edgeFinset.card := Finset.sum_le_sum hz
    _ = _ := by simp

abbrev FieldVector (K : Type) (b : ℕ) := Fin b → K

noncomputable def edgeKey {K : Type} {b : ℕ} (e : Sym2 (FieldVector K b)) : Fin (b+b) → K :=
  Fin.append e.out.1 e.out.2

lemma edgeKey_inj (K : Type) (b : ℕ) : Injective (edgeKey (K := K) (b := b)) := by
  intro e f h
  suffices hx : e.out = f.out by simpa only [Quot.out_eq] using congrArg (Quot.mk (Sym2.Rel (FieldVector K b))) hx

  apply Prod.ext
  · exact funext fun j ↦ by simpa [edgeKey] using congrFun h (Fin.castAdd b j)
  · exact funext fun j ↦ by simpa only [edgeKey, Fin.append_right] using congrFun h (Fin.natAdd b j)

lemma edgeKey_coord {K : Type} {b : ℕ} (e : Sym2 (FieldVector K b)) (i : Fin (b+b)) :
    ∃ v ∈ e, ∃ j, edgeKey e i = v j := by
  cases i using Fin.addCases with
  | left i => exact ⟨e.out.1,e.out_fst_mem,i, Fin.append_left ..⟩
  | right i => exact ⟨e.out.2,e.out_snd_mem,i, Fin.append_right ..⟩

noncomputable def edgeColor {K : Type} [CommSemiring K] {r a b : ℕ} (par : CoeffIdx r a b → K) :=
  indexedColor par ∘ edgeKey

end Erdos571.Flower
