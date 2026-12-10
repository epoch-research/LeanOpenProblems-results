import FormalConjecturesUtil

/-!
# Realizing ordered cyclic grid lists as subgraphs

The model has two copies of `Fin n`. Right vertex `i` is joined to left vertices `i` and
`i + 1` (cyclically). Its image under an injective homomorphism is a genuine subgraph, rather
than an induced subgraph that could contain unwanted chords.
-/

namespace Erdos184.Bip

open SimpleGraph

private def altAdj {n : ℕ} [NeZero n] : Fin n ⊕ Fin n → Fin n ⊕ Fin n → Prop
  | .inl i, .inr j | .inr j, .inl i => i = j ∨ i = j + 1
  | _, _ => False

private def altGraph (n : ℕ) [NeZero n] : SimpleGraph (Fin n ⊕ Fin n) where
  Adj := altAdj
  symm.symm u v := by cases u <;> cases v <;> exact id
  loopless.irrefl u := by cases u <;> exact id

private theorem altRed {n : ℕ} [NeZero n] (i : Fin n) :
    (altGraph n).Adj (.inl i) (.inr i) := Or.inl rfl

private theorem altBlue {n : ℕ} [NeZero n] (i : Fin n) :
    (altGraph n).Adj (.inl (i + 1)) (.inr i) := Or.inr rfl

private theorem alt_connected (n : ℕ) [NeZero n] : (altGraph n).Connected := by
  have step (i : Fin n) : (altGraph n).Reachable (.inl i) (.inl (i + 1)) :=
    (altRed i).reachable.trans (altBlue i).symm.reachable
  have left (k : ℕ) (hk : k < n) :
      (altGraph n).Reachable (.inl 0) (.inl ⟨k, hk⟩) := by
    induction k with
    | zero => exact .rfl
    | succ k ih =>
      let i : Fin n := ⟨k, by omega⟩
      have hi : i + 1 = ⟨k + 1, hk⟩ := Fin.ext (Fin.val_add_one_of_lt' hk)
      rw [← hi]
      exact (ih i.isLt).trans (step i)
  apply (altGraph n).connected_iff_exists_forall_reachable.mpr
  refine ⟨.inl 0, ?_⟩
  rintro (i | i)
  · exact left i.val i.isLt
  · exact (left i.val i.isLt).trans (altRed i).reachable

open scoped Classical in
private theorem alt_regular {n : ℕ} [NeZero n] (hn : 2 ≤ n) :
    (altGraph n).IsRegularOfDegree 2 := by
  classical
  have h1 : (1 : Fin n) ≠ 0 := by
    intro he
    have he' := congrArg Fin.val he
    simp [Nat.mod_eq_of_lt (show 1 < n by omega)] at he'
  intro v
  rw [← card_neighborFinset_eq_degree]
  cases v with
  | inl i =>
    have hs : (altGraph n).neighborFinset (.inl i) = {.inr i, .inr (i - 1)} := by
      ext x
      rw [mem_neighborFinset]
      cases x with
      | inl j => simp [altGraph, altAdj]
      | inr j => simp [altGraph, altAdj, eq_sub_iff_add_eq, eq_comm (a := i)]
    rw [hs]
    apply Finset.card_pair
    intro he
    exact h1 (sub_eq_self.mp (Sum.inr.inj he).symm)
  | inr i =>
    have hs : (altGraph n).neighborFinset (.inr i) = {.inl i, .inl (i + 1)} := by
      ext x
      rw [mem_neighborFinset]
      cases x <;> simp [altGraph, altAdj]
    rw [hs]
    apply Finset.card_pair
    intro he
    exact h1 (add_left_cancel (show i + 1 = i + 0 by simpa using (Sum.inl.inj he).symm))

private theorem alt_edgeSet (n : ℕ) [NeZero n] :
    (altGraph n).edgeSet =
      Set.range (fun i : Fin n => s((.inl i : Fin n ⊕ Fin n), .inr i)) ∪
      Set.range (fun i : Fin n => s((.inl (i + 1) : Fin n ⊕ Fin n), .inr i)) := by
  ext e
  induction e using Sym2.ind with
  | h u v =>
    cases u <;> cases v <;>
      simp [altGraph, altAdj, Set.mem_range, Sym2.eq, Sym2.rel_iff'] <;> grind

variable {A B : Type*}

/-- Blue edges for a cyclically ordered matching: keep the current right endpoint and
use the next left endpoint. -/
abbrev cyclicGridBlue (L : List (A × B)) : List (A × B) :=
  List.zipWith (fun x y => (y.1, x.2)) L (L.rotate 1)

private theorem mem_cyclicGridBlue {L : List (A × B)} [NeZero L.length] {p : A × B} :
    p ∈ cyclicGridBlue L ↔ ∃ i : Fin L.length, ((L.get (i + 1)).1, (L.get i).2) = p := by
  have hlen : (cyclicGridBlue L).length = L.length := by simp [cyclicGridBlue]
  have hget (i : Fin L.length) : (cyclicGridBlue L)[i.val]'(hlen.symm ▸ i.isLt) =
      ((L.get (i + 1)).1, (L.get i).2) := by
    simp [cyclicGridBlue, Fin.add_def, Nat.add_mod_mod]
  constructor
  · intro hp
    obtain ⟨k, hk, hkp⟩ := List.mem_iff_getElem.mp hp
    let i : Fin L.length := ⟨k, hlen ▸ hk⟩
    exact ⟨i, (hget i).symm.trans hkp⟩
  · rintro ⟨i, rfl⟩
    rw [← hget]
    exact List.getElem_mem _

private theorem list_injective_get_map {X Y : Type*} (L : List X) (u : X → Y)
    (h : (L.map u).Nodup) : Function.Injective (fun i : Fin L.length => u (L.get i)) := by
  intro i j he
  apply Fin.ext
  apply (@List.Nodup.getElem_inj_iff _ _ h i.val (by simp) j.val (by simp)).mp
  simpa using he

open scoped Classical in
/-- Realize a simple cyclic ordering of grid edges as a connected 2-regular subgraph.
The edge set is expressed in the ambient vertex type, so that the equality also specifies
which chords (if present in `G`) are omitted. -/
theorem realize_cyclic_grid {V : Type*} [Fintype V] (G : SimpleGraph V) (f : A → V) (g : B → V)
    (hf : Function.Injective f) (hg : Function.Injective g)
    (hfg : Disjoint (Set.range f) (Set.range g))
    (L : List (A × B)) (hlen : 2 ≤ L.length) (hfst : (L.map Prod.fst).Nodup)
    (hsnd : (L.map Prod.snd).Nodup)
    (hadj : ∀ p ∈ L ++ cyclicGridBlue L, G.Adj (f p.1) (g p.2)) :
    ∃ H : G.Subgraph, H.coe.Connected ∧ H.coe.IsRegularOfDegree 2 ∧
      H.edgeSet = (fun p : A × B => s(f p.1, g p.2)) '' {p | p ∈ L ++ cyclicGridBlue L} := by
  classical
  have : NeZero L.length := ⟨by omega⟩
  let left (i : Fin L.length) := f (L.get i).1
  let right (i : Fin L.length) := g (L.get i).2
  have hred (i : Fin L.length) : G.Adj (left i) (right i) :=
    hadj _ (List.mem_append_left _ (L.get_mem i))
  have hblue (i : Fin L.length) : G.Adj (left (i + 1)) (right i) :=
    hadj _ (List.mem_append_right _ (mem_cyclicGridBlue.mpr ⟨i, rfl⟩))
  let φ : altGraph L.length →g G := {
    toFun := Sum.elim left right
    map_rel' := by
      rintro (i | i) (j | j) h
      · exact False.elim h
      · rcases (show i = j ∨ i = j + 1 from h) with rfl | rfl
        · exact hred _
        · exact hblue _
      · rcases (show j = i ∨ j = i + 1 from h) with rfl | rfl
        · exact (hred _).symm
        · exact (hblue _).symm
      · exact False.elim h }
  have hφ : Function.Injective φ := by
    apply Sum.elim_injective.mpr
    refine ⟨hf.comp (list_injective_get_map L _ hfst),
      hg.comp (list_injective_get_map L _ hsnd), ?_⟩
    intro i j he
    exact Set.disjoint_left.mp hfg (Set.mem_range_self (L.get i).1) ⟨(L.get j).2, he.symm⟩
  let C := φ.toCopy hφ
  refine ⟨C.toSubgraph, C.isoToSubgraph.connected_iff.mp (alt_connected L.length), ?_, ?_⟩
  · intro v
    obtain ⟨u, rfl⟩ := C.isoToSubgraph.surjective v
    exact (C.isoToSubgraph.degree_eq u).trans (alt_regular hlen u)
  · change (Subgraph.map φ ⊤).edgeSet = _
    rw [Subgraph.edgeSet_map, Subgraph.edgeSet_top, alt_edgeSet]
    apply Set.Subset.antisymm
    · rintro e ⟨_, (⟨i, rfl⟩ | ⟨i, rfl⟩), rfl⟩
      · exact ⟨L.get i, List.mem_append_left _ (L.get_mem i), rfl⟩
      · exact ⟨_, List.mem_append_right _ (mem_cyclicGridBlue.mpr ⟨i, rfl⟩), rfl⟩
    · rintro e ⟨p, hp, rfl⟩
      rcases List.mem_append.mp hp with hp | hp
      · obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hp
        exact ⟨_, Or.inl ⟨i, rfl⟩, rfl⟩
      · obtain ⟨i, rfl⟩ := mem_cyclicGridBlue.mp hp
        exact ⟨_, Or.inr ⟨i, rfl⟩, rfl⟩

open scoped Classical in
/-- A single grid edge gives a one-edge subgraph, with the given ambient edge as its
entire edge set. Neither injectivity nor disjoint ranges are needed here. -/
theorem realize_grid_edge {V : Type*} [Fintype V] (G : SimpleGraph V) (f : A → V) (g : B → V)
    (a : A) (b : B) (hab : G.Adj (f a) (g b)) :
    ∃ H : G.Subgraph, H.coe.edgeFinset.card = 1 ∧ H.edgeSet = {s(f a, g b)} := by
  classical
  let H := G.subgraphOfAdj hab
  have hE : H.edgeSet = {s(f a, g b)} := edgeSet_subgraphOfAdj hab
  refine ⟨H, ?_, hE⟩
  calc
    H.coe.edgeFinset.card = H.coe.edgeSet.ncard := (Set.ncard_eq_toFinset_card' _).symm
    _ = (Sym2.map (fun v : H.verts => (v : V)) '' H.coe.edgeSet).ncard :=
      (Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)).symm
    _ = 1 := by rw [H.image_coe_edgeSet_coe, hE, Set.ncard_singleton]

end Erdos184.Bip
