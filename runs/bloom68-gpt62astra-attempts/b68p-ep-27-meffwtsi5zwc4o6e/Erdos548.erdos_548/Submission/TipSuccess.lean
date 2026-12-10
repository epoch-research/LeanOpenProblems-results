import Submission.TipCore

/-! Successful leaf scans: the skipped prefix becomes the last block at the parent,
while the first neighbor labels the new leaf. -/
namespace Erdos548.Tip

open SimpleGraph Finset

variable {V W : Type*}

private theorem first_split {P : W → Prop} (l : List W) (h : ¬ ∀ x ∈ l, ¬ P x) :
    ∃ B w U, l = B ++ w :: U ∧ P w ∧ ∀ x ∈ B, ¬ P x := by
  induction l with
  | nil => simp at h
  | cons y l ih =>
    by_cases hy : P y
    · exact ⟨[], y, l, rfl, hy, by simp⟩
    · obtain ⟨B, w, U, hcut, hw, hB⟩ := ih (by simpa [hy] using h)
      exact ⟨y :: B, w, U, by simp [hcut], hw, by simpa [hy] using hB⟩

private theorem image_notMem_free [Fintype V] [Fintype W] {T : SimpleGraph V}
    [DecidableRel T.Adj] {G : SimpleGraph W} (a : Rec T G) (x : V) : a.f x ∉ a.free := by
  have hd := (univ : Finset W).nodup
  rw [← a.mass] at hd
  apply Multiset.disjoint_left.mp (Multiset.disjoint_of_nodup_add (Multiset.nodup_add.mp hd).1)
  exact Multiset.mem_sum.mpr ⟨x, mem_univ _, Multiset.mem_add.mpr (.inl (Multiset.mem_singleton_self _))⟩

/-- Extend a copy across the leaf, preserving its restriction to the complement. -/
private theorem extend_leaf_copy {T : SimpleGraph V} {G : SimpleGraph W} {v : V}
    (r : ({v}ᶜ : Set V)) (hpar : ∀ x, T.Adj v x → x = r.val)
    (f : (T.induce {v}ᶜ).Copy G) {w : W} (hfresh : ∀ x, f x ≠ w) (hadj : G.Adj w (f r)) :
    ∃ F : T.Copy G, F v = w ∧ ∀ x : ({v}ᶜ : Set V), F x.val = f x := by
  classical
  let e (x : V) := if hx : x = v then w else f ⟨x, hx⟩
  have ev : e v = w := dif_pos rfl
  have eold (x : ({v}ᶜ : Set V)) : e x.val = f x := dif_neg x.prop
  have emap {x y : V} (hxy : T.Adj x y) : G.Adj (e x) (e y) := by
    by_cases hx : x = v
    · subst x
      rw [hpar y hxy, ev, eold]
      exact hadj
    by_cases hy : y = v
    · subst y
      rw [hpar x hxy.symm, eold, ev]
      exact hadj.symm
    rw [eold ⟨x, hx⟩, eold ⟨y, hy⟩]
    exact f.toHom.map_adj (show (T.induce {v}ᶜ).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
  have einj : Function.Injective e := by
    intro x y h
    by_cases hx : x = v <;> by_cases hy : y = v
    · exact hx.trans hy.symm
    · rw [hx, ev, eold ⟨y, hy⟩] at h
      exact (hfresh _ h.symm).elim
    · rw [hy, ev, eold ⟨x, hx⟩] at h
      exact (hfresh _ h).elim
    · rw [eold ⟨x, hx⟩, eold ⟨y, hy⟩] at h
      exact congrArg Subtype.val (f.injective h)
  exact ⟨⟨⟨e, emap⟩, einj⟩, ev, eold⟩

variable [Fintype V] [Fintype W] [DecidableEq V]
  (T : SimpleGraph V) [DecidableRel T.Adj] (G : SimpleGraph W) (v : V)

private theorem degree_erase (x : ({v}ᶜ : Set V)) :
    (T.induce {v}ᶜ).degree x = ((T.neighborFinset x.val).erase v).card := by
  have he : T.neighborFinset x.val ∩ ({v}ᶜ : Set V).toFinset = (T.neighborFinset x.val).erase v := by
    ext y
    simp [and_comm]
  simpa only [card_map, he, card_neighborFinset_eq_degree] using
    congrArg Finset.card (map_neighborFinset_induce (G := T) x)

/-- Exactly one old block budget grows by one. Positivity of the old parent degree
is needed here because the budgets use natural subtraction. -/
private theorem leaf_budgets (r : ({v}ᶜ : Set V)) (hpar : ∀ x, T.Adj v x ↔ x = r.val)
    (hTree : T.IsTree) (hN : 3 ≤ Fintype.card V) :
    T.degree v = 1 ∧ ∀ x : ({v}ᶜ : Set V),
      (T.induce {v}ᶜ).degree x - 1 + (if x = r then 1 else 0) = T.degree x.val - 1 := by
  have hadj := (hpar r.val).mpr rfl
  have hv : T.degree v = 1 := degree_eq_one_iff_existsUnique_adj.mpr
    ⟨r.val, hadj, fun x => (hpar x).mp⟩
  refine ⟨hv, fun x => ?_⟩
  by_cases hx : x = r
  · subst x
    have : Nontrivial ({v}ᶜ : Set V) := Fintype.one_lt_card_iff_nontrivial.mp (by
      rw [Fintype.card_compl_set, Set.card_singleton]
      omega)
    have hp := (hTree.connected.induce_compl_singleton_of_degree_eq_one hv).preconnected.degree_pos_of_nontrivial r
    have hd : (T.induce {v}ᶜ).degree r + 1 = T.degree r.val := by
      rw [degree_erase]
      exact card_erase_add_one ((T.mem_neighborFinset _ _).mpr hadj.symm)
    rw [if_pos rfl]
    omega
  · have hn : v ∉ T.neighborFinset x.val := fun h =>
      hx (Subtype.ext ((hpar x.val).mp ((T.mem_neighborFinset _ _).mp h).symm))
    simp [hx, degree_erase, erase_eq_of_notMem hn]

private theorem sum_leaf {M : Type*} [AddCommMonoid M] (f : V → M) :
    ∑ x, f x = f v + ∑ x : ({v}ᶜ : Set V), f x.val := by
  rw [Fintype.sum_eq_add_sum_compl v]
  exact congrArg (f v + ·) (Finset.sum_subtype _ (by simp) f)

/-- Existence with the field equations used to read the input back. -/
private theorem exists_extension (r : ({v}ᶜ : Set V)) (hpar : ∀ x, T.Adj v x ↔ x = r.val)
    (hTree : T.IsTree) (hN : 3 ≤ Fintype.card V) (a : Rec (T.induce {v}ᶜ) G) (ha : ¬ Failed r a) :
    ∃ (b : Rec T G) (B : List W), (∀ x : ({v}ᶜ : Set V), b.f x.val = a.f x) ∧
      (∀ x : ({v}ᶜ : Set V), b.blocks x.val = a.blocks x ++ (if x = r then [B] else [])) ∧
      a.free = B ++ b.f v :: b.free ∧ b.tail = a.tail := by
  obtain ⟨B, w, U, hcut, hw, hB⟩ := first_split a.free ha
  have hmem : w ∈ a.free := by simp [hcut]
  obtain ⟨F, hFv, hFold⟩ := extend_leaf_copy r (fun x => (hpar x).mp) a.f
    (fun x he => image_notMem_free a x (he ▸ hmem)) hw.symm
  let blocks (y : V) : List (List W) := if hy : y = v then [] else
    a.blocks ⟨y, hy⟩ ++ (if (⟨y, hy⟩ : ({v}ᶜ : Set V)) = r then [B] else [])
  have bv : blocks v = [] := dif_pos rfl
  have bold (x : ({v}ᶜ : Set V)) : blocks x.val = a.blocks x ++ (if x = r then [B] else []) :=
    dif_neg x.prop
  obtain ⟨hv, hbudget⟩ := leaf_budgets T v r hpar hTree hN
  have lens (y : V) : (blocks y).length = T.degree y - 1 := by
    by_cases hy : y = v
    · subst y
      simp [bv, hv]
    let x : ({v}ᶜ : Set V) := ⟨y, hy⟩
    change (blocks x.val).length = T.degree x.val - 1
    rw [bold, List.length_append, a.lens, ← hbudget]
    by_cases hx : x = r <;> simp [hx]
  have neg (y : V) (D : List W) (hD : D ∈ blocks y) : ∀ z ∈ D, ¬ G.Adj (F y) z := by
    by_cases hy : y = v
    · simp [hy, bv] at hD
    let x : ({v}ᶜ : Set V) := ⟨y, hy⟩
    rw [bold x] at hD
    rw [hFold x]
    rcases List.mem_append.mp hD with hD | hD
    · exact a.neg x D hD
    · by_cases hx : x = r
      · have hDB : D = B := by simpa [hx] using hD
        simpa only [hx, hDB] using hB
      · simp [hx] at hD
  have hm (x : ({v}ᶜ : Set V)) : {F x.val} + ((blocks x.val).flatten : Multiset W) =
      ({a.f x} + ((a.blocks x).flatten : Multiset W)) + (if x = r then (B : Multiset W) else 0) := by
    by_cases hx : x = r <;> simp [bold, hFold, hx]
  have mass : (∑ y, ({F y} + ((blocks y).flatten : Multiset W))) + (U : Multiset W) +
      (a.tail : Multiset W) = (univ : Finset W).val := by
    rw [← a.mass, sum_leaf v, hcut]
    simp only [hFv, bv, List.flatten_nil, Multiset.coe_nil, add_zero, hm, Finset.sum_add_distrib,
      Finset.sum_ite_eq', mem_univ, if_true, ← Multiset.coe_add, ← Multiset.cons_coe,
      ← Multiset.singleton_add]
    ac_rfl
  exact ⟨⟨F, blocks, U, a.tail, lens, neg, mass⟩, B, hFold, bold, by simpa [hFv] using hcut, rfl⟩

/-- Successful records on the complement of a leaf inject into records on the full tree.
The first neighbor in `free` is recoverable at the leaf, and the skipped prefix is
recoverable as the last block at its parent. -/
noncomputable def successEmbedding (r : ({v}ᶜ : Set V)) (hpar : ∀ x, T.Adj v x ↔ x = r.val)
    (hTree : T.IsTree) (hN : 3 ≤ Fintype.card V) :
    {a : Rec (T.induce {v}ᶜ) G // ¬ Failed r a} ↪ Rec T G := by
  choose enc B hf hb hfree htail using fun a : {a : Rec (T.induce {v}ᶜ) G // ¬ Failed r a} =>
    exists_extension T G v r hpar hTree hN a.val a.prop
  refine ⟨enc, ?_⟩
  intro a d he
  have hblocks (x : ({v}ᶜ : Set V)) := (hb a x).symm.trans
    ((congrArg (fun b : Rec T G => b.blocks x.val) he).trans (hb d x))
  have hr : a.val.blocks r = d.val.blocks r ∧ B a = B d := by
    simpa [List.append_singleton_inj] using hblocks r
  apply Subtype.ext
  refine Rec.ext (Copy.ext (fun x => ?_)) (funext (fun x => ?_)) ?_ ?_
  · rw [← hf a, ← hf d, he]
  · by_cases hx : x = r
    · exact hx ▸ hr.1
    · simpa [hx] using hblocks x
  · rw [hfree a, hfree d, hr.2, he]
  · rw [← htail a, ← htail d, he]

end Erdos548.Tip
