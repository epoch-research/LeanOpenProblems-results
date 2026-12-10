import Submission.TipCore
import Submission.TipRootData

namespace Erdos548.Tip

open Finset SimpleGraph

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
  {T : SimpleGraph V} [DecidableRel T.Adj] {G : SimpleGraph W} {r : V}

private def children (rt : Rooting T r) (v : V) : Finset V :=
  (univ.erase r).filter (fun c => rt.par c = v)

/-- The root has one more block to distribute than its list of skipped blocks. -/
private def pieces (r : V) (a : Rec T G) (v : V) : List (List W) :=
  a.blocks v ++ (if v = r then [a.free] else [])

private theorem pieces_length (rt : Rooting T r) (a : Rec T G) (v : V) :
    (pieces r a v).length = (children rt v).card := by
  rw [children, rt.count]
  by_cases h : v = r
  · subst v
    simp [pieces, a.lens]
  · simp [pieces, h, a.lens]

private def pieceAt (rt : Rooting T r) (a : Rec T G) (v : V)
    (i : Fin (children rt v).card) : List W :=
  (pieces r a v).get (i.cast (pieces_length rt a v).symm)

private theorem gather_pieces (rt : Rooting T r) (a : Rec T G) (v : V) :
    List.ofFn (pieceAt rt a v) = pieces r a v := by
  apply List.ext_getElem
  · simp [pieces_length rt a v]
  · intro i hi hj
    simp [pieceAt]

/-- Use the same child numbering for every record, regardless of the block contents. -/
private noncomputable def assigned (rt : Rooting T r) (a : Rec T G) (c : V) : List W :=
  if h : c = r then [] else
    pieceAt rt a (rt.par c) ((children rt (rt.par c)).equivFin ⟨c, by simp [children, h]⟩)

private theorem assigned_child (rt : Rooting T r) (a : Rec T G) (v : V) (c : children rt v) :
    assigned rt a c = pieceAt rt a v ((children rt v).equivFin c) := by
  obtain ⟨c, hc⟩ := c
  obtain ⟨hn, hp⟩ : c ≠ r ∧ rt.par c = v := by simpa [children] using hc
  subst v
  simp [assigned, hn]

private theorem pieces_neg (a : {a : Rec T G // Failed r a}) (v : V) (b : List W)
    (hb : b ∈ pieces r a.1 v) : ∀ x ∈ b, ¬G.Adj (a.1.f v) x := by
  rcases List.mem_append.mp hb with hb | hb
  · exact a.1.neg v b hb
  · by_cases h : v = r
    · subst v
      have he : b = a.1.free := by simpa using hb
      exact he ▸ a.2
    · simp [h] at hb

private abbrev slots (rt : Rooting T r) : List (V × V) :=
  rt.order.map (fun c => (rt.par c, c))

private theorem mem_order (rt : Rooting T r) (c : V) : c ∈ rt.order ↔ c ≠ r :=
  rt.perm.mem_iff.trans (by simp)

private noncomputable def transcript (rt : Rooting T r) (a : {a : Rec T G // Failed r a}) :
    CyclicTips.Record G.Adj r (slots rt) where
  f := a.1.f
  B := assigned rt a.1
  tail := a.1.tail
  root_empty := by simp [assigned]
  valid := by
    intro e he
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
    have hn := (mem_order rt c).mp hc
    refine ⟨a.1.f.toHom.map_rel' (rt.adj c hn), pieces_neg a (rt.par c) _ ?_⟩
    simp only [assigned, dif_neg hn, pieceAt]
    exact List.get_mem ..

private theorem transcript_injective (rt : Rooting T r) :
    Function.Injective (transcript (G := G) rt) := by
  intro a b h
  have hB : assigned rt a.1 = assigned rt b.1 := congrArg CyclicTips.Record.B h
  have hp (v : V) : pieces r a.1 v = pieces r b.1 v := by
    rw [← gather_pieces rt a.1 v, ← gather_pieces rt b.1 v]
    apply congrArg List.ofFn
    funext i
    obtain ⟨c, rfl⟩ := (children rt v).equivFin.surjective i
    exact (assigned_child rt a.1 v c).symm.trans ((congrFun hB c).trans (assigned_child rt b.1 v c))
  have hr : a.1.blocks r = b.1.blocks r ∧ a.1.free = b.1.free := by
    simpa [pieces, List.append_singleton_inj] using hp r
  apply Subtype.ext
  refine Rec.ext (DFunLike.coe_injective (congrArg CyclicTips.Record.f h)) ?_ hr.2
    (congrArg CyclicTips.Record.tail h)
  funext v
  by_cases hv : v = r
  · exact hv ▸ hr.1
  · simpa [pieces, hv] using hp v

/-- Summing the assigned blocks over one fiber is flattening the original list of pieces. -/
private theorem fiber_mass (rt : Rooting T r) (a : Rec T G) (v : V) :
    ∑ c ∈ children rt v, (assigned rt a c : Multiset W) =
      ((pieces r a v).flatten : Multiset W) := by
  rw [← Finset.sum_coe_sort]
  calc
    _ = ∑ c : children rt v, (pieceAt rt a v ((children rt v).equivFin c) : Multiset W) := by
      apply Finset.sum_congr rfl
      intro c _
      rw [assigned_child rt a v c]
    _ = ∑ i, (pieceAt rt a v i : Multiset W) :=
      (children rt v).equivFin.sum_comp (fun i => (pieceAt rt a v i : Multiset W))
    _ = _ := by
      rw [← Multiset.coe_join, Multiset.join, Multiset.sum_coe, ← gather_pieces rt a v,
        List.map_ofFn, List.sum_ofFn]
      rfl

private theorem pieces_mass (r : V) (a : Rec T G) (v : V) :
    ((pieces r a v).flatten : Multiset W) =
      ((a.blocks v).flatten : Multiset W) + (if v = r then (a.free : Multiset W) else 0) := by
  by_cases h : v = r <;> simp [pieces, h]

private theorem assigned_mass (rt : Rooting T r) (a : Rec T G) :
    ∑ c ∈ univ.erase r, (assigned rt a c : Multiset W) =
      (∑ v, ((a.blocks v).flatten : Multiset W)) + (a.free : Multiset W) := by
  rw [← (univ.erase r).sum_fiberwise rt.par]
  change (∑ v, ∑ c ∈ children rt v, _) = _
  simp_rw [fiber_mass, pieces_mass]
  simp [Finset.sum_add_distrib]

private theorem spell_mass {R U : Type*} (par : R → R) (f : R → U) (B : R → List U)
    (tail : List U) (l : List R) :
    (CyclicTips.spell f B tail (l.map (fun c => (par c, c))) : Multiset U) =
      (l.map (fun c => {f c} + (B c : Multiset U))).sum + (tail : Multiset U) := by
  induction l with
  | nil => simp [CyclicTips.spell]
  | cons c l ih =>
    simp only [List.map_cons, CyclicTips.spell, ← Multiset.coe_add, ← Multiset.cons_coe,
      ← Multiset.singleton_add, ih, List.sum_cons]
    ac_rfl

private theorem word_mass (rt : Rooting T r) (a : {a : Rec T G // Failed r a}) :
    (CyclicTips.encode (transcript rt a) : Multiset W) = (univ : Finset W).val := by
  change (↑(a.1.f r :: CyclicTips.spell a.1.f (assigned rt a.1) a.1.tail (slots rt)) :
    Multiset W) = _
  rw [← Multiset.cons_coe, ← Multiset.singleton_add, spell_mass, (rt.perm.map _).sum_eq,
    Finset.sum_map_toList, Finset.sum_add_distrib, assigned_mass]
  rw [← a.1.mass, Finset.sum_add_distrib,
    ← univ.add_sum_erase (fun v => ({a.1.f v} : Multiset W)) (mem_univ r)]
  ac_rfl

/-- Failed records spell distinct permutations of the physical labels. -/
theorem fail_bound {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (G : SimpleGraph W) (r : V) (rt : Rooting T r) :
    Nat.card {a : Rec T G // Failed r a} ≤ (Fintype.card W).factorial := by
  classical
  have henc := CyclicTips.encode_injective (adj := G.Adj) rt.ready (by
    intro v
    by_cases h : v = r
    · exact Or.inl h
    · exact Or.inr ⟨rt.par v, List.mem_map.mpr ⟨v, (mem_order rt v).mpr h, rfl⟩⟩)
  let words := (univ : Finset W).toList.permutations.toFinset
  let code (a : {a : Rec T G // Failed r a}) : words :=
    ⟨CyclicTips.encode (transcript rt a), List.mem_toFinset.mpr (List.mem_permutations.mpr
      (Multiset.coe_eq_coe.mp ((word_mass rt a).trans (Finset.coe_toList univ).symm)))⟩
  calc
    _ ≤ Nat.card ↥words := Nat.card_le_card_of_injective code
      (fun _ _ h => transcript_injective rt (henc (congrArg Subtype.val h)))
    _ = words.card := Nat.card_eq_finsetCard words
    _ ≤ (univ : Finset W).toList.permutations.length := List.toFinset_card_le _
    _ = _ := by rw [List.length_permutations, length_toList, card_univ]

end Erdos548.Tip
