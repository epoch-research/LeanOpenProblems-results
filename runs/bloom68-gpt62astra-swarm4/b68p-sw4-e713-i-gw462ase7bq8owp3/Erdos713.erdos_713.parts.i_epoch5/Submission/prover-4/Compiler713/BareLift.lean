import Submission.Compiler713.Bare
import Submission.Compiler713.Lift

/-! # Lifting the two finite obstructions in a contracted robust base
Only the complete tiles of the base and the robust buses are used. The
projection in `from_square` deliberately splits a single logical line bundle
between the two common bags. -/

namespace Compiler713.Bare
open Finset SimpleGraph

abbrev Slots := Core Point Line Port 14
abbrev K₀ := cutoff Point Line Port 14 57


private def idx : Port → Fin 28
  | .abpA => 1
  | .abpB => 2
  | .abpP => 3
  | .cdpC => 4
  | .cdpD => 5
  | .cdpP => 6
  | .acqA => 7
  | .acqC => 8
  | .acqQ => 9
  | .bdqB => 10
  | .bdqD => 11
  | .bdqQ => 12
  | .adrA => 13
  | .adrD => 14
  | .adrR => 15
  | .bcrB => 16
  | .bcrC => 17
  | .bcrR => 18
  | .pqP => 19
  | .pqQ => 20
  | .prP => 21
  | .prR => 22

private def bareAlloc : Slots → (Point ⊕ Line) × Fin 28
  | .inl (.inl p) => (.inl p,0)
  | .inl (.inr z) => (.inl (group z),idx z)
  | .inr (l,k) => (.inr l,k.castLE (by decide))

private lemma bareAlloc_inj : Function.Injective bareAlloc := by
  have hpos : ∀ z, idx z ≠ 0 := by decide
  have hi : Function.Injective idx := by decide
  rintro ((p|z)|⟨l,k⟩) ((q|w)|⟨m,j⟩) h <;> simp [bareAlloc] at h ⊢ <;> grind only

variable {V B : Type*} (G : SimpleGraph V) (base : SimpleGraph B) (bag : B × Fin 28 ↪ V)

/-- An ordinary copy of the bare logical B lifts. The map on roles is
injective as a map from the disjoint sum, so this statement is directly
applicable to a literal ordinary-graph subgraph of the contracted base. -/
theorem from_B
    (cross : ∀ {i j : B × Fin 28}, base.Adj i.1 j.1 → G.Adj (bag i) (bag j))
    (rob : ∀ {i j : B × Fin 28}, i.1=j.1 → i≠j → Robust G 57 K₀ (bag i) (bag j))
    (v : Point ⊕ Line ↪ B)
    (edges : ∀ z l, carrier z=some l → base.Adj (v (.inl (group z))) (v (.inr l))) : S ⊑ G := by
  let emb : Slots ↪ B × Fin 28 := (⟨bareAlloc,bareAlloc_inj⟩ : Slots ↪ (Point ⊕ Line) × Fin 28).trans
    (v.prodMap (Function.Embedding.refl _))
  apply lift_table H G base bag cross rob emb
  · intro z l k hk
    apply edges
    rcases hk with ⟨_,hz⟩ | h | h
    · exact hz
    · exact h ▸ H.ca _
    · exact h ▸ H.cb _
  · intro z; rfl

private abbrev Shape := Fin 4 ⊕ Fin 5

private def conn : Fin 4 → Fin 4 → Prop := fun i j => i.val<2 ∧ 2≤j.val

private def need : Shape → Shape → Prop
  | .inl i, .inl j => conn i j
  | .inl i, .inr _ => i=0
  | _, _ => False

private instance : DecidableRel need := by
  rintro (x|x) (y|y) <;> simp only [need,conn] <;> infer_instance

private def splitPt : Point ⊕ Port → Shape × Fin 28
  | .inl .A => (.inl 1,0)
  | .inl .B => (.inl 0,0)
  | .inl .C => (.inl 0,1)
  | .inl .D => (.inl 0,2)
  | .inl .P => (.inl 0,3)
  | .inl .Q => (.inl 0,4)
  | .inl .R => (.inl 0,5)
  | .inr .abpA => (.inl 1,1)
  | .inr .abpB => (.inl 0,6)
  | .inr .abpP => (.inl 0,7)
  | .inr .cdpC => (.inl 0,8)
  | .inr .cdpD => (.inl 0,9)
  | .inr .cdpP => (.inl 0,10)
  | .inr .acqA => (.inl 1,2)
  | .inr .acqC => (.inl 0,11)
  | .inr .acqQ => (.inl 0,12)
  | .inr .bdqB => (.inl 0,13)
  | .inr .bdqD => (.inl 0,14)
  | .inr .bdqQ => (.inl 0,15)
  | .inr .adrA => (.inl 1,3)
  | .inr .adrD => (.inl 0,16)
  | .inr .adrR => (.inl 0,17)
  | .inr .bcrB => (.inl 0,18)
  | .inr .bcrC => (.inl 0,19)
  | .inr .bcrR => (.inl 0,20)
  | .inr .pqP => (.inl 0,21)
  | .inr .pqQ => (.inl 0,22)
  | .inr .prP => (.inl 0,23)
  | .inr .prR => (.inl 0,24)

private def splitLn : Line → Fin 15 → Shape × Fin 28
  | .abp, k => (.inl 2, k.castLE (by decide))
  | .acq, k => if h : k.val<13 then (.inl 2,⟨15+k.val, by omega⟩)
                else (.inl 3,⟨k.val-13, by omega⟩)
  | .adr, k => (.inl 3, ⟨2+k.val, by omega⟩)
  | .cdp, k => (.inr 0,k.castLE (by decide))
  | .bdq, k => (.inr 1,k.castLE (by decide))
  | .bcr, k => (.inr 2,k.castLE (by decide))
  | .pq, k => (.inr 3,k.castLE (by decide))
  | .pr, k => (.inr 4,k.castLE (by decide))

private def splitAlloc : Slots → Shape × Fin 28 := Sum.elim splitPt (Function.uncurry splitLn)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
/-- The whole finite packing table, including hard-label injectivity. -/
private theorem table_ok : Function.Injective splitAlloc ∧
    (∀ (z : Port) (l : Line) (k : Fin 15), LineFlag H z l k →
      need (splitPt (.inr z)).1 (splitLn l k).1) ∧
    ∀ z : Port, (splitPt (.inl (group z))).1 = (splitPt (.inr z)).1 := by
  unfold LineFlag
  decide

/-- Any ordinary square with one vertex of degree at least 9 suffices in this
base. The five extra star leaves and the four square vertices are all distinct. -/
theorem from_square [Fintype B] [DecidableRel base.Adj]
    (cross : ∀ {i j : B × Fin 28}, base.Adj i.1 j.1 → G.Adj (bag i) (bag j))
    (rob : ∀ {i j : B × Fin 28}, i.1=j.1 → i≠j → Robust G 57 K₀ (bag i) (bag j))
    (a : Fin 4 ↪ B) (sq : ∀ i j : Fin 4, i.val<2 → 2≤j.val → base.Adj (a i) (a j))
    (deg : 9 ≤ base.degree (a 0)) : S ⊑ G := by
  classical
  let used := (univ : Finset (Fin 4)).image a
  let U := base.neighborFinset (a 0) \ used
  have hu : used.card ≤ 4 := by simpa using (card_image_le (f:=a) (s:=univ))
  have hU : 5 ≤ U.card := by
    have h := card_le_card_sdiff_add_card (s:=base.neighborFinset (a 0)) (t:=used)
    change _ ≤ U.card + _ at h
    rw [base.card_neighborFinset_eq_degree] at h
    omega
  obtain ⟨leaf⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin 5) (β:=U) (by simpa using hU)
  have fresh (k) (j) : (leaf k).val ≠ a j := fun he => (mem_sdiff.mp (leaf k).property).2
    (he ▸ mem_image_of_mem _ (mem_univ j))
  let v : Shape ↪ B := ⟨Sum.elim a (fun k => (leaf k).val), by
    rintro (i|k) (j|l) h
    · exact congrArg Sum.inl (a.injective h)
    · exact (fresh l i h.symm).elim
    · exact (fresh k j h).elim
    · exact congrArg Sum.inr (leaf.injective (Subtype.ext h))⟩
  have vk {i j : Shape} (h : need i j) : base.Adj (v i) (v j) := by
    rcases i with i|i <;> rcases j with j|j
    · exact sq i j h.1 h.2
    · change i=0 at h; rw [h]; exact (base.mem_neighborFinset _ _).mp (mem_sdiff.mp (leaf j).property).1
    · exact False.elim h
    · exact False.elim h
  let emb : Slots ↪ B × Fin 28 := (⟨splitAlloc, table_ok.1⟩ : Slots ↪ Shape × Fin 28).trans
    (v.prodMap (Function.Embedding.refl _))
  apply lift_table H G base bag cross rob emb
  · exact fun h => vk (table_ok.2.1 _ _ _ h)
  · exact fun z => congrArg v (table_ok.2.2 z)

end Compiler713.Bare
