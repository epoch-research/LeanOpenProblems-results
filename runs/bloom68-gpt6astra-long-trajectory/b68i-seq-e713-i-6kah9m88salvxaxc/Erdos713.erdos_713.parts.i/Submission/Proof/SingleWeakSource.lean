import Submission.Proof.SingleWeakBlock
import Submission.Proof.SingleWeakLock
import Submission.Proof.WeakSourceAssembly

/-! Literal 48/71 seed plus sixteen globally fresh seven-vertex locks.
Private centers, not arbitrary opposite-shore vertices, root every lock. -/
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
open Finset WeakSector WeakSector.SourcePlan
open scoped Classical
namespace SingleWeak
attribute [local instance 2000] WeakSector.graphDecidable
variable {V : Type*}

structure OrientedSeed (K : SimpleGraph V) (X : Set V) where
  copy : seedGraph.Copy K
  black : ∀ i, copy (centerIndex i) ∈ X

def blockPort (i : Fin 16) : Fin 5 := if i.val%2 = 0 then 0 else 2
def blockCenter (i : Fin 16) : Fin 5 := if i.val%2 = 0 then 3 else 4
def slot (j : Fin 8) (k : Fin 2) : Fin 16 := ⟨2*j.val+k.val,by omega⟩
def blockTag : SeedTag → Fin 8 ⊕ (Fin 8 × Fin 5)
  | .inl (.inl i) => .inl i
  | .inl (.inr i) => .inr (blockSlot i,blockPort i)
  | .inr (.inl j) => .inr (j,1)
  | .inr (.inr i) => .inr (blockSlot i,blockCenter i)
theorem blockTag_injective : Function.Injective blockTag := by decide +kernel
theorem slot_parity : ∀ i, if i.val%2 = 0 then slot (blockSlot i) 0 = i else slot (blockSlot i) 1 = i := by decide +kernel
theorem seedTag_center : ∀ i, seedTag (centerIndex i) = .inr (.inr i) := by decide +kernel

/-- Eight fresh five-vertex blocks, not a marked subdivision assumption. -/
theorem seed_from_blocks (K : SimpleGraph V) (X : Set V) (p : Fin 8 → V)
    (hp : Function.Injective p) (f : Fin 8 → Fin 5 → V)
    (hf : Function.Injective (fun j : Fin 8 × Fin 5 => f j.1 j.2))
    (hfresh : ∀ j k, f j k ∉ univ.image p)
    (hblock : ∀ j, BlockCertificate K X (p (anchorBlock j))
      (p (otherSlot (slot j 0))) (p (otherSlot (slot j 1))) (f j)) :
    Nonempty (OrientedSeed K X) := by
  let value : SeedTag → V := (Sum.elim p (fun j : Fin 8 × Fin 5 => f j.1 j.2)) ∘ blockTag
  have hinj : Function.Injective value := (seed_batches_injective p hp f hf hfresh).comp blockTag_injective
  have hpm (j : Fin 8) : K.Adj (p (anchorBlock j)) (f j 1) := (hblock j).2.2.1
  have hpa (i : Fin 16) : K.Adj (p (anchorSlot i)) (f (blockSlot i) (blockPort i)) := by
    unfold blockPort
    split_ifs
    · exact (hblock (blockSlot i)).1
    · exact (hblock (blockSlot i)).2.2.2.1
  have hqa (i : Fin 16) : K.Adj (p (otherSlot i)) (f (blockSlot i) (blockPort i)) := by
    have he := slot_parity i
    unfold blockPort
    split_ifs with hi
    · simp only [hi,if_true] at he
      simpa only [he] using (hblock (blockSlot i)).2.1
    · simp only [hi,if_false] at he
      simpa only [he] using (hblock (blockSlot i)).2.2.2.2.1
  have hab (i : Fin 16) : K.Adj (f (blockSlot i) (blockPort i)) (f (blockSlot i) (blockCenter i)) := by
    unfold blockPort blockCenter
    split_ifs
    · exact (hblock (blockSlot i)).2.2.2.2.2.1.symm
    · exact (hblock (blockSlot i)).2.2.2.2.2.2.2.2.1.symm
  have hbm (i : Fin 16) : K.Adj (f (blockSlot i) (blockCenter i)) (f (blockSlot i) 1) := by
    unfold blockCenter
    split_ifs
    · exact (hblock (blockSlot i)).2.2.2.2.2.2.1
    · exact (hblock (blockSlot i)).2.2.2.2.2.2.2.1
  have hbX (i : Fin 16) : f (blockSlot i) (blockCenter i) ∈ X := by
    unfold blockCenter
    split_ifs
    · exact (hblock (blockSlot i)).2.2.2.2.2.2.2.2.2.1
    · exact (hblock (blockSlot i)).2.2.2.2.2.2.2.2.2.2
  have he : ∀ x y, SeedRequired x y → K.Adj (value x) (value y) := by
    intro x y h
    rcases x with (x|x)|(x|x) <;> rcases y with (y|y)|(y|y) <;>
      simp only [SeedRequired] at h <;> simp only [value,Function.comp_apply,blockTag,Sum.elim_inl,Sum.elim_inr] <;> try contradiction
    · rcases h with rfl | rfl
      · exact hpa y
      · exact hqa y
    · subst x; exact hpm _
    · rcases h with rfl | rfl
      · exact (hpa x).symm
      · exact (hqa x).symm
    · subst y; exact hab x
    · subst y; exact (hpm _).symm
    · subst x; exact (hbm y).symm
    · subst y; exact (hab x).symm
    · subst y; exact hbm x
  let cp : seedGraph.Copy K := {
    toHom := { toFun := fun i => value (seedTag i)
               map_rel' := Finite713.edgeGraph_hom
                 (f := fun i => value (seedTag i)) (es := seedEdges)
                 (fun e he' => he _ _ (seed_edges_checked e he')) }
    injective' := hinj.comp seedTag_injective }
  refine ⟨⟨cp,?_⟩⟩
  intro i
  change value (seedTag (centerIndex i)) ∈ X
  rw [seedTag_center]
  exact hbX i

/-- All 160 source images and every one of the 247 actual source edges. -/
theorem complete_black_seed [Fintype V] (K : SimpleGraph V) (X : Set V) (seed : OrientedSeed K X)
    (hext : ∀ a b, b ∈ X → K.Adj b a → ∀ W : Finset V,
      a ∈ W → b ∈ W → W.card ≤ 160 → Nonempty (FreshLock K W a b)) :
    ∃ f : F160.graph.Copy K, ∀ i, f (seedSource i) = seed.copy i := by
  let S := univ.image (fun i : Fin 48 => seed.copy i)
  have hS : S.card ≤ 48 := card_image_le.trans (by simp)
  let P (i : Fin 16) (g : Fin 7 → V) := Finite713.LockCertificate K (earMap seed.copy g i)
  obtain ⟨f,hP,hfresh,hfi⟩ := fresh_batches (seed.copy 0) S 48 16 7 hS P (by
    intro i W hSW hW
    have hWi : W.card ≤ 160 := by have := i.isLt; omega
    have haW : seed.copy (outerIndex i) ∈ W := hSW (mem_image_of_mem _ (mem_univ _))
    have hbW : seed.copy (centerIndex i) ∈ W := hSW (mem_image_of_mem _ (mem_univ _))
    obtain ⟨L⟩ := hext (seed.copy (outerIndex i)) (seed.copy (centerIndex i)) (seed.black i)
      (seed.copy.toHom.map_adj (fixed_lock_edges i)).symm W haW hbW hWi
    let g : Fin 7 → V := fun j => L.image (earIndex j)
    refine ⟨g,L.certificate.1.comp earIndex_injective,?_,?_⟩
    · intro j
      apply L.fresh
      · intro h; have := congrArg Fin.val h; dsimp [earIndex] at this; omega
      · intro h; have := congrArg Fin.val h; dsimp [earIndex] at this; omega
    · have he : earMap seed.copy g i = L.image := by
        funext j
        fin_cases j <;> simp [earMap,g,earIndex,← L.fixed0,← L.fixed1]
      change Finite713.LockCertificate K (earMap seed.copy g i)
      rw [he]; exact L.certificate)
  let image : Tag → V := Sum.elim (fun i => seed.copy i) (fun p => f p.1 p.2)
  have hi : Function.Injective image := seed_batches_injective (fun i => seed.copy i) seed.copy.injective f hfi hfresh
  let cp : F160.graph.Copy K := {
    toHom := { toFun := fun v => image (tag v)
               map_rel' := Finite713.edgeGraph_hom (f := fun v => image (tag v)) (es := F160.sourceEdges) (by
                 intro e he
                 exact realize_required K seed.copy f seed.copy.toHom.map_adj hP _ _ (source_edges_checked e he)) }
    injective' := hi.comp tag_injective }
  refine ⟨cp,?_⟩
  intro i
  change image (tag (untag (.inl i))) = seed.copy i
  rw [tag_untag]
  rfl

end SingleWeak
