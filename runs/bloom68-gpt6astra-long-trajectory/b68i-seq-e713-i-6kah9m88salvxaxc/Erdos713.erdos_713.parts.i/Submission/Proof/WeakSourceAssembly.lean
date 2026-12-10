import Submission.Proof.WeakSourceData

/-! All 160 physical images and all 247 literal edges. The actual extension
uses sixteen seven-vertex batches and one global used set, starting at 48 and
of size at most 153 before the last ear. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 0
set_option linter.unusedSectionVars false
open Finset
open scoped Classical
namespace WeakSector
attribute [local instance 2000] graphDecidable
namespace SourcePlan
variable {V : Type*}

lemma lockCertificate_hom {K : SimpleGraph V} {f : Fin 9 → V}
    (h : Finite713.LockCertificate K f) : ∀ {a b}, lockGraph.Adj a b → K.Adj (f a) (f b) := by
  apply Finite713.edgeGraph_hom
  intro e he
  simp only [lockEdges,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases h with ⟨_,h01,h12,h34,h45,h67,h78,h03,h14,h25,h06,h17,h28⟩
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    assumption

def earMap (seed : Fin 48 → V) (g : Fin 7 → V) (i : Fin 16) : Fin 9 → V :=
  ![seed (outerIndex i),seed (centerIndex i),g 0,g 1,g 2,g 3,g 4,g 5,g 6]

@[simp] lemma earMap_zero (seed : Fin 48 → V) (g : Fin 7 → V) (i : Fin 16) :
    earMap seed g i 0 = seed (outerIndex i) := rfl
@[simp] lemma earMap_one (seed : Fin 48 → V) (g : Fin 7 → V) (i : Fin 16) :
    earMap seed g i 1 = seed (centerIndex i) := rfl

@[simp] lemma earMap_new (seed : Fin 48 → V) (g : Fin 7 → V) (i : Fin 16) (j : Fin 7) :
    earMap seed g i (earIndex j) = g j := by fin_cases j <;> rfl

lemma realize_required (K : SimpleGraph V) (seed : Fin 48 → V) (f : Fin 16 → Fin 7 → V)
    (hseed : ∀ {a b}, seedGraph.Adj a b → K.Adj (seed a) (seed b))
    (hears : ∀ i, Finite713.LockCertificate K (earMap seed (f i) i))
    (a b : Tag) (h : Required a b) :
    K.Adj (Sum.elim seed (fun p : Fin 16 × Fin 7 => f p.1 p.2) a)
      (Sum.elim seed (fun p : Fin 16 × Fin 7 => f p.1 p.2) b) := by
  cases a with
  | inl a => cases b with
    | inl b => exact hseed h
    | inr b =>
      rcases b with ⟨i,j⟩
      rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
      · simpa only [earMap_new, earMap_zero, earMap_one, Sum.elim_inl, Sum.elim_inr] using lockCertificate_hom (hears i) h
      · simpa only [earMap_new, earMap_zero, earMap_one, Sum.elim_inl, Sum.elim_inr] using lockCertificate_hom (hears i) h
  | inr a => cases b with
    | inl b =>
      rcases a with ⟨i,j⟩
      rcases h with ⟨rfl,h⟩ | ⟨rfl,h⟩
      · simpa only [earMap_new, earMap_zero, earMap_one, Sum.elim_inl, Sum.elim_inr] using lockCertificate_hom (hears i) h
      · simpa only [earMap_new, earMap_zero, earMap_one, Sum.elim_inl, Sum.elim_inr] using lockCertificate_hom (hears i) h
    | inr b =>
      rcases a with ⟨i,j⟩; rcases b with ⟨i',j'⟩
      obtain ⟨rfl,h⟩ := h
      simpa only [earMap_new, earMap_zero, earMap_one, Sum.elim_inl, Sum.elim_inr] using lockCertificate_hom (hears i) h

/-- An honest finite extension lemma. `hext` is discharged from actual core
cell counts in `source_extension_in_thin_core` below. -/
theorem complete_from_rooted_locks [Fintype V] (K : SimpleGraph V) (seed : seedGraph.Copy K)
    (hext : ∀ a b, K.Adj a b → ∀ W : Finset V,
      a ∈ W → b ∈ W → W.card ≤ 160 → Nonempty (FreshLock K W a b)) :
    ∃ f : F160.graph.Copy K, ∀ i, f (seedSource i) = seed i := by
  let S := univ.image (fun i : Fin 48 => seed i)
  have hS : S.card ≤ 48 := card_image_le.trans (by simp)
  let P (i : Fin 16) (g : Fin 7 → V) := Finite713.LockCertificate K (earMap seed g i)
  obtain ⟨f,hP,hfresh,hfi⟩ := fresh_batches (seed 0) S 48 16 7 hS P (by
    intro i W hSW hW
    have hWi : W.card ≤ 160 := by have := i.isLt; omega
    have haW : seed (outerIndex i) ∈ W := hSW (mem_image_of_mem _ (mem_univ _))
    have hbW : seed (centerIndex i) ∈ W := hSW (mem_image_of_mem _ (mem_univ _))
    obtain ⟨L⟩ := hext (seed (outerIndex i)) (seed (centerIndex i))
      (seed.toHom.map_adj (fixed_lock_edges i)) W haW hbW hWi
    let g : Fin 7 → V := fun j => L.image (earIndex j)
    refine ⟨g,L.certificate.1.comp earIndex_injective,?_,?_⟩
    · intro j
      apply L.fresh
      · intro h; have := congrArg Fin.val h; dsimp [earIndex] at this; omega
      · intro h; have := congrArg Fin.val h; dsimp [earIndex] at this; omega
    · have he : earMap seed g i = L.image := by
        funext j
        fin_cases j <;> simp [earMap,g,earIndex,← L.fixed0,← L.fixed1]
      change Finite713.LockCertificate K (earMap seed g i)
      rw [he]; exact L.certificate)
  let image : Tag → V := Sum.elim (fun i => seed i) (fun p => f p.1 p.2)
  have hi : Function.Injective image := seed_batches_injective (fun i => seed i) seed.injective f hfi hfresh
  let cp : F160.graph.Copy K := {
    toHom := {
      toFun := fun v => image (tag v)
      map_rel' := Finite713.edgeGraph_hom (f := fun v => image (tag v)) (es := F160.sourceEdges) (by
        intro e he
        exact realize_required K seed f seed.toHom.map_adj hP _ _ (source_edges_checked e he)) }
    injective' := hi.comp tag_injective }
  refine ⟨cp,?_⟩
  intro i
  change image (tag (untag (.inl i))) = seed i
  rw [tag_untag]
  rfl

end SourcePlan
universe u
/-- Source-specific, globally injective full extension in an actual selective
thin-square core. No fresh-lock premise or finite size guard remains here.
The 48/71 seed still has to be found; this is not the census endpoint. -/
theorem source_extension_in_thin_core (D η : ℝ) (hD : 0 < D) (hη : 0 < η)
    (C : ℕ) (hC : 0 < C) :
    ∃ N : ℕ, 1 ≤ N ∧ ∀ (V : Type u) [Fintype V] (G K : SimpleGraph V),
      K ≤ G → ∀ X Y : Set V, K.IsBipartiteWith X Y → N ≤ Fintype.card V →
      (∀ v, (K.degree v : ℝ) ≤ D * Real.sqrt (Fintype.card V)) →
      (∀ b a, K.Adj b a → η * Real.sqrt (Fintype.card V) ≤ (edgeCellCount G K C b a : ℝ)) →
      ∀ seed : SourcePlan.seedGraph.Copy K,
        ∃ f : F160.graph.Copy K, ∀ i, f (SourcePlan.seedSource i) = seed i := by
  obtain ⟨N,hN0,hN⟩ := rooted_locks_eventually.{u} D η hD hη C 160 hC
  refine ⟨N,hN0,?_⟩
  intro V _ G K hKG X Y hXY hn hdeg hcore seed
  apply SourcePlan.complete_from_rooted_locks K seed
  intro a b hab W haW hbW hW
  rcases hXY.mem_of_adj hab with ⟨haX,hbY⟩ | ⟨haY,hbX⟩
  · exact hN V G K hKG Y X hXY.symm hn hdeg hcore a b hbY hab.symm W haW hbW hW
  · exact hN V G K hKG X Y hXY hn hdeg hcore a b hbX hab.symm W haW hbW hW

end WeakSector
