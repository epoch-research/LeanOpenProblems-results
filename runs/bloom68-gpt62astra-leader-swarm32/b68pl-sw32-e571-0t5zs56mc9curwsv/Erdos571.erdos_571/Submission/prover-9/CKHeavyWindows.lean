import Submission.CKPath
import Submission.CKLayer

/-! Window multiplicity and endpoint reachability at a path's second vertex. -/

namespace Erdos571.CK

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {j : ℕ}

/-- Index one of a nonzero-length word. -/
def pivotIndex (hj : 0 < j) : Fin (j+1) := ⟨1, by omega⟩

private theorem tail_ext {p q : Word V j} (hj : 0 < j) (h₀ : p 0 = q 0)
    (h : cut p 1 (j-1) (by omega) = cut q 1 (j-1) (by omega)) : p = q := by
  funext i
  by_cases hz : i.val = 0
  · simpa [Fin.ext_iff.mp, (Fin.ext (show i.val = (0 : Fin (j+1)).val by simpa using hz))] using h₀
  · let t : Fin (j-1+1) := ⟨i.val-1, by omega⟩
    have he := congrFun h t
    change p ⟨1+(t:ℕ),_⟩ = q ⟨1+(t:ℕ),_⟩ at he
    have hi : (⟨1+(t:ℕ),by dsimp [t]; omega⟩ : Fin (j+1)) = i := Fin.ext (by dsimp [t]; omega)
    simpa only [hi] using he

lemma tail_first (p : Word V j) (hj : 0 < j) :
    cut p 1 (j-1) (by omega) 0 = p (pivotIndex hj) := rfl

lemma tail_last (p : Word V j) (hj : 0 < j) :
    cut p 1 (j-1) (by omega) (Fin.last (j-1)) = p (Fin.last j) := by
  change p ⟨1+(j-1),_⟩ = p (Fin.last j)
  congr 1; exact Fin.ext (by simp; omega)

lemma pivot_adj {G : SimpleGraph V} (p : Word V j) (hp : IsSeqPath G p) (hj : 0 < j) :
    G.Adj (p (pivotIndex hj)) (p 0) :=
  (hp.2 (⟨0,hj⟩ : Fin j)).symm

lemma suffix_layer_of_isSeqPath [Fintype V] {G : SimpleGraph V} (p : Word V j) (hp : IsSeqPath G p)
    (hj : 0 < j) : p (Fin.last j) ∈ layer G (p (pivotIndex hj)) (j-1) := by
  rw [← tail_first p hj, ← tail_last p hj]
  apply mem_layer_of_steps
  intro i
  exact hp.2 ⟨1+(i:ℕ),by omega⟩

/-- Projecting paths in the triple fiber `(first,pivot,last)=(x,u,y)` to their suffixes is
injective. This specializes directly to any family obtained by trimming longer path-windows. -/
lemma triple_card_le [Fintype V] (hj : 0 < j) (P : Finset (Word V j)) (x u y : V) :
    #(P.filter fun f ↦ f 0 = x ∧ f (pivotIndex hj) = u ∧ f (Fin.last j) = y) ≤
    #(between (windows P (j-1)) u y) := by
  classical
  apply Finset.card_le_card_of_injOn (fun f ↦ cut f 1 (j-1) (by omega))
  · intro f hf
    obtain ⟨hfP, h₀, h₁, h₂⟩ := Finset.mem_filter.mp hf
    exact mem_between.mpr ⟨mem_windows.mpr ⟨f, hfP, 1, by omega, rfl⟩, (tail_first f hj).trans h₁,
      (tail_last f hj).trans h₂⟩
  · intro f hf g hg heq
    exact tail_ext hj ((Finset.mem_filter.mp hf).2.1.trans (Finset.mem_filter.mp hg).2.1.symm) heq

end Erdos571.CK
