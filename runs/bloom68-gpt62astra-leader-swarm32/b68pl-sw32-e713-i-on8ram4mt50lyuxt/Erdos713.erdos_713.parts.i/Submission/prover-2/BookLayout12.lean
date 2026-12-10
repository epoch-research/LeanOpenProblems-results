import Submission.Books10
import Submission.BookCount12

namespace Erdos713.BookCount
open Finset SimpleGraph Books10
open scoped Classical
noncomputable section
variable {V : Type*} {G : SimpleGraph V} {x y : V} {r s : ℕ}

/-- Extract an indexed layout from sufficiently many disjoint unlabelled pages. -/
theorem Packing.exists_layout {P : Finset (V × V)} (hP : Packing G x y P) (hs : s ≤ #P)
    (hxy : G.Adj x y) : ∃ B : Layout V s, B.Realized G := by
  classical
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le (α:=Fin s) (β:=↑P) (by simpa using hs)
  let p (i : Fin s) := (f i).val
  have pp (i : Fin s) : Page G x y (p i) := hP.pages _ (f i).2
  have sep {i j : Fin s} (hn : i ≠ j) : Disjoint (ends (p i)) (ends (p j)) :=
    hP.sep (f i).2 (f j).2 (fun h => hn (f.injective (Subtype.ext h)))
  have fst (i : Fin s) : (p i).1 ∈ ends (p i) := by simp [ends]
  have snd (i : Fin s) : (p i).2 ∈ ends (p i) := by simp [ends]
  let B : Layout V s := ⟨y,x,fun i => (p i).1,fun i => (p i).2⟩
  refine ⟨B,hxy.symm,fun i => (pp i).1,fun i => (pp i).2.1,fun i => (pp i).2.2.1,
    fun i => Ne.symm (pp i).2.2.2.2, fun i => Ne.symm (pp i).2.2.2.1,?_,?_,?_⟩
  · intro i j heq; by_contra hn
    change (p i).1 = (p j).1 at heq
    exact Finset.disjoint_left.mp (sep hn) (fst i) (heq.symm ▸ fst j)
  · intro i j heq; by_contra hn
    change (p i).2 = (p j).2 at heq
    exact Finset.disjoint_left.mp (sep hn) (snd i) (heq.symm ▸ snd j)
  · intro i j heq; by_cases hn : i = j
    · subst j; exact (pp i).2.1.ne heq
    · change (p i).1 = (p j).2 at heq
      exact Finset.disjoint_left.mp (sep hn) (fst i) (heq.symm ▸ snd j)

/-- Forgetting the indices of a legal layout gives exactly as many disjoint pages. -/
theorem packing_of_layout (B : Layout V s) (hB : B.Realized G) :
    ∃ P, Packing G B.anc B.root P ∧ #P = s := by
  classical
  let f : Fin s ↪ V × V := ⟨fun i => (B.near i,B.far i),fun i j h => hB.nearInj (congrArg Prod.fst h)⟩
  refine ⟨univ.map f, ⟨?_,?_⟩, by simp⟩
  · rintro _ hp
    obtain ⟨i,_,rfl⟩ := mem_map.mp hp
    exact ⟨hB.first i,hB.mid i,hB.last i,Ne.symm (hB.noTurnB i),Ne.symm (hB.noTurnA i)⟩
  · rintro a ha b hb hab
    obtain ⟨i,_,rfl⟩ := mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := mem_map.mp hb
    have hij : i ≠ j := fun h => hab (congrArg f h)
    refine Finset.disjoint_left.mpr ?_; intro z hzi hzj
    change z ∈ ({B.near i,B.far i} : Finset V) at hzi
    change z ∈ ({B.near j,B.far j} : Finset V) at hzj
    simp only [mem_insert,mem_singleton] at hzi hzj
    rcases hzi with rfl|rfl <;> rcases hzj with h|h
    · exact hij (hB.nearInj h)
    · exact hB.apart _ _ h
    · exact hB.apart _ _ h.symm
    · exact hij (hB.farInj h)

/-- `BookFree` indexes by the largest allowed width. `NoBook` forbids the indicated width. -/
theorem bookFree_iff_noBook (G : SimpleGraph V) (r : ℕ) : BookFree G r ↔ Books10.NoBook G (r+1) := by
  constructor
  · intro hf B hB
    obtain ⟨P,hP,hc⟩ := packing_of_layout B hB
    have h := hf _ _ hB.spine.symm P hP
    omega
  · intro hn x y hxy P hP
    by_contra! h
    obtain ⟨B,hB⟩ := hP.exists_layout h hxy
    exact hn B hB

end
end Erdos713.BookCount
