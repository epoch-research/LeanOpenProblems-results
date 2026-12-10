import Submission.FoldCover
import Submission.RealizedTiles

/-! # Folded owner stars with sparse true block visits

The same `ℕ`-valued block tags work on every owner row of the marked scene. In
particular they satisfy the exact `BlockCount.repeated` interface, without any
assumptions on how many keys are *possible* rather than actually visited.
-/
namespace Erdos104.FoldBlocks
open FoldPartition FoldGeometry BlockTiles Finset Function

private noncomputable def number (A : Type*) [Fintype A] : A→ℕ := by
  classical exact fun a => (Fintype.equivFin A a).val

private theorem number_inj (A : Type*) [Fintype A] : Injective (number A) :=
  Fin.val_injective.comp (Fintype.equivFin A).injective

open Classical in
private theorem number_size {X A : Type*} [Fintype X] [Fintype A] (tag : X→A) (k : ℕ)
    (h : ∀ a,(univ.filter fun b => tag b=a).card ≤ k) (n : ℕ) :
    (satisfying fun b => number A (tag b)=n).card ≤ k := by
  classical
  by_cases ht : ∃ a, number A a=n
  · obtain ⟨a,rfl⟩ := ht
    simpa only [BlockTiles.satisfying,(number_inj A).eq_iff] using h a
  have he : (satisfying fun b => number A (tag b)=n) = ∅ := by
    refine eq_empty_of_forall_notMem (fun b h' => ht ⟨tag b,(mem_satisfying (fun x => number A (tag x)=n) b).mp h'⟩)
  simp [he]

private theorem comp_labels {X I J : Type*} [Fintype X] (tag : X→I) (f : I→J) :
    (Marks.labels (f ∘ tag)).card ≤ (Marks.labels tag).card := by
  classical
  have he : Marks.labels (f ∘ tag) = (Marks.labels tag).image f := by
    ext p; simp [Marks.labels, Function.comp_apply]
  exact he ▸ card_image_le

/-- Simultaneous finite block-count bound on all genuine folded owner stars,
with normalized natural-valued keys. -/
theorem partition {E A B C : Type*} [Fintype E] [Fintype A] [Fintype B] [Fintype C]
    (ow : E→A) (x : E→B) (y : E→C) (a g : A→Point) (u : B→Point) (v : C→Point)
    (hu : Injective u) (hv : Injective v) (n k d j : ℕ) (hk : 0<k)
    (hA : Fintype.card A ≤ n) (hB : Fintype.card B ≤ n) (hC : Fintype.card C ≤ n)
    (hden : n^2 ≤ j*Fintype.card E) (ha : ∀i,a i≠g i)
    (hh : ∀e,Fold (a (ow e)) (g (ow e)) (u (x e)) (v (y e)))
    (hl : ∀e,a (ow e)≠u (x e) ∧ g (ow e)≠u (x e))
    (hr : ∀e,a (ow e)≠v (y e) ∧ g (ow e)≠v (y e))
    (hbc : ∀b c,(satisfying fun e => x e=b ∧ y e=c).card ≤ d)
    (hac : ∀i c,(satisfying fun e => ow e=i ∧ y e=c).card ≤ d) :
    ∃ (l : B→ℕ) (r : C→ℕ), (Marks.mk ow x y l r).BlockCount n k (max 4000 (FoldCover.bound d)) d j := by
  classical
  obtain ⟨D,G,hD,hG,lc,rc,hhits⟩ := FoldCover.uniform (univ : Finset B) (univ : Finset C) u v hu.injOn hv.injOn
    k n hk (by simpa using hB) (by simpa using hC)
  let L := D.label u
  let R := G.label v
  let M : Marks E A B C ℕ ℕ := ⟨ow,x,y,number D.Key ∘ L,number G.Key ∘ R⟩
  refine ⟨M.leftTag,M.rightTag,hA,?_,?_,?_,?_,?_,hbc,hac,hden⟩
  · apply (comp_labels L (number D.Key)).trans
    exact lc.trans (Nat.mul_le_mul_right _ (le_max_left ..))
  · apply (comp_labels R (number G.Key)).trans
    exact rc.trans (Nat.mul_le_mul_right _ (le_max_left ..))
  · exact number_size L k hD
  · exact number_size R k hG
  intro i
  let F := satisfying fun e => ow e=i
  have hrow (z) (hz : z∈F) : ow z=i := (mem_satisfying (fun z => ow z=i) z).mp hz
  have h := hhits F x y (a i) (g i) (ha i) (fun z _ => mem_univ _) (fun z _ => mem_univ _)
    (fun z hz => hrow z hz ▸ hh z) (fun z hz => hrow z hz ▸ hl z) (fun z hz => hrow z hz ▸ hr z) d
    (fun b c => (card_le_card (fun z hz => (mem_satisfying ..).mpr (mem_filter.mp hz).2)).trans (hbc b c))
  have him : M.visited i = (F.image (fun z => (L (x z),R (y z)))).image
      (fun p => (number D.Key p.1, number G.Key p.2)) := by
    rw [image_image]; ext p; rw [M.mem_visited,mem_image]
    simp only [F,mem_satisfying]
    rfl
  rw [show (Marks.mk ow x y M.leftTag M.rightTag).visited i=M.visited i from rfl,him]
  exact card_image_le.trans (h.trans (Nat.mul_le_mul_right _ (le_max_right ..)))

end Erdos104.FoldBlocks
