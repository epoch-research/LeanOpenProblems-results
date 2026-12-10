import Submission.Interfaces

/-! Loop erasure for vertex words, applied first to the word of block labels. -/
namespace EG184.RouteProof
open Finset

/-- Delete closed subwords without introducing even one new transition. -/
lemma erase_chain {R : ℕ → ℕ → Prop} (a : ℕ) (l : List ℕ) (hc : (a :: l).IsChain R) :
    ∃ t, (a :: t).Nodup ∧ (a :: t).IsChain R ∧ (a :: t).getLast? = (a :: l).getLast? := by
  induction l generalizing a with
  | nil => exact ⟨[],by simp,.singleton _,rfl⟩
  | cons b l ih =>
    obtain ⟨hab,hb⟩ := List.isChain_cons_cons.mp hc
    obtain ⟨t,hs,ht,hl⟩ := ih b hb
    by_cases ha : a ∈ b :: t
    · obtain ⟨u,v,he⟩ := List.mem_iff_append.mp ha
      rw [he] at hs ht hl
      refine ⟨v,(List.nodup_append.mp hs).2.1,ht.right_of_append,?_⟩
      simpa only [List.getLast?_append_of_ne_nil u (List.cons_ne_nil a v),
        List.getLast?_cons_cons] using hl
    · exact ⟨b :: t,List.nodup_cons.mpr ⟨ha,hs⟩,.cons_cons hab ht,hl⟩

lemma chain_edges (l : List ℕ) (G : Edges) :
    l.IsChain (fun x y => s(x,y) ∈ G) ↔ pathEdges l ⊆ G := by
  induction l using List.twoStepInduction with
  | nil => simp [pathEdges]
  | singleton => simp [pathEdges]
  | cons_cons a b l _ ih => rw [List.isChain_cons_cons,pathEdges,insert_subset_iff,ih b]

/-- The transition has an actual (possibly oppositely oriented) witness on this demand. -/
def Witness (f : ℕ → ℕ) (p : List ℕ) (i j : ℕ) : Prop :=
  ∃ x y, s(x,y) ∈ pathEdges p ∧ f x = i ∧ f y = j

lemma Witness.symm {f p i j} (h : Witness f p i j) : Witness f p j i := by
  obtain ⟨x,y,he,hx,hy⟩ := h
  exact ⟨y,x,Sym2.eq_swap (a := x) (b := y) ▸ he,hy,hx⟩

/-- Consecutive labels of the resulting simple itinerary are distinct, and their
unordered pair is witnessed by a demand edge. Equal end labels give a singleton. -/
lemma itinerary (f : ℕ → ℕ) (a : ℕ) (l : List ℕ) {b : ℕ}
    (hl : (a :: l).getLast? = some b) :
    ∃ t, (f a :: t).Nodup ∧ (f a :: t).IsChain (fun i j => i ≠ j ∧ Witness f (a::l) i j) ∧
      (f a :: t).getLast? = some (f b) := by
  let p := a :: l
  have hraw : (p.map f).IsChain (Witness f p) := by
    apply (List.isChain_map f).mpr
    apply List.IsChain.imp (fun {x y} (he : s(x,y) ∈ pathEdges p) => ⟨x,y,he,rfl,rfl⟩)
    exact (chain_edges p _).mpr (Subset.rfl)
  obtain ⟨t,hs,hc,he⟩ := erase_chain _ _ hraw
  refine ⟨t,hs,?_,?_⟩
  · apply List.isChain_iff_getElem.mpr
    intro n hn
    exact ⟨List.isChain_iff_getElem.mp hs.isChain n hn,List.isChain_iff_getElem.mp hc n hn⟩
  · change (f a :: t).getLast? = (p.map f).getLast? at he
    simpa only [List.getLast?_map,show p.getLast? = some b from hl,Option.map_some] using he

end EG184.RouteProof
