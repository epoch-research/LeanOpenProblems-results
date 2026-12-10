import Submission.RichGreedy14
import Submission.PaletteTools9
import Submission.RichPage9

/-!
# Packed flags give the palettes for a marked copy

`P.page hxy` and `P.page_foot hxy` are the canonical oriented palette and
footprint identity from `RichPage9`. Here we use the very same flags for both
the common-neighbor witnesses and the selected unary darts. No separate proof
of `J ≤ G`, bipartition of `G`, or disjointness between siblings is needed.
-/

namespace E713.Packing.Palette
open Erdos713.Mark SimpleGraph Finset

variable {V : Type*} [Fintype V] {J G : SimpleGraph V} {m B : ℕ} (P : Palette G J m B)

/-- Turn a matching edge and two distinct common neighbors on each arm into one
incidence avoiding `T`. Only flags on *opposite* arms must be disjoint. -/
theorem incidence_of_commonNeighbors {head : Bool → V} (a : Bool → V) (x : Bool → Bool → V)
    (hcn : ∀ s z, x s z ∈ J.commonNeighbors (head s) (a s)) (hab : J.Adj (a false) (a true))
    (hsib : ∀ s, x s false ≠ x s true)
    (hcross : ∀ z z', Disjoint (P.flag (a false) (x false z)) (P.flag (a true) (x true z')))
    {T : Finset V} (havoid : ∀ s z, Disjoint (P.flag (a s) (x s z)) T) :
    ∃ Q : IncPalette G m head, Disjoint Q.foot T := by
  classical
  let Q : IncPalette G m head :=
    { anchor := a
      witness := x
      pal := fun s z ↦ P.page (hcn s z).2
      link := fun s z ↦ (P.page (hcn s z).1).adj
      matching := (P.page hab).adj
      sib := hsib
      cross := fun z z' ↦ by
        rw [P.page_foot (hcn false z).2, P.page_foot (hcn true z').2]
        exact hcross z z' }
  refine ⟨Q, (disjoint_biUnion_left _ _ _).2 ?_⟩
  rintro ⟨s,z⟩ _
  rw [P.page_foot (hcn s z).2]
  exact havoid s z

variable {U I : Type*} [Fintype U] [Fintype I]

/-- Direct form for an incidence oracle already indexed by its two logical ends. -/
theorem mark_of_dart_oracles (ends : I → Bool → U) {d : ℕ} (hm : 2 * d + 3 ≤ m) (f : U → J.Dart)
    (hsep : Pairwise fun u v ↦ Disjoint (P.flag (f u).fst (f u).snd) (P.flag (f v).fst (f v).snd))
    (oracle : ∀ (i : I) (T : Finset V), T.card ≤ (Fintype.card U + 4 * Fintype.card I) * (2 * m + 2) →
      ∃ Q : IncPalette G m (fun s ↦ (f (ends i s)).fst), Disjoint Q.foot T) : H ends d ⊑ G :=
  of_incidence_oracles ends hm (fun u ↦ (f u).fst) (fun u ↦ (f u).snd) (fun u ↦ P.page (f u).adj)
    (fun _ _ huv ↦ by simpa only [page_foot] using hsep huv) oracle

/-- Finish from the selected unary darts. The ordered-pair oracle is written
out so it is definitionally `E713.RichSelect.Good G m (oracleBudget U I m)`
when importing `RichSelectMark2`: false is the left head, true is the right.
The selector uses the logical side labels, but they are no longer needed once
it has provided `f`, separation, and these local oracles. -/
theorem mark_of_selected_darts (ends : I → Bool → U)
    {d : ℕ} (hm : 2 * d + 3 ≤ m)
    (selected : ∃ f : U → J.Dart,
      (Pairwise fun u v ↦ Disjoint (P.flag (f u).fst (f u).snd) (P.flag (f v).fst (f v).snd)) ∧
      ∀ (i : I) (T : Finset V), T.card ≤ (Fintype.card U + 4 * Fintype.card I) * (2 * m + 2) →
        ∃ Q : IncPalette G m (Bool.rec (motive := fun _ ↦ V)
          (f (ends i false)).fst (f (ends i true)).fst), Disjoint Q.foot T) : H ends d ⊑ G := by
  obtain ⟨f, hsep, horacle⟩ := selected
  apply P.mark_of_dart_oracles ends hm f hsep
  intro i T hT
  have h : Bool.rec (motive := fun _ ↦ V) (f (ends i false)).fst (f (ends i true)).fst =
      (fun s ↦ (f (ends i s)).fst) := by funext s; cases s <;> rfl
  rw [← h]
  exact horacle i T hT

end E713.Packing.Palette
