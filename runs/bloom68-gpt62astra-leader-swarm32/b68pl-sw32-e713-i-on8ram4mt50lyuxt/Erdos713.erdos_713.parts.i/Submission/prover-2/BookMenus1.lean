import Submission.BookOrient1
import Submission.RichInterface10

/-! Integration of bounded edge loads into the common rich-core menu interface. -/

namespace Erdos713.BookOrient
open SimpleGraph Finset Reroute Books10
open scoped Classical
variable {V : Type*} [Fintype V]

/-- Oriented menus surviving every subsequent cut, restriction or pruning. -/
def Supplies (G : SimpleGraph V) (r T L : ℕ) (E : Finset (V × V)) : Prop :=
  ∀ (dst : Bool) (x : V) (A : Finset V) (d : ℕ) (p : Prop),
    (∀ a ∈ A, slot dst x a ∈ E) → d ≤ A.card → (p → dst = true) →
    Nonempty (RichInterface.Menu G r T L d x p)

/-- Apply before obtaining the rich subcore from `E`. Returns the actual
`RichInterface.Menu` (`load` bounds physical-edge incidences, not just diffuse labels). -/
theorem delete_or_menus (G : SimpleGraph V) (r T : ℕ) :
    ∃ (D : Finset (Sym2 V)) (E : Finset (V × V)), D ⊆ G.edgeFinset ∧
      NoBook (G.deleteEdges D) r ∧ D.card ≤ 2*E.card ∧
      (∀ e ∈ E, G.Adj e.1 e.2) ∧ Supplies G r T (3*r+1) E := by
  classical
  obtain ⟨S,D,hs,hinj,hreal,hcap,hM,hfr⟩ := delete_or_many G r
  let E := edges G T S raw
  have hcard : E.card = S.card := card_edges G T S raw hinj
  refine ⟨D,E,hs,hfr,by rw [hcard]; exact hM,fun e he =>
    edges_adj G T S raw (fun i hi => raw_legal (hreal i hi)) he,?_⟩
  intro dst x A d p hA hd hp
  have hload (e : Sym2 V) : (S.filter fun i => e ∈ (raw i).edges).card ≤ 3*r+1 := by
    have h := hcap e
    unfold PaletteCapacity.load at h
    apply (Finset.card_le_card ?_).trans h
    intro i hi
    obtain ⟨hiS,hpage⟩ := mem_filter.mp hi
    simp only [Finset.mem_filter]
    exact ⟨hiS, raw_edges_subset i hpage⟩
  obtain ⟨P,sides,hP,cap,-⟩ := choose_options G T S raw (3*r+1)
    (fun i hi => raw_legal (hreal i hi)) (fun i hi => raw_separated (hreal i hi)) hload dst x A hA
  refine ⟨{ anchors := A, raw := fun a => P a.1, view := fun a => sides a.1, size := hd,
            legal := fun a => (hP a.1 a.2).1, sep := fun a => (hP a.1 a.2).2.1,
            root_eq := fun a => (hP a.1 a.2).2.2.1, anc_eq := fun a => (hP a.1 a.2).2.2.2.1,
            few := fun h a => (hP a.1 a.2).2.2.2.2 (hp h), load := ?_ }⟩
  intro w
  refine (card_le_card_of_injOn (t := A.filter fun a => s(x,w) ∈ (P a).edges)
    Subtype.val ?_ Subtype.val_injective.injOn).trans (cap s(x,w))
  exact fun a ha => mem_filter.mpr ⟨a.2,(mem_filter.mp ha).2⟩

/-- Lower bounds on typed neighbor degrees suffice for the true menus. E.g. `R x y`
is the restriction of the assigned arcs to the pruned supports `X`, `Y`. -/
theorem menus_of_cut {G : SimpleGraph V} {r T L d : ℕ} {E : Finset (V × V)}
    (hE : Supplies G r T L E) {X Y : Finset V} (R : ↥X → ↥Y → Prop)
    (hsub : ∀ x y, R x y → (x.1,y.1) ∈ E)
    (hx : ∀ x, d ≤ (Finset.univ.filter fun y => R x y).card)
    (hy : ∀ y, d ≤ (Finset.univ.filter fun x => R x y).card) :
    (∀ x : X, Nonempty (RichInterface.Menu G r T L d x.1 False)) ∧
    (∀ y : Y, Nonempty (RichInterface.Menu G r T L d y.1 True)) := by
  classical
  constructor
  · intro x
    let A := Finset.univ.filter (fun y : Y => R x y)
    apply hE false x.1 (A.image Subtype.val) d False
    · intro a ha
      obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
      exact hsub x y (mem_filter.mp hy).2
    · rw [card_image_of_injective _ Subtype.val_injective]; exact hx x
    · exact False.elim
  · intro y
    let A := Finset.univ.filter (fun x : X => R x y)
    apply hE true y.1 (A.image Subtype.val) d True
    · intro a ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      exact hsub x y (mem_filter.mp hx).2
    · rw [card_image_of_injective _ Subtype.val_injective]; exact hy y
    · exact fun _ => rfl
end Erdos713.BookOrient
