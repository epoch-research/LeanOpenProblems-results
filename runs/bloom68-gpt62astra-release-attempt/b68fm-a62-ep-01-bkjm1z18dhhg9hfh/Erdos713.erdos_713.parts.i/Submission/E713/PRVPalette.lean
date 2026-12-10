import Submission.E713.PrismAEDefs

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-! Fix two distinct common neighbors for each covered ordered edge. Witnesses
only depend on that edge's endpoints. Values at nonedges are immaterial. -/
noncomputable section
open SimpleGraph Finset
open scoped Classical
namespace Erdos713Partial.Prism.PRV
variable {X : Type} [Fintype X] {G : SimpleGraph X} {t : Table X} (cl : Closed G t)

include cl in
private lemma exists_pair {x y : X} (d : t.dom x y) :
    ∃ f : Bool → X, Function.Injective f ∧ ∀ b, G.Adj x (f b) ∧ G.Adj y (f b) := by
  let S := (G.commonNeighbors x y).toFinset
  have hc : S.card = 3 := by simpa [S,Nat.card_eq_fintype_card] using cl.cc d
  obtain ⟨u,hu,v,hv,hn⟩ := one_lt_card.mp (show 1 < S.card by omega)
  refine ⟨fun b ↦ if b then v else u, ?_, ?_⟩
  · intro a b h; cases a <;> cases b <;> simp_all
  · have hu' : u ∈ G.commonNeighbors x y := by simpa [S] using hu
    have hv' : v ∈ G.commonNeighbors x y := by simpa [S] using hv
    intro b; cases b
    · exact hu'
    · exact hv'

def pal (x y : X) : Bool → X := if d : t.dom x y then (exists_pair cl d).choose else fun _ ↦ x

lemma pal_inj {x y} (d : t.dom x y) : Function.Injective (pal cl x y) := by
  rw [pal,dif_pos d]; exact (exists_pair cl d).choose_spec.1
lemma pal_adj {x y} (d : t.dom x y) (b : Bool) :
    G.Adj x (pal cl x y b) ∧ G.Adj y (pal cl x y b) := by
  rw [pal,dif_pos d]; exact (exists_pair cl d).choose_spec.2 b

def wit (m : Ix → X) (j : Ix) := pal cl (m j) (m (j+1))

end Erdos713Partial.Prism.PRV
