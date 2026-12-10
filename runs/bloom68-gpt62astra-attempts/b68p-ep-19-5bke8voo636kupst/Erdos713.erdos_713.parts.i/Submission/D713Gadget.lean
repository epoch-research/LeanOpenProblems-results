import Submission.D713GadgetForward
import Submission.D713GadgetReverse

/-! Main interface for the positive, unfilled split gadget. The statements
hold for every `L`, in particular for every positive chain length. Packing
arguments may work on the named `Vertex L`; `finH` is the same ordinary
graph on an initial segment of the naturals. -/

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace D713.Gadget
open SimpleGraph
open scoped Classical

theorem testsSplit (L : ℕ) : TestsSplit (H L) (k L) :=
  ⟨fun _ _ hs ↦ forward hs, degreeThreshold L, fun _ _ _ hd ↦ reverse hd⟩

theorem spec (L : ℕ) :
    (H L).IsBipartite ∧ 2 ≤ (H L).edgeFinset.card ∧ TestsSplit (H L) (4*L+1) :=
  ⟨bipartite L, two_edges L, testsSplit L⟩

abbrev q (L : ℕ) := Fintype.card (Vertex L)
noncomputable def finH (L : ℕ) : SimpleGraph (Fin (q L)) := (H L).overFin rfl
noncomputable def finIso (L : ℕ) : H L ≃g finH L := (H L).overFinIso rfl

theorem fin_spec (L : ℕ) :
    (finH L).IsBipartite ∧ 2 ≤ (finH L).edgeFinset.card ∧ TestsSplit (finH L) (k L) := by
  let e := finIso L
  exact ⟨Colorable.of_hom e.symm.toHom (bipartite L), (e.card_edgeFinset_eq ▸ two_edges L),
    fun _ _ hs hf ↦ forward hs (e.isContained.trans hf), degreeThreshold L,
    fun _ _ _ hd hs ↦ e.symm.isContained.trans (reverse hd hs)⟩

/-- It suffices for the separate transfer argument to use the named roles. -/
theorem encodes_of_transfer {L : ℕ} (ht : Transfer (H L) (k L)) : Encodes (k L) := by
  obtain ⟨hb,he,hs⟩ := fin_spec L
  refine ⟨q L, finH L, hb, he, hs, fun ε hε ↦ (ht ε hε).mono ?_⟩
  intro n hn G hg
  exact hn G fun h ↦ hg ((finIso L).symm.isContained.trans h)

end D713.Gadget
