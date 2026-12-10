import Submission.Proof.SceneCover29
import Submission.Proof.Work.RegularClean6

/-! # A uniform clean, regular scene cover for both native split shores -/
noncomputable section
namespace Erdos1083.NativeCovers11
open SceneCover29
open scoped Classical

/-- One bound is chosen even before the two native chart widths. The same
named support is used for its format, clean receipt and regular germ. -/
theorem uniform (m fmt : ℕ) : ∃ Q : ℕ, ∀ n ≤ m, ∀ S : Set (Fin n → ℝ),
    RQE.HasFormat (RingHom.id ℝ) S fmt → ∃ I : Type, ∃ R : Cover (RingHom.id ℝ) S I,
      R.Bounded Q ∧ ∀ j ∈ R.slots, GermPartition6.PolyClean 1 (R.U j) := by
  classical
  choose B run using fun i : Fin (m+1) => RegularClean6.uniform_atlas i.val fmt 1
  refine ⟨Finset.univ.sup B, ?_⟩
  intro n hn S hs
  let k : Fin (m+1) := ⟨n,by omega⟩
  have hbnd : B k ≤ Finset.univ.sup B := Finset.le_sup (s := Finset.univ) (f := B) (Finset.mem_univ k)
  obtain ⟨T,card,cover,hslot⟩ := run k S hs
  choose b hb hp using fun j : T => (hslot j.val j.property).2.2.2
  let R : Cover (RingHom.id ℝ) S T :=
    {slots := Finset.univ, b := b, U := Subtype.val,
     sub := fun j _ x hx => (cover x).2 ⟨j,j.2,hx⟩,
     regular := fun j _ => hp j,
     cover := fun x hx => by
       obtain ⟨U,hU,hxU⟩ := (cover x).1 hx
       exact ⟨⟨U,hU⟩, Finset.mem_univ _, hxU⟩}
  refine ⟨T,R,⟨?_,?_,?_⟩,?_⟩
  · simpa [R] using card.trans hbnd
  · intro j _; exact (hb j).trans hbnd
  · intro j _
    obtain ⟨p,hp⟩ := (hslot j.val j.property).2.1
    exact ⟨p,hp.card_le.trans hbnd,fun x hx => (hp.degree_le x hx).trans hbnd,hp.controls⟩
  · intro j _; exact (hslot j.val j.property).2.2.1

end Erdos1083.NativeCovers11
