import Submission.E101.Geometry.PlaneInputChart
import Submission.E101.Geometry.Basic

/-! # From actual four-point secants to a named diagram

There is no maximality requirement on the finite family of lines `F`.
Rows are indexed by its elements, not by the pairs used to find their sites.
-/
namespace E101.PlaneInput
open EuclideanGeometry Finset Sweep
open scoped Classical
noncomputable section

/-- One wire per point of `S`, one distinct site per line in `F`, and four
incident wire names at that site. The no-five hypothesis caps *every* site. -/
theorem nonempty_fourDiagram (S : Finset ℝ²) (F : Finset (AffineSubspace ℝ ℝ²))
    (hcap : NonCollinearFor 5 (S : Set ℝ²))
    (hpair : ∀ L ∈ F, ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ affineSpan ℝ {p, q} = L)
    (hfour : ∀ L ∈ F, ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4) :
    Nonempty (FourDiagram (Fin S.card) (Fin F.card)) := by
  obtain ⟨c, hc⟩ := exists_separating_shear S
  let wire := S.equivFin.symm
  let line := F.equivFin.symm
  let a := vel S c ∘ wire
  let b := off S ∘ wire
  have count (v : ℝ × ℝ) : (hit a b v).card = (hit (vel S c) (off S) v).card :=
    card_equiv wire (fun i => by simp [hit, a, b])
  have site (r : Fin F.card) : ∃ v, primal c v = (line r).val := by
    obtain ⟨p, hp, q, hq, hne, he⟩ := hpair _ (line r).property
    obtain ⟨v, hv⟩ := exists_site hc (p := ⟨p, hp⟩) (q := ⟨q, hq⟩)
      (fun e => hne (congrArg Subtype.val e))
    exact ⟨v, hv.trans he⟩
  choose pos hpos using site
  have four (r : Fin F.card) : (hit a b (pos r)).card = 4 := by
    rw [count, card_hit, hpos]
    exact hfour _ (line r).property
  let witnesses (r : Fin F.card) := (equivFinOfCardEq (four r)).symm
  exact ⟨{
    vel := a
    off := b
    pos := pos
    slot r := (witnesses r).toEmbedding.trans (Function.Embedding.subtype _)
    pos_inj := by
      intro r s h
      apply line.injective
      exact Subtype.ext ((hpos r).symm.trans ((congrArg (primal c) h).trans (hpos s)))
    vel_inj := hc.comp wire.injective
    on_wire r j := (mem_filter.mp (witnesses r j).property).2
    cap t y := (count (t, y)).le.trans (hit_cap S hcap c (t, y)) }⟩

end
end E101.PlaneInput
