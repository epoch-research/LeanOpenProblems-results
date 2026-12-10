import Submission.Lovasz.InsertionAux.Families

/-!
# Edge insertion for the all-odd Lovász construction

This is auxiliary infrastructure for the known Lovász path-decomposition
argument, not a proof of the original open Erdős 184 conjecture.

Split every path containing a fixed root into its two branches. Reversing the
tail of either branch preserves its vertices and all its non-root edges, and
exchanges its root attachment with its far endpoint. Distinct root attachments
encode edge-disjointness. The finite basin argument finds orientations with one
missing attachment at an endpoint of a path avoiding the root. Extending that
unchanged path finishes the insertion. The endpoint changes telescope, and the
index type of the path family never changes.
-/

open SimpleGraph
open scoped BigOperators

namespace Lovasz

open InsertionAux InsertionAux.FormFamily

/-- Insert a missing edge while moving one endpoint from its far end to the
root, without changing the number of nonempty simple paths. -/
theorem edgeInsertion (V : Type*) [Fintype V] : EdgeInsertion V := by
  classical
  intro k P G u v hP hmissing huv hneighbor hv
  choose F hF using fun i : Fin k => PathForm.exists_form (P i) u
  have hpieces : pieces F = P := funext hF
  have hcover : Covers (pieces F) G.edgeFinset := by simpa only [hpieces] using hP
  have ha : Function.Injective (oldAttach F) := oldAttach_injective F hcover
  have hadj (b : Slot F) : G.Adj u (oldAttach F b) := by
    have he : s(u, oldAttach F b) ∈ G.edgeFinset :=
      (hcover.1 _).2 ⟨b.1.1, old_star_mem F b⟩
    simpa using he
  have hvnot : v ∉ Finset.univ.image (oldAttach F) := by
    rintro hv'
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp hv'
    exact hmissing (by simpa only [hb] using hadj b)
  let free : V → Prop := fun x => ∃ i : Fin k,
    u ∉ (pieces F i).walk.support ∧
      ((pieces F i).first = x ∨ (pieces F i).last = x)
  have hends (x : V) (hx : x = v ∨ ∃ b : Slot F, oldAttach F b = x) :
      free x ∨ ∃ b : Slot F, far F b = x := by
    have hxu : x ≠ u := by
      rcases hx with rfl | ⟨b, rfl⟩
      · exact huv.symm
      · exact (root_ne_oldAttach F b).symm
    have hxpos : 0 < endpointCount (pieces F) x := by
      rw [hpieces]
      rcases hx with rfl | ⟨b, rfl⟩
      · exact hv
      · exact hneighbor _ (hadj b)
    obtain ⟨i, hi⟩ := ForestAux.exists_endpoint (pieces F) hxpos
    rcases (F i).endpoint_branch hxu hi with hiu | ⟨s, hs, htip⟩
    · exact Or.inl ⟨i, hiu, hi⟩
    · exact Or.inr ⟨⟨(i, s), hs⟩, htip⟩
  obtain ⟨o, w, ho, hw⟩ := orient_to_free (oldAttach F) (far F) ha v hvnot free hends
  obtain ⟨i, hiu, hiend⟩ := hw
  have hQ : Covers (oriented F o) (rotatedSet F o G.edgeFinset) :=
    covers_oriented F hcover o ho.1
  have hiunchanged : oriented F o i = pieces F i :=
    (F i).orient_away (flag F o i) hiu
  have hiu' : u ∉ (oriented F o i).walk.support :=
    (congrArg (fun p : PathPiece V => u ∉ p.walk.support) hiunchanged).mpr hiu
  have hiend' : (oriented F o i).first = w ∨ (oriented F o i).last = w := by
    simpa only [hiunchanged] using hiend
  have hfresh : s(w, u) ∉ rotatedSet F o G.edgeFinset := by
    simpa only [Sym2.eq_swap] using missing_fresh F (S := G.edgeFinset) ho
  obtain ⟨Q, hQcover, hQends⟩ := ForestAux.extend_family hQ hfresh i hiend' hiu'
  refine ⟨Q, ?_, ?_⟩
  · have hrestore := insert_rotatedSet F hcover ho
    rw [show s(w, u) = s(u, w) from Sym2.eq_swap, hrestore] at hQcover
    exact hQcover
  · intro x
    have h₁ := hQends x
    have h₂ := missing_ends_balance F hcover hvnot ho x
    rw [hpieces] at h₂
    simpa only [eq_comm] using (show
      endpointCount Q x + (if v = x then 1 else 0) =
        endpointCount P x + (if u = x then 1 else 0) by omega)

end Lovasz
