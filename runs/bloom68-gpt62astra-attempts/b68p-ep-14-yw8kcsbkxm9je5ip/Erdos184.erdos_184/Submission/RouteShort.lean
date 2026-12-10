import Submission.ClassesCount
import Submission.ClassesGraph

/-! # Shortening the within-class words

Only connectivity in the allowed part of the codegree graph is needed from
`Classes.via`. Even when its word-length budget is just `t^3`, the ambient
independence bound gives a much shorter word *in the same allowed set*.
This is the diameter estimate needed before substituting two edges for one.
-/

namespace EG184.Local.RouteConstruction

variable {t : ℕ} {A S : Finset ℕ} {E : Edges}

/-- Within-class word length interface. Keeping this separate from the
walk arithmetic makes explicit which length is counted before lifting. -/
def ClassWords (C : Classes t A S E) (m : ℕ) : Prop :=
  ∀ x ∈ S \ C.hubs, ∀ y ∈ S \ C.hubs, C.idx x = C.idx y →
    ∀ (l : Hue) (F : Finset ℕ), F.card ≤ t^48 → ∃ w : Word,
      Via x y ((C.hubs.filter fun z => C.forced z = l) \ F) m w ∧ w.IsChain (AdjC t A E)

/-- Apply a small connected dominating layer in the graph induced by the
permitted hubs and the two ends. The layer is only a shortcut witness and
does not modify the hubs or colors in the given certificate. -/
lemma classWords_of_indepBound (C : Classes t A S E)
    (hi : ClassConstruction.IndepBound (codegreeGraph t A E) S (t^2)) :
    ClassWords C (4*t^2+10) := by
  intro x hx y hy hidx l F hF
  obtain ⟨w,hw,hchain⟩ := C.via x hx y hy hidx l F hF
  let G := codegreeGraph t A E
  let K := (C.hubs.filter fun z => C.forced z = l) \ F
  let U := insert x (insert y K)
  have hKS : K ⊆ S := Finset.Subset.trans Finset.sdiff_subset ((Finset.filter_subset ..).trans C.hubs_sub)
  have hUS : U ⊆ S := Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hx).1,
    Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hy).1,hKS⟩⟩
  have hin (z : ℕ) (hz : z ∈ w) : z ∈ U := by
    simpa only [U, Finset.mem_insert] using hw.inside z hz
  have hc : w.IsChain (ClassConstruction.within G U).Adj :=
    hchain.imp_of_mem_imp fun a b ha hb hab => ⟨hin a ha,hin b hb,hab⟩
  have hh : w.head hw.ne = x := by simpa [List.head?_eq_some_head hw.ne] using hw.head
  have hl : w.getLast hw.ne = y := by simpa [List.getLast?_eq_some_getLast hw.ne] using hw.last
  have hr := (SimpleGraph.Walk.ofSupport w hw.ne hc).reachable
  rw [hh,hl] at hr
  obtain ⟨L,hLU,⟨I,hIU,hI,hsize⟩,connect⟩ := ClassConstruction.exists_layer G U
  obtain ⟨q,hq,hqc⟩ := connect x (Finset.mem_insert_self ..) y
    (Finset.mem_insert_of_mem (Finset.mem_insert_self ..)) hr
  have hcount := hi I (hIU.trans hUS) hI
  refine ⟨q,⟨hq.ne,hq.head,hq.last,hq.len.trans (by omega),?_⟩,hqc⟩
  intro z hz
  rcases hq.inside z hz with he | he | h
  · exact .inl he
  · exact .inr (.inl he)
  · simpa only [U, Finset.mem_insert] using hLU h

end EG184.Local.RouteConstruction
