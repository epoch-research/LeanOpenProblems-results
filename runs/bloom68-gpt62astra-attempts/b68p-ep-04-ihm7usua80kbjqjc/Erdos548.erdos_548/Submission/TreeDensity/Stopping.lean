import Submission.TreeDensity.RootBills
import Submission.TreeDensity.TreeSplit

/-! All rooted finite trees, with genuine `SimpleGraph.Copy` embeddings. -/
namespace Erdos548.AverageStopping
open Finset SimpleGraph
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Multiply the expected number of stopped arcs by `(n-1)!`. For a tree,
`card W - 1` is its number of edges. -/
theorem stopping (G : SimpleGraph V) {W : Type*} [Fintype W] (T : SimpleGraph W)
    (ht : T.IsTree) (c : W) : bill G (fits G T c) ≤ (Fintype.card W - 1) * unit V := by
  classical
  rcases subsingleton_or_nontrivial W with hW | hW
  · have all (x : V) (S : Finset V) : fits G T c x S := by
      let f : T →g G := ⟨fun _ => x, fun {u v} huv => (huv.ne (Subsingleton.elim u v)).elim⟩
      exact ⟨f.toCopy (fun u v _ => Subsingleton.elim u v), rfl, fun i hi => (hi (Subsingleton.elim i c)).elim⟩
    simp [bill, mass, miss, all]
  obtain ⟨d,hcd⟩ := ht.connected.preconnected.exists_adj_of_nontrivial c
  obtain ⟨L,hc,hd,htL,htR,cut⟩ := tree_split T ht c d hcd
  let P := fits G (T.induce L) ⟨c,hc⟩
  let Q := fits G (T.induce Lᶜ) ⟨d,hd⟩
  have subL : bill G P ≤ (Fintype.card L - 1) * unit V := stopping G (T.induce L) htL ⟨c,hc⟩
  have subR : bill G Q ≤ (Fintype.card ↥Lᶜ - 1) * unit V := stopping G (T.induce Lᶜ) htR ⟨d,hd⟩
  have glue : bill G (fits G T c) ≤ bill G (fun x => join (P x) (push G Q x)) := by
    apply bill_le
    rintro x S hx ⟨A,B,hA,hB,hdis,hL,y,hy,hxy,hR⟩
    obtain ⟨f,hc',_,hm'⟩ := paste_pinned G T hc hd cut hA hB hx hdis hy hxy hL
      (mono_fits G (T.induce Lᶜ) ⟨d,hd⟩ y (erase_subset y B) hR)
    exact ⟨f,hc',hm'⟩
  have hcard : Fintype.card L + Fintype.card ↥Lᶜ = Fintype.card W := by
    simpa using (card_filter_add_card_filter_not (s := (univ : Finset W)) (fun x => x ∈ L))
  have posL := Fintype.card_pos_iff.mpr (show Nonempty L from ⟨⟨c,hc⟩⟩)
  have posR := Fintype.card_pos_iff.mpr (show Nonempty ↥Lᶜ from ⟨⟨d,hd⟩⟩)
  have count : (Fintype.card L - 1) + (1 + (Fintype.card ↥Lᶜ - 1)) = Fintype.card W - 1 := by omega
  apply (glue.trans (bill_join G P (push G Q))).trans
  calc bill G P + bill G (push G Q) ≤ (Fintype.card L - 1) * unit V +
        (unit V + (Fintype.card ↥Lᶜ - 1) * unit V) :=
      add_le_add subL ((bill_push G Q (mono_fits G _ _)).trans (Nat.add_le_add_left subR _))
    _ = _ := by rw [← count, add_mul, add_mul, one_mul]
termination_by Fintype.card W
decreasing_by
  all_goals classical
  all_goals first | exact Fintype.card_subtype_lt (p := (· ∈ L)) hd
                  | exact Fintype.card_subtype_lt (p := (· ∈ Lᶜ)) (show c ∉ Lᶜ from fun h => h hc)

end
end Erdos548.AverageStopping
