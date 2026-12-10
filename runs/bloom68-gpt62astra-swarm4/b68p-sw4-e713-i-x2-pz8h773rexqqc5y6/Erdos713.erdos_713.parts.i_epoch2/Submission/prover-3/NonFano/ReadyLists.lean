import Submission.NonFano.Signal

/-! # The two internal lists of an alias

All choices are made *after* erasing the center. In the tight 9/9 case,
reserve one private element of the first list; then only four of the five
choices on that side can deplete the second list.
-/

namespace NonFano.StarTest
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem ready_of_subsets {s : Star 4 V} {A B : Finset V}
    (hA : A ⊆ (joint G s.red (s.blue 0)).erase s.center)
    (hB : B ⊆ (joint G s.red (s.blue 1)).erase s.center)
    (ha : A.card = 5) (hb : B.card = 4) (hd : Disjoint A B) : Ready G s := by
  let f := (equivFinOfCardEq ha).symm
  let g := (equivFinOfCardEq hb).symm
  exact ⟨f.toEmbedding.trans (Function.Embedding.subtype _),
    g.toEmbedding.trans (Function.Embedding.subtype _), fun i j e => by
    change (f i : V) = (g j : V) at e
    exact disjoint_left.mp hd (f i).property (e.symm ▸ (g j).property),
    fun i => hA (f i).property, fun j => hB (g j).property⟩

private theorem ready_of_room {s : Star 4 V}
    (hA : 5 ≤ ((joint G s.red (s.blue 0)).erase s.center).card)
    (hB : 9 ≤ ((joint G s.red (s.blue 1)).erase s.center).card) : Ready G s := by
  obtain ⟨A,hA',ha⟩ := exists_subset_card_eq hA
  let B := (joint G s.red (s.blue 1)).erase s.center
  have hrem := le_card_sdiff A B
  obtain ⟨C,hC,hc⟩ := exists_subset_card_eq (show 4 ≤ (B \ A).card by change 9 ≤ B.card at hB; omega)
  exact ready_of_subsets hA' (hC.trans sdiff_subset) ha hc (disjoint_left.mpr fun _ hx hy =>
    (mem_sdiff.mp (hC hy)).2 hx)

/-- Two size-nine lists need not be disjoint. A single difference between
those lists is enough to fulfill both demands. No support hypothesis needed. -/
theorem ready_of_nine_ne {s : Star 4 V}
    (h0 : (joint G s.red (s.blue 0)).card = 9) (h1 : (joint G s.red (s.blue 1)).card = 9)
    (hne : joint G s.red (s.blue 0) ≠ joint G s.red (s.blue 1)) : Ready G s := by
  let A := joint G s.red (s.blue 0)
  let B := joint G s.red (s.blue 1)
  change A.card = 9 at h0; change B.card = 9 at h1
  have ha : 8 ≤ (A.erase s.center).card := by have := pred_card_le_card_erase (s := A) (a := s.center); omega
  by_cases hc : s.center ∈ B
  · have hab : ¬A ⊆ B := fun h => hne (eq_of_subset_of_card_le h (h1.trans h0.symm).le)
    obtain ⟨x,hx,hxb⟩ := not_subset.mp hab
    have hx' : x ∈ A.erase s.center := mem_erase.mpr ⟨fun e => hxb (e ▸ hc), hx⟩
    have hpool := card_erase_add_one hx'
    obtain ⟨F,hF,hf⟩ := exists_subset_card_eq (show 4 ≤ ((A.erase s.center).erase x).card by omega)
    have hxf : x ∉ F := fun h => (mem_erase.mp (hF h)).1 rfl
    have hb := card_erase_add_one hc
    have hr := le_card_sdiff F (B.erase s.center)
    obtain ⟨C,hC,hh⟩ := exists_subset_card_eq (show 4 ≤ ((B.erase s.center) \ F).card by omega)
    refine ready_of_subsets (A := insert x F) (B := C) (insert_subset hx' (hF.trans (erase_subset ..)))
      (hC.trans sdiff_subset) (by simp [hxf, hf]) hh ?_
    apply disjoint_left.mpr; intro v hv hv'
    obtain ⟨hvB,hvF⟩ := mem_sdiff.mp (hC hv')
    rcases mem_insert.mp hv with rfl | h
    · exact hxb (mem_of_mem_erase hvB)
    · exact hvF h
  · apply ready_of_room (by omega : 5 ≤ (A.erase s.center).card)
    change 9 ≤ (B.erase s.center).card
    simp [hc, h1]

/-- With ten witnesses on both lists, there is room even if they coincide. -/
theorem ready_of_ten_le {s : Star 4 V}
    (h0 : 10 ≤ ThickUI.codeg G s.red (s.blue 0)) (h1 : 10 ≤ ThickUI.codeg G s.red (s.blue 1)) :
    Ready G s := by
  change 10 ≤ (joint G s.red (s.blue 0)).card at h0
  change 10 ≤ (joint G s.red (s.blue 1)).card at h1
  apply ready_of_room <;> (apply le_trans _ pred_card_le_card_erase; omega)

/-- The uniform cutoff-10 signal implies readiness at every group, dummy or real. -/
theorem Rich.ready {r : ℕ} {a : Sample r 4 V} (h : Rich G a 10) (i : Fin r) : Ready G (a i) :=
  ready_of_ten_le (h i i 0) (h i i 1)

/-- Exact bridge from the compiler obstruction to the fixed-cutoff test. -/
theorem NoReadySample.noRichSample (h : NoReadySample G) : NoRichSample G :=
  fun a hs hr => h a hs (fun i j _ u => (by decide : 9 ≤ 10).trans (hr i j u)) hr.ready

end NonFano.StarTest
