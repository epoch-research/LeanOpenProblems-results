import Submission.Twins.Estimates
import Submission.Layout

/-! A fresh two-edge link for two external ports of the same color. We can
exclude a whole previously spent edge set and one extra midpoint. -/

noncomputable section
open SimpleGraph Finset
namespace EG.Twins
variable {V : Type*} [Fintype V] {G : SimpleGraph V} {A : Finset V} {m : ℕ}
variable {T : Classes G A m} (J : Layout T)

open Classical in
private def blocked (F : ES V) (x : V) := univ.filter fun z => s(x,z) ∈ F

private lemma card_blocked (F : ES V) (x : V) : (blocked F x).card ≤ load F x := by
  classical
  apply card_le_card_of_injOn (fun z => s(x,z))
  · intro z hz; exact mem_filter.mpr ⟨(mem_filter.mp hz).2, Sym2.mem_mk_left ..⟩
  · intro z _ w _ h; exact Sym2.congr_right.mp h

private lemma palette_card : T.W.card ≤ T.r*513 := by
  classical
  simpa [Classes.W] using card_biUnion_le_card_mul (range T.r) T.wit 513
    (fun i hi => (T.wit_card i (mem_range.mp hi)).le)

private lemma palette_inside : T.W ⊆ J.S := by
  classical
  intro z hz
  obtain ⟨i, hi, hz⟩ := mem_biUnion.mp hz
  exact J.incl_bin i (mem_range.mp hi) z (T.wit_bin i (mem_range.mp hi) z hz)

private lemma zone_edge {x z : V} (h : G.Adj x z) (hx : x ∉ J.S) (hz : z ∈ J.S)
    (hw : z ∉ T.W) : s(x,z) ∈ Zone G J.S T.W := by
  classical
  refine mem_filter.mpr ⟨mem_edgeFinset.mpr h, ⟨z, hz, Sym2.mem_mk_right ..⟩, ?_⟩
  rintro ⟨v, hv, he⟩
  obtain rfl | rfl := Sym2.mem_iff.mp he
  · exact (hx (palette_inside J hv)).elim
  · exact (hw hv).elim

open Classical in
lemma midpoint (hm : 1024 ≤ m) {x y : V} (hx : x ∈ T.D \ J.S) (hy : y ∈ T.D \ J.S)
    (hne : x ≠ y) (hcol : T.col x = T.col y) (F : ES V) (avoid : Finset V)
    (ha : avoid.card ≤ 1) (lx : load F x ≤ 256+5*m^333333) (ly : load F y ≤ 256+5*m^333333) :
    ∃ z ∈ J.S, z ∉ avoid ∧ G.Adj x z ∧ G.Adj y z ∧
      s(x,z) ∈ Zone G J.S T.W \ F ∧ s(y,z) ∈ Zone G J.S T.W \ F := by
  obtain ⟨hxD, hxS⟩ := mem_sdiff.mp hx
  obtain ⟨hyD, hyS⟩ := mem_sdiff.mp hy
  have hmany := T.many x hxD y hyD hne hcol
  have hbad : (T.W ∪ avoid ∪ blocked F x ∪ blocked F y).card < m^950000 := calc
    _ ≤ (T.W.card + avoid.card + (blocked F x).card) + (blocked F y).card := by
      apply (card_union_le ..).trans; gcongr
      apply (card_union_le ..).trans; gcongr; exact card_union_le ..
    _ ≤ T.r*513 + 1 + (256+5*m^333333) + (256+5*m^333333) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add palette_card ha) ((card_blocked F x).trans lx))
        ((card_blocked F y).trans ly)
    _ < _ := midpoint_budget hm T.rc
  obtain ⟨z, hz, hnot⟩ := exists_mem_notMem_of_card_lt_card (hbad.trans_le hmany)
  obtain ⟨hbin, hxz, hyz⟩ := (mem_filter.mp hz).2
  simp only [mem_union, blocked, mem_filter, mem_univ, true_and, not_or] at hnot
  have hzS := J.incl_bin _ (T.lt_col x hxD) _ hbin
  exact ⟨z, hzS, hnot.1.1.2, hxz, hyz,
    mem_sdiff.mpr ⟨zone_edge J hxz hxS hzS hnot.1.1.1, hnot.1.2⟩,
    mem_sdiff.mpr ⟨zone_edge J hyz hyS hzS hnot.1.1.1, hnot.2⟩⟩

end EG.Twins
