import Submission.EG.Orient
import Submission.EG.Parity
import Submission.EG.WordPerm
import Submission.EG.WordSplit

/-! A linear cycle-and-edge partition bound for bipartite graphs. -/

namespace EG

theorem bip_pack {W A : Finset ℕ} {E : Edges} (h : On W E) (ha : Crosses A E) :
    Packed E (2 * W.card) := by
  obtain ⟨F, hf, hk, evenF⟩ := parity_reduce h
  have hr : E \ F ⊆ E := Finset.sdiff_subset
  have ho : On W (E \ F) := fun e he => h e (hr he)
  obtain ⟨p,s,hfit,hd⟩ := orient_low ho evenF
  obtain ⟨L,hn,hL,hdesc,hl⟩ := perm_words p s hfit
  have hp := word_pack ho (A := A) (fun e he => ha e (hr he)) L hn hL hl
  have hF := packed_singles (W := W) (E := F) (fun e he => h e (hf he))
  have hh := hp.join hF Finset.sdiff_disjoint
  rw [Finset.sdiff_union_of_subset hf] at hh
  exact hh.mono (by omega)

end EG
