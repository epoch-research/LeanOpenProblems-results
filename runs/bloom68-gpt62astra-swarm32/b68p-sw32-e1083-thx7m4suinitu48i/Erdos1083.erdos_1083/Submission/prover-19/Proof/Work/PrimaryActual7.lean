import Submission.Proof.Work.PrimaryWindow7
import Submission.Proof.Work.PrimaryNullPrice17
import Submission.Proof.Work.PrimaryFlatPrice7

/-! # All primary native split prices at a single pre-data constant -/
noncomputable section
namespace Erdos1083.PrimarySite7
open PolarJoint19 Finset
open scoped Classical

private theorem image_sites {α β : Type*} (E : Finset α) (q : α → β) {P : β → Prop}
    (h : ∀ z ∈ E, P (q z)) : ∀ u ∈ E.image q, P u := by
  rintro u hu; obtain ⟨z,hz,rfl⟩ := mem_image.mp hu; exact h z hz

/-- Use the two real-quadric and two flat prices, with no geometric or pricing
premises except the genuine, strictly smaller induction calls. -/
theorem primary_rule {d e f L : ℕ} {ε : ℝ} (D : ℕ) (he : 2≤d-e) (hf : 2≤d-f)
    (hL : 2≤L) (hε : 0<ε) (calls : SplitGate d e f) : ∃ C : ℝ, 0<C ∧ PrimaryRule D d e f L ε C := by
  apply of_four
  · intro hp
    obtain ⟨C,hC,bill⟩ := PrimaryNullPrice17.high_columns (K:=ℝ) D he hf hp hL hε calls
    refine ⟨C,hC,?_⟩
    rintro i X Y T Z s ⟨b,hb,hs,hd⟩ mask ends root marks high
    exact bill i X Y T Z s b (RingHom.id ℝ) hb hs hd mask ends root
      (image_sites Z Prod.fst marks) (image_sites Z Prod.snd high)
  · intro hp
    obtain ⟨C,hC,bill⟩ := PrimaryFlatPrice7.high_columns (K:=ℝ) D he hf hp hL hε calls
    refine ⟨C,hC,?_⟩
    rintro i X Y T Z s ⟨b,hb,hs,hd⟩ mask ends - marks high
    exact bill i X Y T Z s b (RingHom.id ℝ) hb hs hd mask ends
      (image_sites Z Prod.fst marks) (image_sites Z Prod.snd high)
  · intro hp
    obtain ⟨C,hC,bill⟩ := PrimaryNullPrice17.high_rows (K:=ℝ) D he hf hp hL hε calls
    refine ⟨C,hC,?_⟩
    rintro i X Y T Z s ⟨b,hb,hs,hd⟩ mask ends root marks high
    exact bill i X Y T Z s b (RingHom.id ℝ) hb hs hd mask ends root
      (image_sites Z Prod.snd marks) (image_sites Z Prod.fst high)
  · intro hp
    obtain ⟨C,hC,bill⟩ := PrimaryFlatPrice7.high_rows (K:=ℝ) D he hf hp hL hε calls
    refine ⟨C,hC,?_⟩
    rintro i X Y T Z s ⟨b,hb,hs,hd⟩ mask ends - marks high
    exact bill i X Y T Z s b (RingHom.id ℝ) hb hs hd mask ends
      (image_sites Z Prod.snd marks) (image_sites Z Prod.fst high)

end Erdos1083.PrimarySite7
