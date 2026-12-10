import Submission.RemoteGeomRows
import Submission.SeamClip

/-! Clip actual summands with one fixed low residue to any interval. The auxiliary
self-sums really are natural sums of two stage-`t` integers, not sums of codes. -/
noncomputable section
namespace Erdos66.Geom.Remote
open Finset Layout

lemma quo_interval {a S d b : ℕ} (ha : a ≤ b) (hb : b ≤ a+S) :
    b/d ∈ Ico (a/d) (a/d + (S/d+2)) := by
  have h := (Nat.div_le_div_right (c:=d) hb).trans (Nat.add_div_le_div_add_div_add_one a S d)
  exact mem_Ico.mpr ⟨Nat.div_le_div_right ha,by omega⟩

lemma top_count {Y : Finset ℕ} {a S : ℕ} (d : ℕ) (h : ∀ b ∈ Y, a ≤ b ∧ b ≤ a+S) :
    (Y.image (· / d)).card ≤ S/d+2 := by
  apply (card_le_card (t:=Ico (a/d) (a/d+(S/d+2))) ?_).trans_eq (by simp)
  intro q hq; obtain ⟨b,hb,rfl⟩ := mem_image.mp hq; exact quo_interval (h b hb).1 (h b hb).2

lemma in_prog {Y : Finset ℕ} {a S d r : ℕ} (h : ∀ b ∈ Y, a ≤ b ∧ b ≤ a+S) (hr : ∀ b ∈ Y, b%d=r) :
    Y ⊆ Erdos66.Clip.prog (r+d*(a/d)) d (S/d+2) := by
  intro b hb
  obtain ⟨hl,hu⟩ := mem_Ico.mp (quo_interval (d:=d) (h b hb).1 (h b hb).2)
  refine mem_image.mpr ⟨b/d-a/d,mem_range.mpr (by omega),?_⟩
  change r+d*(a/d)+(b/d-a/d)*d=b
  rw [Nat.mul_comm (b/d-a/d),Nat.add_assoc,←Nat.mul_add,Nat.add_sub_of_le hl,←hr b hb,Nat.mod_add_div]

variable {A : Layout} {U V B : ℕ → ℕ} {t a S L J : ℕ} {Y : Finset ℕ}

/-- At a fixed lower residue the two copies of Y in its self-convolution both
satisfy the physical suffix constraints, with their *own actual labels*. Only
one top quotient is needed after fixing the exact self-sum target. -/
theorem suffix_clip (hb : LocalBounds A U V B) (hl : A.lo t ≤ L) (hh : L ≤ A.hi t)
    (hy : ∀ b ∈ Y, A.stage b=t ∧ A.liveAt t b) (r : ℕ) (hr : ∀ b ∈ Y, b%P A.M L=r)
    (hyI : ∀ b ∈ Y, a ≤ b ∧ b ≤ a+S) (ht : (Y.image (· / P A.M (A.hi t))).card ≤ J) :
    Y.card ≤ Nat.sqrt (2*(S/P A.M L+2)*(span (twoCost A V) L (A.hi t)*J)) := by
  apply Nat.le_sqrt'.mpr
  have hf (k : ℕ) : (Erdos66.Clip.fiber Y k).card ≤ span (twoCost A V) L (A.hi t) * J := by
    let X := Erdos66.Clip.fiber Y k
    have memX (z : Pair) (hz : z ∈ X) : (z.1 ∈ Y ∧ z.2 ∈ Y) ∧ z.1+z.2=k :=
      ⟨mem_product.mp (mem_filter.mp hz).1,(mem_filter.mp hz).2⟩
    have he : X ⊆ A.edges t t k := by
      intro z hz; obtain ⟨⟨h₁,h₂⟩,hs⟩ := memX z hz
      exact A.mem_edges.mpr ⟨hs,(hy _ h₁).1,(hy _ h₂).1,(hy _ h₁).2,(hy _ h₂).2⟩
    have bot : (X.image (modL A L)).card ≤ 1 := single_image fun z hz w hw =>
      (hr _ (memX z hz).1.1).trans (hr _ (memX w hw).1.1).symm
    have H := prefix_bound hh (twoCost A V) bot (fun f h₁ h₂ =>
      branch_two hb he ⟨⟨hl.trans h₁,h₂⟩,hl.trans h₁,h₂⟩)
    have top : (X.image (quoL A (A.hi t))).card ≤ J := by
      apply (card_le_card ?_).trans ht
      intro q hq; obtain ⟨z,hz,rfl⟩ := mem_image.mp hq; exact mem_image_of_mem _ (memX z hz).1.1
    simpa only [one_mul] using (finish (edges_sums he) A (A.hi t)).trans (Nat.mul_le_mul H top)
  have h := Erdos66.Clip.prog_clip Y (r+P A.M L*(a/P A.M L)) (P A.M L) (S/P A.M L+2) _ hf
  rwa [inter_eq_left.mpr (in_prog hyI hr)] at h

end Erdos66.Geom.Remote
