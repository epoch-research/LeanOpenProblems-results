import Submission.PathCapFamily
import Submission.ChainParity

/-! # Orienting the whole endpoint-closed family

Reversal reverses both indices and the tuple; the same one-pin constant
works. `orient_half` charges at most a factor two for naming a start side.
-/
namespace E571.PathCap
open Finset SimpleGraph
variable {n j : ℕ} {H : Host n}

lemma Path.side_pt (p : Path H j) {i : ℕ} (hi : i ≤ j) : H.side (p.pt i) = Chain.turn (H.side (p.pt 0)) i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Chain.turn_succ,← ih (by omega)]; have h := H.apart (p.next i hi)
    exact (show ∀ x y : Bool, x ≠ y → y = !x by decide) _ _ h

open scoped Classical in
def reversed (F : Finset (Path H j)) := F.image Path.reverse

@[simp] lemma card_reversed (F : Finset (Path H j)) : #(reversed F) = #F := by
  classical exact card_image_of_injective _ Path.reverse_injective

lemma reverse_ends (p : Path H j) : p.reverse.ends = p.ends.swap := by
  simp only [Path.ends,Path.reverse_pt _ (Nat.zero_le _),Path.reverse_pt _ le_rfl,Nat.sub_zero,Nat.sub_self,Prod.swap_prod_mk]

lemma reversed_fiber (F : Finset (Path H j)) (p : Path H j) :
    fiber (reversed F) Path.ends p.reverse.ends = reversed (fiber F Path.ends p.ends) := by
  classical
  ext q; simp only [mem_fiber,reversed,mem_image]; constructor
  · rintro ⟨⟨r,hr,rfl⟩,he⟩; exact ⟨r,⟨hr,Prod.swap_injective (by simpa only [reverse_ends] using he)⟩,rfl⟩
  · rintro ⟨r,⟨hr,he⟩,rfl⟩
    exact ⟨⟨r,hr,rfl⟩,by rw [reverse_ends,reverse_ends,he]⟩

lemma Heavy.reversed {F : Finset (Path H j)} {M : ℕ} (hf : Heavy F M) : Heavy (reversed F) M := by
  intro q hq; obtain ⟨p,hp,rfl⟩ := mem_image.mp hq; rw [reversed_fiber,card_reversed]; exact hf p hp

lemma OnePin.reversed {F : Finset (Path H j)} {A : ℕ} (hf : OnePin F A) : OnePin (reversed F) A := by
  classical
  intro q hq i hi hi' x; obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
  rw [reversed_fiber]; apply le_trans _ (hf p hp (j-i) (by omega) (by omega) x)
  rw [← card_reversed (fiber (fiber F Path.ends p.ends) (·.pt (j-i)) x)]
  apply card_le_card; intro q hq; obtain ⟨hr,he⟩ := mem_fiber.mp hq
  obtain ⟨r,hr₁,rfl⟩ := mem_image.mp hr
  exact mem_image.mpr ⟨r,mem_fiber.mpr ⟨hr₁,by simpa only [Path.reverse_pt _ hi'.le] using he⟩,rfl⟩

open scoped Classical in
/-- Restriction to a start side retains whole endpoint fibres. -/
def onSide (F : Finset (Path H j)) (s : Bool) := F.filter (fun p => H.side (p.pt 0) = s)

lemma Heavy.onSide {F : Finset (Path H j)} {M : ℕ} (hf : Heavy F M) (s : Bool) : Heavy (onSide F s) M := by
  classical
  intro p hp; obtain ⟨hF,hs⟩ := mem_filter.mp hp
  suffices eqn : fiber (PathCap.onSide F s) Path.ends p.ends = fiber F Path.ends p.ends by rw [eqn]; exact hf p hF
  ext q; simp only [mem_fiber,PathCap.onSide,mem_filter]; constructor
  · exact fun h => ⟨h.1.1,h.2⟩
  · rintro ⟨hq,he⟩; exact ⟨⟨hq,(congrArg H.side (congrArg Prod.fst he)).trans hs⟩,he⟩

lemma orient_half (F : Finset (Path H j)) : ∃ s : Bool, #F ≤ 2*#(onSide F s) := by
  classical
  have e : onSide F true = F.filter (fun p => ¬ H.side (p.pt 0) = false) := by ext; simp [onSide]
  have both : #(onSide F false) + #(onSide F true) = #F := by rw [e]; apply card_filter_add_card_filter_not
  by_cases h : #F ≤ 2*#(onSide F true)
  · exact ⟨true,h⟩
  · exact ⟨false,by omega⟩

end E571.PathCap
