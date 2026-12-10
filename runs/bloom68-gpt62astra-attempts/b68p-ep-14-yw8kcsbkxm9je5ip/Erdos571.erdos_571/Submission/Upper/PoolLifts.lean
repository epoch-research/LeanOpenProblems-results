import Submission.Upper.PoolBoard
import Submission.Upper.BounceLift
import Submission.Upper.MiddleTransition

/-! Two fresh rich lifts through a private pin, with any required number of
ordinary residual steps at the other end. The bounded-blacklist statement
is upgraded to raw richness before realizing a frame. -/

namespace Erdos571.Local.Pool
open Finset SimpleGraph Batch Bounce

variable {V : Type} {G : SimpleGraph V} {j k s Q : ℕ} {x y : V}

lemma rich_draw (h : RichEnds G j s x y) (T : Finset V) (room : T.card < s) : Draw G j x y T := by
  obtain ⟨p,⟨hs,he⟩,ok⟩ := avoid_of_packed (ok := fun p : Segment G j ↦ p.get 0 = x ∧ p.get j = y) h T room
  exact ⟨p,hs,he,ok⟩

lemma pack_draw (f : ∀ T : Finset V, T.card ≤ k*Q → Draw G k x y T) : RichEnds G k Q x y := by
  apply packed_of_avoid (ok := fun p ↦ p.get 0 = x ∧ p.get k = y)
  intro T hT; obtain ⟨p,hs,he,ok⟩ := f T hT; exact ⟨p,⟨hs,he⟩,ok⟩

private def joined {a b : ℕ} (p : Segment G a) (q : Segment G b) (atPin : p.get a = q.get 0)
    (apart : ∀ i ≤ a, ∀ u, 0 < u → u ≤ b → p.get i ≠ q.get u) : Segment G (a+b) :=
  Segment.ofSeq (fun i ↦ if i ≤ a then p.get i else q.get (i-a))
    (by
      intro i hi l hl eq
      split_ifs at eq with h₁ h₂ h₂
      · exact Segment.inj h₁ h₂ eq
      · exact (apart i h₁ _ (by omega) (by omega) eq).elim
      · exact (apart l h₂ _ (by omega) (by omega) eq.symm).elim
      · have := Segment.inj (by omega : i-a ≤ b) (by omega : l-a ≤ b) eq; omega)
    (by
      intro i hi
      rcases lt_trichotomy i a with h | rfl | h
      · simpa only [if_pos h.le,if_pos (show i+1 ≤ a by omega)] using p.adj h
      · simpa only [if_pos le_rfl,if_neg (by omega : ¬i+1 ≤ i),Nat.add_sub_cancel_left,atPin] using q.adj (a := 0) (by omega)
      · simpa only [if_neg h.not_ge,if_neg (by omega : ¬i+1 ≤ a),show i+1-a = (i-a)+1 by omega] using q.adj (a := i-a) (by omega))

lemma double_draw {P Y : Finset V} (cross : ∀ u ∈ P, ∀ v ∈ Y, RichEnds G j s u v)
    (hx : x ∈ Y) (hy : y ∈ Y) (hne : x ≠ y) (hj : 0 < j) (T : Finset V)
    (pins : T.card+2 < P.card) (room : T.card+(j+1) < s) : Draw G (j+j) x y T := by
  classical
  have h₁ := card_insert_le y T
  have h₂ := card_insert_le x (insert y T)
  obtain ⟨u,hu,fresh⟩ := exists_mem_notMem_of_card_lt_card (show (insert x (insert y T)).card < P.card by omega)
  simp only [mem_insert,not_or] at fresh
  obtain ⟨p,ps,pe,okp⟩ := rich_draw (Middle.rich_reverse (cross u hu x hx)) (insert y T) (by omega)
  let names := (range (j+1)).image p.get
  have hnm : names.card ≤ j+1 := card_image_le.trans_eq (card_range _)
  obtain ⟨q,qs,qe,okq⟩ := rich_draw (cross u hu y hy) (T ∪ names) ((card_union_le ..).trans_lt (by omega))
  have apart (i : ℕ) (hi : i ≤ j) (b : ℕ) (hb : 0 < b) (hb' : b ≤ j) : p.get i ≠ q.get b := by
    rcases hb'.eq_or_lt with rfl | ht
    · rw [qe]
      rcases eq_or_ne i 0 with rfl | hn
      · rwa [ps]
      rcases hi.eq_or_lt with rfl | hi
      · rw [pe]; exact fresh.2.1
      · exact fun eq ↦ okp i (by omega) hi (eq ▸ mem_insert_self ..)
    · exact fun eq ↦ okq b hb ht (eq ▸ mem_union_right _ (mem_image_of_mem _ (mem_range.mpr (by omega : i < j+1))))
  let r := joined p q (pe.trans qs.symm) apart
  have read (i : ℕ) (hi : i ≤ j+j) : r.get i = if i ≤ j then p.get i else q.get (i-j) := Segment.get_ofSeq hi
  refine ⟨r,by simpa [read _ (Nat.zero_le _)] using ps,by simpa [read _ le_rfl,hj.ne'] using qe,?_⟩
  intro i hi hit
  rw [read _ hit.le]
  split_ifs with h
  · rcases h.eq_or_lt with rfl | ht
    · simpa [pe] using fresh.2.2
    · exact fun he ↦ okp i hi ht (mem_insert_of_mem he)
  · exact fun he ↦ okq _ (by omega) (by omega) (mem_union_left _ he)

/-- Required side of the far endpoint after `r` ordinary edges. -/
def parity : ℕ → Bool
  | 0 => false
  | r+1 => !parity r

/-- The residual arm can always be moved to avoid a bounded set. In
particular no hub-hub arm has to share its residual with any other sheet. -/
lemma Board.extend {Y : Finset V} {M b L : ℕ} (B : Board G Y M) (room : L+2 < M)
    (base : ∀ z ∈ B.side false, x ≠ z → ∀ T : Finset V, T.card ≤ L → Draw G b x z T)
    (r : ℕ) {z : V} (hz : z ∈ B.side (parity r)) (ne : x ≠ z) (T : Finset V) (size : T.card+r ≤ L) :
    Draw G (b+r) x z T := by
  classical
  induction r generalizing T z with
  | zero => exact base z hz ne T size
  | succ r ih =>
    have h₁ := card_insert_le z T
    have h₂ := card_insert_le x (insert z T)
    obtain ⟨w,hw,e,hf⟩ := B.step _ _ hz (insert x (insert z T)) (by omega)
    simp only [mem_insert,not_or] at hf
    exact draw_snoc (ih (by simpa [parity] using hw) (Ne.symm hf.1) (insert z T) (by omega)) ne hf.2.2 e.symm

end Erdos571.Local.Pool
