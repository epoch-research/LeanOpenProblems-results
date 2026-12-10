import Submission.Parts.Rich
import Submission.Parts.PathLayers

/-! Iterate over segment lengths. Lightness is measured in the projection of the current
surviving family, so it is hereditary when paths are discarded. -/
namespace ET.LinkProof
open Finset
noncomputable section
variable {V : Type}

open Classical in
/-- Either at least half the paths remain after cleaning at length `m+1`, or a positive
fraction have a rich segment at one fixed position. -/
lemma prune_step {n m B : ℕ} (hj : m+1 ≤ n) (H : ℕ) (P : Finset (Seq V n)) (ht : Thin P m B) :
    (∃ L ⊆ P, Thin L (m+1) (B+H) ∧ P.card ≤ 2*L.card) ∨
    ∃ o, o+(m+1) ≤ n ∧ ∃ Q ⊆ subfam P o (m+1),
      (∀ q ∈ Q, H ≤ (fib Q ends (ends q)).card) ∧
      P.card ≤ (2*(n+1))*(P.filter (fun p => seg o (m+1) p ∈ Q)).card := by
  let I := (range (n+1)).filter (fun o => o+(m+1) ≤ n)
  let F (o : ℕ) := (subfam P o (m+1)).filter (fun q => H ≤ (fib (subfam P o (m+1)) ends (ends q)).card)
  let bad (o : ℕ) := P.filter (fun p => seg o (m+1) p ∈ F o)
  let L := P.filter (fun p => ∀ o ∈ I, seg o (m+1) p ∉ F o)
  have hL : L ⊆ P := filter_subset _ _
  by_cases h : P.card ≤ 2*L.card
  · left; refine ⟨L,hL,?_,h⟩
    intro o l ho hl z
    by_cases hm : l ≤ m
    · exact (thin_mono hL ht _ _ ho hm z).trans (Nat.le_add_right _ _)
    · have heq : l=m+1 := by omega
      subst l; by_contra! hbig
      obtain ⟨q,hq⟩ := card_pos.mp (by omega : 0 < (fib (subfam L o (m+1)) ends z).card)
      obtain ⟨hq,he⟩ := mem_fib.mp hq; obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
      apply (mem_filter.mp hp).2 o (mem_filter.mpr ⟨mem_range.mpr (by omega),ho⟩)
      apply mem_filter.mpr; refine ⟨mem_image_of_mem _ (hL hp),?_⟩
      rw [he]; exact (by omega : H ≤ (fib (subfam L o (m+1)) ends z).card).trans (card_le_card (fib_mono (subfam_mono hL _ _) _ _))
  · right
    obtain ⟨o,ho,hmax⟩ := I.exists_max_image (fun o => (bad o).card) ⟨0,mem_filter.mpr ⟨mem_range.mpr (by omega),by simpa using hj⟩⟩
    have hcov : (P \ L).card ≤ I.card * (bad o).card := count_cover _ I bad _ (by
      intro p hp; obtain ⟨hp,hn⟩ := mem_sdiff.mp hp
      by_contra! h'; apply hn; apply mem_filter.mpr; refine ⟨hp,?_⟩
      intro i hi he; exact h' i hi (mem_filter.mpr ⟨hp,he⟩)) hmax
    refine ⟨o,(mem_filter.mp ho).2,F o,filter_subset _ _,?_,?_⟩
    · intro q hq; have he := (mem_filter.mp hq).2
      refine he.trans (card_le_card ?_)
      intro r h; obtain ⟨hr,eq⟩ := mem_fib.mp h
      exact mem_fib.mpr ⟨mem_filter.mpr ⟨hr,eq ▸ he⟩,eq⟩
    · have hic : I.card ≤ n+1 := (card_filter_le ..).trans_eq (card_range _)
      change P.card ≤ _ * (bad o).card
      calc P.card ≤ 2*(P \ L).card := by have := card_sdiff_add_card_eq_card hL; omega
           _ ≤ 2*((n+1)*(bad o).card) := Nat.mul_le_mul_left _ (hcov.trans (Nat.mul_le_mul_right _ hic))
           _ = _ := by ac_rfl

/-- A dense layered family of full paths with all segments of length at most `m` light. -/
def Corpus [Fintype V] (G : SimpleGraph V) (k d m B : ℕ) :=
  ∃ (P : Finset (Seq V (k+3))) (tag : V → Fin (k+4)),
    (∀ p ∈ P, Walks G p) ∧ (∀ p ∈ P, ∀ i, tag (p i) = i) ∧ Thin P m B ∧
      Fintype.card V*d^(k+3) ≤ B*P.card

lemma initial_corpus (k : ℕ) : ∃ B : ℕ, 0 < B ∧ ∀ {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ), B ≤ d → (∀ v, d ≤ G.degree v) → Corpus G k d 1 B := by
  classical
  let N := k+3
  let B := 2*(N+1) + 2^N*(N+1)^(N+1)
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  intro V inst G da d hd hdeg
  let q := d-(N+1)
  have hq : d ≤ 2*q := by dsimp [B] at hd; dsimp [q]; omega
  let P := simpleSeq G N
  have hp (p) (h : p ∈ P) : Walks G p ∧ Function.Injective p := (mem_filter.mp h).2
  obtain ⟨tag,T,hT,hpos,hcnt⟩ := layer_family P (fun p h => (hp p h).2)
  refine ⟨T,tag,fun p h => (hp _ (hT h)).1,hpos,?_,?_⟩
  · intro o l ho hl z; exact (thin_one T _ _ ho hl z).trans (by dsimp [B]; omega)
  · change Fintype.card V*d^N ≤ B*T.card
    have hsmall : Fintype.card V*q^N ≤ P.card := simple_count G N q (fun v => (by dsimp [q,B] at *; omega : q+(N+1) ≤ d).trans (hdeg v)) (le_refl _)
    calc Fintype.card V*d^N ≤ Fintype.card V*(2*q)^N := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq _)
         _ = 2^N*(Fintype.card V*q^N) := by rw [mul_pow]; ac_rfl
         _ ≤ 2^N*((N+1)^(N+1)*T.card) := Nat.mul_le_mul_left _ (hsmall.trans hcnt)
         _ = (2^N*(N+1)^(N+1))*T.card := by ac_rfl
         _ ≤ _ := Nat.mul_le_mul_right _ (by dsimp [B]; omega)

/-- Inductively clean segments, always keeping the threshold uniform over all hosts. -/
lemma clean_or_full (k s K : ℕ) (hs : 0 < s) (hK : 0 < K) (i : ℕ) (hki : i ≤ k) :
    ∃ C : ℕ, 0 < C ∧ ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (c : V → Bool) (d : ℕ), C ≤ d → 0 < Fintype.card V → (∀ v, d ≤ G.degree v ∧ G.degree v ≤ K*d) →
      Full G c k s ∨ Corpus G k d (i+1) C := by
  classical
  induction i with
  | zero =>
    obtain ⟨B,hB,h⟩ := initial_corpus k
    exact ⟨B,hB,fun G _ c d hd _ hg => Or.inr (h G d hd (fun v => (hg v).1))⟩
  | succ i ih =>
    obtain ⟨B,hB,hprev⟩ := ih (by omega)
    let n := k+3
    let m := i+1
    let b := B*(2*(n+1))*K^(n-(m+1))
    have hb : 0 < b := by dsimp [b]; positivity
    obtain ⟨H,hH,hforces⟩ := heavy_forces k m s K B b (by dsimp [m]; omega) hs hK hB hb
    let C := 2*B+H
    refine ⟨C,by dsimp [C]; omega,?_⟩
    intro V inst G da c d hd hn hg
    have hd' : 0 < d := by dsimp [C] at hd; omega
    rcases hprev G c d (by dsimp [C] at hd; omega) hn hg with hfull | ⟨P,tag,hwalk,htag,hthin,hcnt⟩
    · exact Or.inl hfull
    have hj : m+1 ≤ k+3 := by dsimp [m]; omega
    rcases prune_step hj H P hthin with ⟨L,hL,hlight,hsize⟩ | ⟨o,ho,Q,hQ,hrich,hbad⟩
    · right; refine ⟨L,tag,fun p hp => hwalk _ (hL hp),fun p hp => htag _ (hL hp),?_,?_⟩
      · intro a l ha hl z; exact (hlight a l ha hl z).trans (by dsimp [C]; omega)
      · calc _ ≤ B*P.card := hcnt
             _ ≤ B*(2*L.card) := Nat.mul_le_mul_left _ hsize
             _ = (2*B)*L.card := by ac_rfl
             _ ≤ _ := Nat.mul_le_mul_right _ (by dsimp [C]; omega)
    · left
      let bad := P.filter (fun p => seg o (m+1) p ∈ Q)
      have extBound : bad.card ≤ Q.card*(K*d)^(n-(m+1)) := extend_bound G (Nat.mul_pos hK hd') (fun v => (hg v).2) (P := bad) (fun p hp => hwalk _ (mem_filter.mp hp).1) ho Q (fun p hp => (mem_filter.mp hp).2)
      have hc : Fintype.card V*d^(m+1) ≤ b*Q.card := Nat.le_of_mul_le_mul_right (c := d^(n-(m+1))) (calc
        _ = Fintype.card V * d^n := by rw [mul_assoc,← pow_add,Nat.add_sub_of_le hj]
        _ ≤ B*P.card := hcnt
        _ ≤ B*((2*(n+1))*(Q.card*(K*d)^(n-(m+1)))) := Nat.mul_le_mul_left _ (hbad.trans (Nat.mul_le_mul_left _ extBound))
        _ = _ := by dsimp only [b]; rw [mul_pow]; ac_rfl) (pow_pos hd' _)
      apply hforces G c d (by dsimp [C] at hd; omega) hn (fun v => (hg v).2) Q _ _ (thin_mono hQ (thin_seg hthin ho)) hc hrich
      · intro q hq; obtain ⟨p,hp,rfl⟩ := mem_image.mp (hQ hq)
        exact walk_seg (hwalk _ hp) ho
      · intro q hq; obtain ⟨p,hp,rfl⟩ := mem_image.mp (hQ hq)
        intro i j he
        change pt p (o+i) = pt p (o+j) at he
        rw [pt_eq _ (by omega),pt_eq _ (show o+j.val ≤ k+3 by omega)] at he
        have eq := congrArg Fin.val ((htag p hp : ∀ i, tag (p i) = i) _ |>.symm.trans ((congrArg tag he).trans (htag p hp _)))
        apply Fin.ext; dsimp at eq; omega
end
end ET.LinkProof
