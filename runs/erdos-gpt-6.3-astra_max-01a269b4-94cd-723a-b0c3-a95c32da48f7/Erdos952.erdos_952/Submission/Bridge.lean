import Submission.Descent
import Submission.Smooth
/-! Bridging the square-root scale. A very high peak of the point test
forces many visits to a larger list, by taking short subwindows around the
hits. High incidence bounds the number of such exceptional primes. -/
noncomputable section
namespace Moat.Start
open Finset
open scoped BigOperators
variable {K j h l a r y : ℕ} {I : Finset SP} {z : Path}

private theorem bridge_count (sc : Ready K j h) (hI : Band j I)
    (hn : E ((j:ℤ)-h) ≤ (I.card:ℝ)) (w : Walk K (2^l) z)
    (hr : r = 490*j/1000) (hy : y = 480*j/1000) (ha : 1000*a ≤ 510*j)
    (hl : 2^r ≤ l) {t : ℕ} (ht : t ∈ times l) :
    ((I.filter fun i ↦ E y < peak (2^r) z (dot j) i t).card:ℝ) ≤
      I.card * E ((r:ℤ)-a-200*h) := by
  have hh := sc.hbig
  have hj := sc.room
  let J := I.filter fun i ↦ E y < peak (2^r) z (dot j) i t
  let q := 50*j/1000
  let b := 890*j/1000
  let Y := 410*j/1000
  let v := 100*j/1000
  let d := j/1000
  by_contra hnot
  have hJ : E ((j:ℤ)-v) ≤ (J.card:ℝ) := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right hn (E_nonneg _)).trans (lt_of_not_ge hnot).le)
    rw [E_mul,E_le]; dsimp [v]; omega
  have hq : q ≤ 2^r := (show q ≤ r by dsimp [q]; omega).trans Nat.lt_two_pow_self.le
  obtain ⟨f,hf⟩ := smooth (b:=b) sc.toScale (hI.sub (show J ⊆ I from filter_subset ..)) w hl hq
    (by dsimp [q,b]; omega) ht
  have hh' := w.sub (start_le hl ht)
  have hs : E Y ≤ score J (2^r) (fun x ↦ z (start (2^r) t+x)) f clear := by
    refine le_expect (card_nonempty hJ) fun i hi ↦ ?_
    refine le_trans ?_ ((hf i hi).trans_eq (avg_blk_shift (2^r) t (fun s ↦ f i (pos z i s))))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (mem_filter.mp hi).2.le (E_nonneg _))
    rw [E_mul,E_le]; dsimp [Y,b,q]; omega
  have hd : 10^32*h ≤ d := by dsimp [d]; omega
  have hb : b ≤ 10^12*d := by dsimp [b,d]; omega
  have hb' : b ≤ j+1 := by dsimp [b]; omega
  have hu : b+d ≤ r+Y := by dsimp [b,d,Y]; omega
  have bad := high_incidence sc.toScale hd hb hb' hu (hI.sub (filter_subset ..)) hJ hh' f hs
  dsimp [v,d,Y] at bad; omega

theorem bridge (sc : Ready K j h) (hI : Band j I) (hn : E ((j:ℤ)-h) ≤ (I.card:ℝ))
    (w : Walk K (2^l) z) (hr : r = 490*j/1000) (hy : y = 480*j/1000)
    (ha : 1000*a ≤ 510*j) (hra : r < a) (hl : 2^r ≤ l) :
    ∃ M : Mask, sparse I l M (E (-100*(h:ℤ))) ∧ regular I l M (2^a) ∧
      ∀ i ∈ I, ∀ t ∈ times l, ∀ x : F i,
        (𝔼 s ∈ blk (2^r) t, if M i s then 0 else dot j i (x + pos z i s)) ≤ E y := by
  let U (k t : ℕ) := if k = r then I.filter fun i ↦ E y < peak (2^k) z (dot j) i t else ∅
  have hst (k) (_ : k < a) (t s) (hs : s ∈ blk (2^k) t) : U k s = U k t := by
    unfold U peak; rw [blk_eq hs]
  have hU (k) (_ : k < a) (t) (ht : t ∈ times l) :
      ((U k t).card:ℝ) ≤ I.card * E ((k:ℤ)-a-200*h) := by
    by_cases he : k = r
    · subst k; unfold U; rw [if_pos rfl]; exact bridge_count sc hI hn w hr hy ha hl ht
    · unfold U; rw [if_neg he,card_empty,Nat.cast_zero]; positivity
  obtain ⟨M,hs,hm,hU'⟩ := combine_masks sc.hbig ((show a ≤ j by omega).trans sc.jle) U hst hU
  refine ⟨M,hs,hm,fun i hi t _ ↦ mask_peak (E_nonneg _) ?_⟩
  intro s _ he
  exact hU' r hra s i (by unfold U; rw [if_pos rfl]; exact mem_filter.mpr ⟨hi,he⟩)
end Moat.Start
