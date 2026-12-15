import Submission.High
import Submission.InvData
import Submission.CombineMasks
/-! From high incidence to masks of the high peaks on all shorter windows. -/
noncomputable section
namespace Moat
open Finset
open scoped BigOperators
variable {K j h d b r l u a : ℕ} {I : Finset SP} {z : Path} {g : Pred} {M : Mask}

theorem R_mask (I : Finset SP) (hg : Good l g) (z : Path) (f : Tests b) (M : Mask) (u : ℕ) :
    R I l u z f g M ≤ R I l u z f g clear := by
  refine expect_le_expect fun i _ ↦ expect_le_expect fun t ht ↦ expect_le_expect fun s _ ↦ ?_
  simp only [clear, Bool.false_eq_true, ↓reduceIte]
  split
  · exact mix_nn (hg i t ht).1 _ _
  · exact le_rfl

theorem mask_peak {i : SP} {t : ℕ} {f : Tests b} {T : ℝ} (hT : 0 ≤ T)
    (he : ∀ s ∈ blk u t, T < peak u z f i s → M i s = true) (x : F i) :
    (𝔼 s ∈ blk u t, if M i s then 0 else f i (x + pos z i s)) ≤ T := by
  rcases le_or_gt (peak u z f i t) T with h|h
  · refine le_trans ?_ ((peak_ge _ _ _ _ _ x).trans h)
    refine expect_le_expect fun s _ ↦ ?_
    split
    · exact (f i).lo _
    · exact le_rfl
  · refine expect_le (blk_ne ..) fun s hs ↦ ?_
    rw [if_pos (he s hs (by unfold peak; rw [blk_eq hs]; exact h))]; exact hT

private theorem peak_count (p : Inv.Params K j h b d) (hd : 10^32*h ≤ d)
    (hI : Band j I) (hn : E ((j:ℤ)-h) ≤ (I.card:ℝ))
    (w : Walk K (2^l) z) (f : Tests b) (ha : a ≤ b) (hl : 2^a ≤ l) (hu : u < a)
    {t : ℕ} (ht : t ∈ times l) :
    ((I.filter fun i ↦ E ((b:ℤ)+1000*d-u) < peak (2^u) z f i t).card:ℝ) ≤
      I.card * E ((u:ℤ)-a-200*h) := by
  have hh := p.hbig
  have hj := p.bj
  let y := b+1000*d-u
  let v := y-201*d
  let J := I.filter fun i ↦ E ((b:ℤ)+1000*d-u) < peak (2^u) z f i t
  by_contra hnot
  have hJ : E ((j:ℤ)-v) ≤ (J.card:ℝ) := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right hn (E_nonneg _)).trans (lt_of_not_ge hnot).le)
    rw [E_mul,E_le]; dsimp [v,y]; omega
  have hlu := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hu.le).trans hl
  obtain ⟨z',hw,f',hs⟩ := realize_peak ht hlu w J f
  have hs' : E y ≤ score J (2^u) z' f' clear := by
    rw [hs]
    refine le_expect (card_nonempty hJ) fun i hi ↦ ?_
    exact le_trans (order_E (by dsimp [y]; omega)) (mem_filter.mp hi).2.le
  have bad := high_incidence p.toScale hd p.dhi (by omega) (by dsimp [y]; omega)
    (hI.sub (filter_subset ..)) hJ hw f' hs'
  dsimp [v,y] at bad; omega

theorem mask_peaks (p : Inv.Params K j h b d) (hd : 10^32*h ≤ d)
    (hI : Band j I) (hn : E ((j:ℤ)-h) ≤ (I.card:ℝ))
    (w : Walk K (2^l) z) (f : Tests b) (ha : a ≤ b) (hl : 2^a ≤ l) :
    ∃ M : Mask, sparse I l M (E (-100*(h:ℤ))) ∧ regular I l M (2^a) ∧
      ∀ u < a, ∀ i ∈ I, ∀ t ∈ times l, ∀ x : F i,
       (𝔼 s ∈ blk (2^u) t, if M i s then 0 else f i (x + pos z i s)) ≤ E ((b:ℤ)+1000*d-u) := by
  let U (u t : ℕ) := I.filter fun i ↦ E ((b:ℤ)+1000*d-u) < peak (2^u) z f i t
  have hp (u) (_ : u < a) (t s) (hs : s ∈ blk (2^u) t) : U u s = U u t := by
    unfold U peak; rw [blk_eq hs]
  have hj := p.bj
  obtain ⟨M,hM,hm,hU⟩ := combine_masks p.hbig ((show a ≤ j by omega).trans p.jle) U hp
    (fun u hu _ ht ↦ peak_count p hd hI hn w f ha hl hu ht)
  refine ⟨M,hM,hm,fun u hu i hi t _ ↦ mask_peak (E_nonneg _) ?_⟩
  exact fun s _ h ↦ hU u hu s i (mem_filter.mpr ⟨hi,h⟩)
end Moat
