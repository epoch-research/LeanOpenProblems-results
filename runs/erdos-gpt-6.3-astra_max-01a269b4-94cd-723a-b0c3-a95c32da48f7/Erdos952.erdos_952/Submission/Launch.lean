import Submission.Bridge
import Submission.ChooseBand
/-! Start with the point test at zero. Within the selected band its score is
zero. Grow the window while maintaining a small score and enough mass for
the descent. -/
noncomputable section
namespace Moat.Start
open Finset
open scoped BigOperators
variable {K l j h k r a b : ℕ} {z : Path} {D : Pref} {P I : Finset SP}

private theorem start_short (sc : Scale K j h) (hI : Band j I) (hi : I.Nonempty)
    (w : Walk K (2^l) z) (av : Avoid (2^(j+1)) (2^l) z)
    (hb : ∑ i ∈ I, budget l (predict l z clear D) i ≤ E (-60) * (I.card / E j))
    (hk : 2*k+2*h+2 ≤ j) (hl : k ≤ l) :
    Real.sqrt (R I l k z (dot j) (predict l z clear D) clear) ≤ E (-21) := by
  let g := predict l z clear D
  have hg : Good l g := predict_good _ _ _ _
  have hx (u : ℕ) (hu : u ≤ k) :
      Real.sqrt (R I l u z (dot j) g clear) + E (-21)*((7:ℝ)/8)^u ≤ E (-21) := by
    induction u with
    | zero =>
      dsimp only [g]
      rw [predict_score, dot_score hI av, Real.sqrt_zero, zero_add, pow_zero, mul_one]
    | succ u ih =>
      have hu' : u < l := by omega
      have hx := sqrt_compare hi (Nat.le_succ u) hu' hg z (dot j) clear
        (fun i hi _ ht x ↦ dot_small sc w (hI i hi).1 hu'.le (by omega) ht x)
        (by positivity) (short_cost hi hb hu')
      rw [pow_succ]
      have he : E (-24) = E (-21)/8 := by norm_num [E]
      rw [he] at hx
      linarith only [hx,ih (by omega)]
  exact le_trans (le_add_of_nonneg_right (by positivity)) (hx k le_rfl)

private theorem start_long (sc : Ready K j h) (hI : Band j I) (hn : E ((j:ℤ)-h) ≤ (I.card:ℝ))
    (w : Walk K (2^l) z) (av : Avoid (2^(j+1)) (2^l) z) (hc : Chain D P) (hs : I ⊆ P)
    (hb : ∑ i ∈ I, budget l (predict l z clear D) i ≤ E (-60) * (I.card / E j))
    (ha : a = height h (501*j/1000)) (hl : 2^j ≤ l) :
    ∃ M : Mask, sparse I l M (E (-100*(h:ℤ))) ∧ regular I l M (2^a) ∧
      R I l (2^a) z (dot j) (predict l z clear D) M ≤ E (-32) := by
  let r := 490*j/1000
  let k := 495*j/1000
  let y := 480*j/1000
  have hr : r = 490*j/1000 := rfl
  have hk : k = 495*j/1000 := rfl
  have hy : y = 480*j/1000 := rfl
  have hj := sc.room
  have hh := sc.hbig
  have h1 : r < a ∧ 1000*a ≤ 510*j := by unfold height at ha; split at ha <;> omega
  have h2 : 2^a ≤ l := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega)).trans hl
  have h3 : 2^r ≤ (2:ℕ)^a := Nat.pow_le_pow_right (by decide) h1.1.le
  have h4 : k ≤ 2^r := (show k ≤ j by omega).trans (sc.jle.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have h5 : 2*k+2*h+2 ≤ j := by omega
  have h6 := h3.trans h2
  have h7 := h4.trans h6
  have hi := card_nonempty hn
  let g := predict l z clear D
  have hg : Good l g := predict_good _ _ _ _
  -- First jump, using only the spacing of repeats.
  have hshort := start_short sc.toScale hI hi w av hb h5 h7
  have c1 : E ((j:ℤ)+1-k) * (𝔼 i ∈ I, cost l (2^r) g i) ≤ E (-21)^2 := by
    refine (mul_le_mul_of_nonneg_left (long_cost sc.toScale w hc hs hn (by omega) h6) (E_nonneg _)).trans ?_
    rw [E_mul, E_pow, E_le]; omega
  have hfirst := sqrt_compare hi h4 h6 hg z (dot j) clear
    (fun i hi _ ht x ↦ dot_small sc.toScale w (hI i hi).1 h7 h5 ht x) (E_nonneg _) c1
  -- Second jump, masking the high peaks on the intermediate blocks.
  obtain ⟨M,hM,hm,hx⟩ := bridge sc hI hn w hr hy h1.2 h1.1 h6
  have c2 : E y * (𝔼 i ∈ I, cost l (2^a) g i) ≤ E (-21)^2 := by
    refine (mul_le_mul_of_nonneg_left (long_cost sc.toScale w hc hs hn (by omega) h2) (E_nonneg _)).trans ?_
    rw [E_mul, E_pow, E_le]; omega
  have hsecond := sqrt_compare hi h3 h2 hg z (dot j) M hx (E_nonneg _) c2
  have hmask := Real.sqrt_le_sqrt (R_mask I hg z (dot j) M (2^r))
  have hfinal : Real.sqrt (R I l (2^a) z (dot j) g M) ≤ E (-16) := by
    have he : E (-21) + E (-21) + E (-21) ≤ E (-16) := by norm_num [E]
    change Real.sqrt (R I l k z (dot j) g clear) ≤ _ at hshort
    linarith only [hshort,hfirst,hmask,hsecond,he]
  refine ⟨M,hM,hm,(Real.sqrt_le_iff.mp hfinal).2.trans ?_⟩
  rw [E_pow,E_le]; norm_num

/-- After cropping, enough mass remains on the selected band to contradict
the lower bound at reduced height. -/
theorem no_band (sc : Ready K j h) (hI : Band j I) (hn : E ((j:ℤ)-h) ≤ (I.card:ℝ))
    (w : Walk K (2^l) z) (av : Avoid (2^(j+1)) (2^l) z) (hc : Chain D P) (hs : I ⊆ P)
    (hl : 2^j ≤ l) (hlit : (1:ℝ)/4000 ≤ 𝔼 i ∈ I, light (501*j/1000) l z D i)
    (hb : ∑ i ∈ I, budget l (predict l z clear D) i ≤ E (-60) * (I.card / E j)) : False := by
  let b := 501*j/1000
  let a := height h b
  have hh := sc.hbig
  have hj := sc.room
  have hi := card_nonempty hn
  have ha : a = height h (501*j/1000) := rfl
  have hu : 2^a ≤ l := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (by unfold height at ha; split at ha <;> omega)).trans hl
  obtain ⟨M,hM,hm,hR⟩ := start_long sc hI hn w av hc hs hb ha hl
  have hw : (𝔼 i ∈ I, 𝔼 t ∈ times l, waste b (dot j i) (predict l z clear D i t)) ≤ 1-1/4000 := by
    refine le_trans ?_ (sub_le_sub le_rfl hlit)
    unfold light
    simp only [expect_sub_distrib,expect_const hi,expect_const (times_ne _),sub_sub_cancel]
    exact expect_le_expect fun i _ ↦ expect_le_expect fun t ht ↦
      waste_heavy b (dot j i) (predict_good l z clear D i t ht).1
  have av' : Avoid (2^j) (2^l) z := fun i h ↦ av i (h.trans (Nat.pow_le_pow_right (by decide) (by omega)))
  have hbc : 1000*b ≤ 502*j := by dsimp [b]; omega
  have he := recenter hi hu w av' (dot j) (clear_sparse _ _ le_rfl) hM hm hw (lower_bound sc hI hn hbc ha)
  rw [dot_mass hI hi] at he
  have hsmall : E (-10*(h:ℤ)) ≤ E (-32) := order_E (by omega)
  have hsmall' : E (-32) < (1:ℝ)/10000 := by norm_num [E]
  linarith only [he,hR,hsmall,hsmall']
end Moat.Start
