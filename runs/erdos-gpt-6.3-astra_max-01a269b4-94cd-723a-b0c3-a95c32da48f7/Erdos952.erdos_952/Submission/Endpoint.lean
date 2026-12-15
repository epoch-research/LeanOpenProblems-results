import Submission.Estimate
import Submission.Variance
import Submission.PairBound
import Submission.Selection
/-! The end of the descent: at small height use just one change of anchor,
to a window with as many sites as the size of a prime field. -/
noncomputable section
namespace Moat
open Finset
open scoped BigOperators
variable {K j h l r b c e : ℕ} {z : Path} {I : Finset SP} {M : Mask} {D : Pref}

private theorem final_correlation (hi : I.Nonempty)
    (hs : sparse I l M (E (-100*(h:ℤ)))) (f : Tests b) (z : Path)
    (hd : (𝔼 i ∈ I, 𝔼 t ∈ times l, heavy c (predict l z M D i t)) ≤ E (2-100*(h:ℤ)))
    (hv : ∀ t ∈ times l, (𝔼 i ∈ I, dvar (blk j t) z i) ≤ E (-10^47*(h:ℤ))) (e : ℕ) :
    mass I f ≤ R I l j z f (predict l z M D) clear + E (2-100*(h:ℤ)) + E (-(e:ℤ)) +
      E (2*(b:ℤ)+2*c+3*e) * E (-10^47*(h:ℤ)) + E (-100*(h:ℤ)) := by
  let g := predict l z M D
  have hg : Good l g := predict_good _ _ _ _
  refine (predict_mass hi hs D z f).trans (add_le_add ?_ le_rfl)
  calc
    _ ≤ 𝔼 i ∈ I, 𝔼 t ∈ times l, ((𝔼 s ∈ blk j t, mix (g i t) (f i) (pos z i s)) +
        heavy c (g i t) + E (-(e:ℤ)) + E (2*(b:ℤ)+2*c+3*e) * dvar (blk j t) z i) := by
      refine expect_le_expect fun i _ ↦ expect_le_expect fun t ht ↦ ?_
      exact pair_lower (f i) (g i t) (hg i t ht).1 (hg i t ht).2 z (blk_ne ..) c e
    _ ≤ _ := by
      simp only [expect_add_distrib, ← mul_expect, expect_const (times_ne _), expect_const hi,
        R, clear, Bool.false_eq_true, ↓reduceIte]
      refine add_le_add (add_le_add (add_le_add le_rfl hd) le_rfl)
        (mul_le_mul_of_nonneg_left ?_ (E_nonneg _))
      rw [expect_comm]
      exact expect_le (times_ne _) hv

theorem endpoint (sc : Ready K j h) (hI : Band j I) (hn : E ((j:ℤ)-h) ≤ (I.card:ℝ))
    (hb : b ≤ 10^45*h) (hr : r = b+500*h)
    (w : Walk K (2^(2^r)) z) (av : Avoid (2^j) (2^(2^r)) z)
    (hs : sparse I (2^r) M (E (-100*(h:ℤ)))) (hm : regular I (2^r) M (2^(b+200*h)))
    (f : Tests b) : mass I f ≤ score I (2^r) z f M + E (-20*(h:ℤ)) := by
  have hh := sc.hbig
  have hi := card_nonempty hn
  rcases le_total 1 (score I (2^r) z f M) with h1|h1
  · exact ((mass_le hi f).trans h1).trans (le_add_of_nonneg_right (E_nonneg _))
  have hj : j ≤ 2^r := sc.jle.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hsml : 100*h ≤ 2^(r-2) := by have h' := Nat.lt_two_pow_self (n:=r-2); omega
  obtain ⟨D,gr,hd⟩ := choose_heavy (m:=b+200*h) (c:=b+1000*h) sc.toScale hI hn M w
    (by omega) hsml (by omega)
  have hmi : 2^(b+200*h) ≤ I.card := by
    have : (↑(2^(b+200*h):ℕ):ℝ) ≤ E ((j:ℤ)-h) := by rw [E_natCast,E_le]; have := sc.room; omega
    exact_mod_cast this.trans hn
  let g := predict (2^r) z M D
  have hg : Good (2^r) g := predict_good _ _ _ _
  have hc := cost_bound sc.toScale hI w gr hmi hm hj sc.jle
  have hδ : E b * (𝔼 i ∈ I, cost (2^r) j g i) ≤ E (-40*(h:ℤ))^2 := by
    refine (mul_le_mul_of_nonneg_left hc (E_nonneg _)).trans ?_
    rw [E_pow, E_mul, E_le]; omega
  have hu := sqrt_compare hi (Nat.zero_le j) hj hg z f clear (fun i _ _ _ _ ↦ by
    simp only [blk_zero, expect_singleton, clear, Bool.false_eq_true, ↓reduceIte]; exact (f i).hi _)
    (E_nonneg _) hδ
  have hp : R I (2^r) 0 z f g clear = score I (2^r) z f M := predict_score ..
  rw [hp] at hu
  have hu' := sqrt_estimate (score_nn ..) h1 (E_nonneg _) (E_le_one (by omega)) hu
  have hl := final_correlation hi hs f z (D:=D) (c:=b+1000*h) (by simpa using hd)
    (sc.variance_bound hI hn w av hj) (50*h)
  have h2 : E (2-100*(h:ℤ)) ≤ E (-40*(h:ℤ)) := by rw [E_le]; omega
  have h3 : E (-↑(50*h:ℕ):ℤ) ≤ E (-40*(h:ℤ)) := by rw [E_le]; omega
  have h4 : E (2*(b:ℤ)+2*↑(b+1000*h:ℕ)+3*↑(50*h:ℕ))*E (-10^47*(h:ℤ)) ≤ E (-40*(h:ℤ)) := by
    rw [E_mul,E_le]; omega
  have h5 : E (-100*(h:ℤ)) ≤ E (-40*(h:ℤ)) := by rw [E_le]; omega
  have h6 : 8 * E (-40*(h:ℤ)) ≤ E (-20*(h:ℤ)) := by
    rw [show (8:ℝ) = E 3 by norm_num [E], E_mul,E_le]; omega
  dsimp only [g] at hu'
  linarith only [hu',hl,h2,h3,h4,h5,h6]
end Moat
