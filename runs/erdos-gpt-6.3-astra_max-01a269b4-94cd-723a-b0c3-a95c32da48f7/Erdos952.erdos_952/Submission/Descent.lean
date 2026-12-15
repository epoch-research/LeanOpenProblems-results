import Submission.Exceptional
import Submission.Recenter
import Submission.Inverse
import Submission.Endpoint
/-! Descent in test height. The input mask is part of the observations in the
new predictions. The new mask is only used on the other (evaluation) index. -/
noncomputable section
namespace Moat
open Finset
open scoped BigOperators
variable {K j h b d a l r u : ℕ} {z : Path} {I : Finset SP} {M N : Mask} {D : Pref}

private theorem drift (p : Inv.Params K j h b d)
    (hI : Band j I) (hn : E ((j:ℤ)-h) ≤ (I.card:ℝ)) (w : Walk K (2^l) z)
    (hm : regular I l M (2^(b+2000*d))) (gr : Groups I (2^(b+2000*d)) D)
    (f : Tests b) (ha : a ≤ b) (hl : 2^a ≤ l)
    (hx : ∀ u < a, ∀ i ∈ I, ∀ t ∈ times l, ∀ x : F i,
       (𝔼 s ∈ blk (2^u) t, if N i s then 0 else f i (x + pos z i s)) ≤ E ((b:ℤ)+1000*d-u))
    (h1 : score I l z f M ≤ 1) :
    R I l (2^a) z f (predict l z M D) N ≤ score I l z f M + 4 * E (-40*(h:ℤ)) := by
  have hh := p.hbig
  have hj := p.bj
  have hd := p.dh
  have hd' := p.dlo
  have hi := card_nonempty hn
  have hmi : 2^(b+2000*d) ≤ I.card := by
    have : (↑(2^(b+2000*d):ℕ):ℝ) ≤ E ((j:ℤ)-h) := by rw [E_natCast,E_le]; omega
    exact_mod_cast this.trans hn
  let g := predict l z M D
  have hg : Good l g := predict_good _ _ _ _
  have hc {u v : ℕ} (hv : v ≤ l) (hv' : v ≤ 2^(u+1)) :
      E ((b:ℤ)+1000*d-u) * (𝔼 i ∈ I, cost l v g i) ≤ E (-50*(h:ℤ))^2 := by
    refine (mul_le_mul_of_nonneg_left (cost_bound p.toScale hI w gr hmi hm hv hv') (E_nonneg _)).trans ?_
    rw [E_mul, E_pow,E_le]; omega
  have ht : Real.sqrt (R I l 0 z f g N) ≤ Real.sqrt (score I l z f M) := by
    apply Real.sqrt_le_sqrt
    exact (R_mask I hg z f N _).trans_eq (predict_score ..)
  have he (u : ℕ) (hu : u ≤ a) : Real.sqrt (R I l (2^u) z f g N) ≤
      Real.sqrt (score I l z f M) + ((u:ℝ)+1)*E (-50*(h:ℤ)) := by
    have hv := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hu).trans hl
    induction u with
    | zero =>
      have hx0 (i) (_ : i ∈ I) (t) (_ : t ∈ times l) (x : F i) :
          (𝔼 s ∈ blk 0 t, if N i s then 0 else f i (x + pos z i s)) ≤ E ((b:ℤ)+1000*d-↑(0:ℕ)) := by
        rw [blk_zero, expect_singleton]
        split
        · exact E_nonneg _
        · exact ((f i).hi _).trans (order_E (by omega))
      have hsq := sqrt_compare hi (Nat.zero_le (2^0)) hv hg z f N hx0 (E_nonneg _) (hc hv (by decide))
      simpa only [Nat.cast_zero, zero_add, one_mul] using hsq.trans (add_le_add ht le_rfl)
    | succ u ih =>
      have hv' : 2^u ≤ (2:ℕ)^(u+1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hsq := sqrt_compare hi hv' hv hg z f N (hx u hu) (E_nonneg _) (hc hv le_rfl)
      rw [Nat.cast_succ]
      linarith only [hsq,ih (by omega) (hv'.trans hv)]
  have hsize : (a:ℝ)+1 ≤ E ((h:ℤ)+1) :=
    E_sum_le ((Nat.cast_le.mpr (show a ≤ j by omega)).trans p.jE) (one_le_E (by omega))
  refine sqrt_estimate (score_nn ..) h1 (E_nonneg _) (E_le_one (by omega)) ((he a le_rfl).trans ?_)
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right hsize (E_nonneg _)).trans (by rw [E_mul, E_le]; omega))

/-- Dropping the height to b−10000d only costs a tiny additive error. -/
private theorem descend (p : Inv.Params K j h b d) (hd : 10^32*h ≤ d) (hr : r = b+5000*d)
    (hI : Band j I) (hn : E ((j:ℤ)-h) ≤ (I.card:ℝ)) (ha : a ≤ b)
    (w : Walk K (2^(2^r)) z) (av : Avoid (2^j) (2^(2^r)) z)
    (hs : sparse I (2^r) M (E (-100*(h:ℤ)))) (hm : regular I (2^r) M (2^r))
    (f : Tests b) {B : ℝ} (hB : 0 ≤ B)
    (bound : ∀ (z' : Path) (N' : Mask), Walk K (2^(2^a)) z' → Avoid (2^j) (2^(2^a)) z' →
      sparse I (2^a) N' (E (-100*(h:ℤ))) → regular I (2^a) N' (2^a) →
      ∀ f' : Tests (b-10000*d), mass I f' ≤ score I (2^a) z' f' N' + B) :
    mass I f ≤ score I (2^r) z f M + B + E (-20*(h:ℤ)) := by
  have hh := p.hbig
  have hi := card_nonempty hn
  rcases le_total 1 (score I (2^r) z f M) with h1|h1
  · exact (((mass_le hi f).trans h1).trans (le_add_of_nonneg_right hB)).trans
      (le_add_of_nonneg_right (E_nonneg _))
  have hl : 2^a ≤ (2:ℕ)^r := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨N,hN,hmN,hx⟩ := mask_peaks p hd hI hn w f ha hl
  obtain ⟨D,gr,hw⟩ := choose_waste p hr w hI hn f M
  have hm' : regular I (2^r) M (2^(b+2000*d)) :=
    regular_mono hm (Nat.pow_le_pow_right (by decide) (by omega))
  have hu := drift p hI hn w hm' gr f ha hl hx h1
  have he := recenter hi hl w av f hs hN hmN hw bound
  have h2 : E (2-(d:ℤ)) ≤ E (-40*(h:ℤ)) := order_E (by omega)
  have h3 : E (-100*(h:ℤ)) ≤ E (-40*(h:ℤ)) := order_E (by omega)
  have h4 : 8 * E (-40*(h:ℤ)) ≤ E (-20*(h:ℤ)) := by
    rw [show (8:ℝ) = E 3 by norm_num [E], E_mul,E_le]; omega
  linarith only [hu,he,h2,h3,h4,E_pos (-40*(h:ℤ))]

/-- The two logarithms of the required path length, as a function of the
logarithm of the height bound on tests. -/
def height (h b : ℕ) :=
  if b ≤ 10^45*h then b+500*h else b+5000*((b+999999999999)/1000000000000)

private theorem iteration (sc : Ready K j h) (hI : Band j I) (hn : E ((j:ℤ)-h) ≤ (I.card:ℝ))
    (b : ℕ) (hb : 1000*b ≤ 502*j) (z : Path) (M : Mask)
    (w : Walk K (2^(2^(height h b))) z) (av : Avoid (2^j) (2^(2^(height h b))) z)
    (hs : sparse I (2^(height h b)) M (E (-100*(h:ℤ))))
    (hm : regular I (2^(height h b)) M (2^(height h b))) (f : Tests b) :
    mass I f ≤ score I (2^(height h b)) z f M + ((b:ℝ)+1)*E (-20*(h:ℤ)) := by
  induction b using Nat.strong_induction_on generalizing z M with
  | h b ih =>
    have hh := sc.hbig
    by_cases ht : b ≤ 10^45*h
    · have hr : height h b = b+500*h := if_pos ht
      have hl : 2^(b+200*h) ≤ (2:ℕ)^(height h b) := Nat.pow_le_pow_right (by decide) (by omega)
      refine (endpoint sc hI hn ht hr w av hs (regular_mono hm hl) f).trans ?_
      exact add_le_add le_rfl (le_mul_of_one_le_left (E_nonneg _) (by simp))
    let d := (b+999999999999)/1000000000000
    have hr : height h b = b+5000*d := if_neg ht
    have hd : 10^32*h ≤ d := by dsimp [d]; omega
    have p : Inv.Params K j h b d := ⟨sc.toScale,by omega,by dsimp [d]; omega,by dsimp [d]; omega,hb⟩
    let c := b-10000*d
    have hc : c < b := by dsimp [c]; omega
    have ha : height h c ≤ b := by unfold height; dsimp [c,d]; split <;> omega
    have hsmall := ih c hc (by omega)
    refine (descend p hd hr hI hn ha w av hs hm f (by positivity) hsmall).trans ?_
    have hl : (c:ℝ)+1 ≤ b := by exact_mod_cast hc
    linarith only [mul_le_mul_of_nonneg_right hl (E_nonneg (-20*(h:ℤ)))]

/-- Test averages cannot fall appreciably below their ambient mass, even after masking. -/
theorem lower_bound (sc : Ready K j h) (hI : Band j I) (hn : E ((j:ℤ)-h) ≤ (I.card:ℝ))
    (hb : 1000*b ≤ 502*j) (hr : r = height h b) (z : Path) (M : Mask)
    (w : Walk K (2^(2^r)) z) (av : Avoid (2^j) (2^(2^r)) z)
    (hs : sparse I (2^r) M (E (-100*(h:ℤ)))) (hm : regular I (2^r) M (2^r)) (f : Tests b) :
    mass I f ≤ score I (2^r) z f M + E (-10*(h:ℤ)) := by
  subst r
  have hh := sc.hbig
  refine (iteration sc hI hn b hb z M w av hs hm f).trans (add_le_add le_rfl ?_)
  have hsize : (b:ℝ)+1 ≤ E ((h:ℤ)+1) :=
    E_sum_le ((Nat.cast_le.mpr (show b ≤ j by omega)).trans sc.jE) (one_le_E (by omega))
  refine (mul_le_mul_of_nonneg_right hsize (E_nonneg _)).trans ?_
  rw [E_mul,E_le]; omega
end Moat
