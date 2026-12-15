import Submission.Selection
import Submission.Peak
import Submission.Truncate

/-!
## High-incidence bound for tests on a family of prime fields

All parameters in this file are dyadic.  The length of the path is `2^(2^r)`.
The test has height at most `2^b`, mean at most one, and average value on the path
at least `2^y`, on at least `2^(j-v)` of the primes. Our scale hypothesis is
`b-y+d ≤ r`: the logarithm of the length is much larger than the reciprocal
of the hit frequency. We prove that `y-v` is small.

The extremal argument uses two improvements: a high tail on a sub-block gives
a new instance by restricting the primes, and otherwise the incidence survives
truncating the conditional predictions to much smaller height.
-/
noncomputable section
namespace Moat
open Finset
open scoped BigOperators
variable {K j h d b l r y v u : ℕ} {I : Finset SP} {z : Path}

theorem score_le (I : Finset SP) (l : ℕ) (z : Path) (f : Tests b) (M : Mask) :
    score I l z f M ≤ E b := by
  rcases I.eq_empty_or_nonempty with he|he
  · simp [he, score]
  refine expect_le he fun i _ ↦ expect_le (times_ne _) fun t _ ↦ ?_
  split
  · exact E_nonneg _
  · exact (f i).hi _

namespace High

/-- Score for the extremal argument (not the mean of a test). -/
def merit (b y v : ℕ) : ℤ := 100000000000000 * ((y:ℤ)-v) + y - b

def eligible (K j d : ℕ) (q : ℤ) : Prop :=
  ∃ (b y v r : ℕ) (I : Finset SP) (z : Path) (f : Tests b),
    b ≤ 1000000000000*d ∧ b ≤ j+1 ∧ y ≤ b ∧
    q = merit b y v ∧ r+y ≤ b+d ∧
    400000000000000000000000000 * ((b:ℤ) + d - r - y) ≤ q ∧
    Band j I ∧ E ((j:ℤ)-v) ≤ (I.card:ℝ) ∧ Walk K (2^(2^r)) z ∧
    E y ≤ score I (2^r) z f clear

theorem make (hb : b ≤ 1000000000000*d) (hb' : b ≤ j+1)
    (hr : 400000000000000000000000000 * ((b:ℤ)+d-r-y) ≤ merit b y v)
    (hq : 0 ≤ merit b y v) (hI : Band j I) (hn : E ((j:ℤ)-v) ≤ (I.card:ℝ))
    (w : Walk K (2^(2^r)) z) (f : Tests b) (he : E y ≤ score I (2^r) z f clear) :
    eligible K j d (merit b y v) := by
  have hy : y ≤ b := by have := E_le.mp (he.trans (score_le ..)); omega
  let r' := min r (b+d-y)
  have hur : 2^r' ≤ (2:ℕ)^r := Nat.pow_le_pow_right (by decide) (min_le_left ..)
  obtain ⟨z',hw,hs⟩ := score_block hur w I f
  refine ⟨b,y,v,r',I,z',f,hb,hb',hy,rfl,?_,?_,hI,hn,hw,he.trans hs⟩ <;> dsimp [r'] <;> omega

/-- Otherwise the restriction giving one of the high bins improves `merit`. -/
theorem tails (sc : Scale K j h) (hd : 100000000000000000000000000000000*h ≤ d)
    (hb : b ≤ 1000000000000*d) (hb' : b ≤ j+1)
    (hr : 400000000000000000000000000 * ((b:ℤ)+d-r-y) ≤ merit b y v)
    (hq : 0 ≤ merit b y v) (hyb : y ≤ b) (hy : v+130*d ≤ y) (hr' : 4*(r+y) ≥ 4*b+3*d)
    (maximal : ∀ q, eligible K j d q → q ≤ merit b y v)
    (hI : Band j I) (hn : E ((j:ℤ)-v) ≤ (I.card:ℝ))
    (w : Walk K (2^(2^r)) z) (f : Tests b) (hu : u ≤ b-y-10*d)
    (t : ℕ) (ht : t ∈ times (2^r)) :
    (𝔼 i ∈ I, if E (↑(r+y-u-100*h:ℕ)) < peak (2^u) z f i t then
      peak (2^u) z f i t else 0) ≤ E ((y:ℤ)-20*h) := by
  have hh0 := sc.hbig
  by_contra hnot
  have hh := lt_of_not_ge hnot
  obtain ⟨y',hl,hy',J,hJ,hn',hhi⟩ := peak_tail sc hb' hn f z t (2^u) (r+y-u-100*h) _ hh
  have hur : 2^u ≤ (2:ℕ)^r := Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨z',hw,f',hs⟩ := realize_peak ht hur w J f
  have hscore : E y' ≤ score J (2^u) z' f' clear := by
    rw [hs]; exact le_expect (card_nonempty hn') hhi
  let v' := v+y'-y+23*h
  have hnv : E ((j:ℤ)-v') ≤ (J.card:ℝ) := le_trans (order_E (by dsimp [v']; omega)) hn'
  have inc : merit b y v + d ≤ merit b y' v' := by
    unfold merit; dsimp [v']; omega
  have adm := make hb hb' (r:=u) (y:=y')
    (show 400000000000000000000000000 * ((b:ℤ)+d-u-y') ≤ merit b y' v' from by omega)
    (by omega) (hI.sub hJ) hnv hw f' hscore
  have := maximal _ adm
  omega

/-- A numerical form of the change of anchor inequality, used at each step. -/
private theorem survive_aux {s t q : ℝ} (hh : 100 ≤ h)
    (_ht : 0 ≤ t) (hq : 0 ≤ q) (hq' : q ≤ E ((y:ℤ)-40*h))
    (hs : s ≤ (1 + E (-6*(h:ℤ))) * t + (1 + (E (-6*(h:ℤ)))⁻¹) * q + E ((y:ℤ)-20*h)) :
    E y ≤ t ∨ s ≤ t + E ((y:ℤ)-4*h) := by
  rcases le_total (E y) t with h | h1
  · exact .inl h
  right
  have h2 : E (-6*(h:ℤ)) * t ≤ E ((y:ℤ)-6*h) := by
    refine le_trans (mul_le_mul_of_nonneg_left h1 (E_nonneg _)) ?_
    rw [E_mul, E_le]; omega
  have h3 : (1+(E (-6*(h:ℤ)))⁻¹) * q ≤ E ((y:ℤ)-20*h) := by
    have hu := E_sum_le (one_le_E (by omega : (0:ℤ) ≤ 6*h))
      (show (E (-6*(h:ℤ)))⁻¹ ≤ E (6*(h:ℤ)) by rw [E_inv, E_le]; omega)
    refine le_trans (mul_le_mul hu hq' hq (E_nonneg _)) ?_
    rw [E_mul, E_le]; omega
  have h4 : E ((y:ℤ)-20*h) + E ((y:ℤ)-20*h) ≤ E ((y:ℤ)-6*h) := by
    rw [E_add, E_le]; omega
  have h5 : E ((y:ℤ)-6*h) + E ((y:ℤ)-6*h) ≤ E ((y:ℤ)-4*h) := by
    rw [E_add, E_le]; omega
  linarith only [hs,h2,h3,h4,h5]

private theorem survive_step {a m s t : ℕ} {D : Pref}
    (sc : Scale K j h) (hI : Band j I) (hh : I.Nonempty)
    (w : Walk K (2^(2^r)) z) (gr : Groups I (2^m) D) (hmi : 2^m ≤ I.card)
    (f : Tests b) (hst : s ≤ t) (ht : t ≤ 2^r) (htu : t ≤ 2^(u+1))
    (ha : a+6*h+(u+1)+40*h ≤ y+m)
    (htail : ∀ t' ∈ times (2^r),
      (𝔼 i ∈ I, if E a < peak s z f i t' then peak s z f i t' else 0) ≤ E ((y:ℤ)-20*h)) :
    let g := predict (2^r) z clear D
    E y ≤ R I (2^r) t z f g clear ∨
      R I (2^r) s z f g clear ≤ R I (2^r) t z f g clear + E ((y:ℤ)-4*h) := by
  intro g
  have hc := cost_bound sc hI w gr hmi (clear_regular _ _ _) ht htu
  have hq : E a * (𝔼 i ∈ I, cost (2^r) t g i) ≤ E ((y:ℤ)-40*h) := by
    refine (mul_le_mul_of_nonneg_left hc (E_nonneg a)).trans ?_
    rw [E_mul, E_le]; omega
  have hq0 : 0 ≤ E a * (𝔼 i ∈ I, cost (2^r) t g i) :=
    mul_nonneg (E_nonneg _) (expect_nonneg fun _ _ ↦ cost_nn ..)
  apply survive_aux sc.hbig (R_nn _ (predict_good _ _ _ _) ..) hq0 hq
  rw [← mul_assoc]
  exact R_compare_upper hh hst ht (predict_good _ _ _ _) z f (T := E a) (E_nonneg _) htail (E_pos _)

private theorem survive {D : Pref} (sc : Scale K j h)
    (hd : 100000000000000000000000000000000*h ≤ d) (hb' : b ≤ j+1)
    (hyb : y ≤ b) (hr' : 4*(r+y) ≥ 4*b+3*d)
    (hI : Band j I) (hh : I.Nonempty)
    (w : Walk K (2^(2^r)) z) (gr : Groups I (2^(r-20*h)) D) (hmi : 2^(r-20*h) ≤ I.card)
    (f : Tests b) (hstart : E y ≤ score I (2^r) z f clear)
    (htail : ∀ u ≤ b-y-10*d, ∀ t ∈ times (2^r),
      (𝔼 i ∈ I, if E (↑(r+y-u-100*h:ℕ)) < peak (2^u) z f i t then
        peak (2^u) z f i t else 0) ≤ E ((y:ℤ)-20*h)) :
    E y ≤ R I (2^r) (2^(b-y-10*d)) z f (predict (2^r) z clear D) clear + E ((y:ℤ)-2*h) := by
  have h0 := sc.hbig
  let g := predict (2^r) z clear D
  let B (u : ℕ) := R I (2^r) (2^u) z f g clear
  have aux (u : ℕ) (hu : u ≤ b-y-10*d) :
      E y ≤ B u + ((u:ℝ)+1)*E ((y:ℤ)-4*h) := by
    induction u with
    | zero =>
      have htail0 (t) (_ : t ∈ times (2^r)) :
          (𝔼 i ∈ I, if E b < peak 0 z f i t then peak 0 z f i t else 0) ≤ E ((y:ℤ)-20*h) := by
        simp [not_lt.mpr (peak_le 0 z f _ t)]
      have hstep := survive_step (y:=y) (u:=0) sc hI hh w gr hmi f
        (s:=0) (t:=1) (by omega) Nat.one_le_two_pow (by decide) (by omega) htail0
      simp only [predict_score] at hstep
      change E y ≤ B 0 ∨ score I (2^r) z f clear ≤ B 0 + _ at hstep
      rcases hstep with hs|hs <;> norm_num <;> linarith only [hs, hstart, E_pos ((y:ℤ)-4*h)]
    | succ u ih =>
      have hstep := survive_step (y:=y) (u:=u) sc hI hh w gr hmi f
        (s:=2^u) (t:=2^(u+1)) (Nat.pow_le_pow_right (by omega) (by omega))
        (Nat.pow_le_pow_right (by omega) (by omega)) le_rfl
        (a:=r+y-u-100*h) (by omega) (htail u (by omega))
      change E y ≤ B (u+1) ∨ B u ≤ B (u+1) + _ at hstep
      rcases hstep with hs|hs
      · exact le_trans hs (le_add_of_nonneg_right (by positivity))
      · push_cast
        linarith only [ih (by omega),hs]
  refine (aux _ le_rfl).trans (add_le_add_right ?_ _)
  have hj := sc.jE
  have h1 : ((↑(b-y-10*d:ℕ):ℝ)+1) ≤ E (h+1) := by
    rw [← E_add]; exact add_le_add (le_trans (Nat.cast_le.mpr (by omega)) hj) (one_le_E (by omega))
  refine le_trans (mul_le_mul_of_nonneg_right h1 (E_nonneg _)) ?_
  rw [E_mul, E_le]; omega

/-- The bounded integer optimization cannot have a large maximum. -/
theorem bound_max (sc : Scale K j h) (hd : 100000000000000000000000000000000*h ≤ d)
    {q : ℤ} (hel : eligible K j d q) (maximal : ∀ x, eligible K j d x → x ≤ q) :
    q < 15000000000000000*(d:ℤ) := by
  rcases hel with ⟨b,y,v,r,I,z,f,hb,hb',hyb,rfl,hrs,hr,hI,hn,w,he⟩
  by_contra hh
  have h0 := sc.hbig
  have hqm : merit b y v = 100000000000000 * ((y:ℤ)-v) + y - b := rfl
  have hq : 0 ≤ merit b y v := by omega
  have hy : v+130*d ≤ y := by omega
  have hr' : 4*(r+y) ≥ 4*b+3*d := by omega
  have hr0 : r ≤ j := by omega
  have hr1 : 2*(r-2) ≥ d := by omega
  have h1 := card_nonempty hn
  have h2 (u : ℕ) := tails (u:=u) sc hd hb hb' hr hq hyb hy hr' maximal hI hn w f
  have hmi : 2^(r-20*h) ≤ I.card := by
    have hx : (↑(2^(r-20*h):ℕ):ℝ) ≤ E ((j:ℤ)-v) := by
      rw [E_natCast,E_le]; omega
    exact_mod_cast hx.trans hn
  have hsmall : 20*d ≤ 2^(r-2) := by
    have h3 : 20*d ≤ 2^6 * 2^(r-2-6) := by
      have := Nat.lt_two_pow_self (n:=r-2-6); omega
    rw [← pow_add, show 6+(r-2-6)=r-2 by omega] at h3
    exact h3
  obtain ⟨D,gr,hD⟩ := choose_heavy (m:=r-20*h) (c:=b-30*d) sc hI hn clear w (by omega)
    hsmall (by omega)
  have hs := survive sc hd hb' hyb hr' hI h1 w gr hmi f he h2
  let a := b-y-10*d
  have har : 2^a ≤ (2:ℕ)^r := Nat.pow_le_pow_right (by decide) (by dsimp [a]; omega)
  obtain ⟨z',w',f',hV⟩ := truncate_R har w h1 (predict_good _ _ _ _) f (E_nonneg _)
    (h2 a le_rfl) hD
  have hsmall' : E (↑(r+y-a-100*h:ℕ)) * E (2-↑(20*d:ℕ)) ≤ E ((y:ℤ)-2*h) := by
    rw [E_mul,E_le]; dsimp [a]; omega
  have hsmall2 : E ((y:ℤ)-20*h) ≤ E ((y:ℤ)-2*h) := by rw [E_le]; omega
  have hsmall3 : E ((y:ℤ)-2*h) + E ((y:ℤ)-2*h) + E ((y:ℤ)-2*h) + E (↑(y-2:ℕ)) ≤ E y := by
    have hee : E ((y:ℤ)-2*h) ≤ E (↑(y-2:ℕ)) := by rw [E_le]; omega
    refine le_trans (add_le_add (add_le_add (add_le_add hee hee) hee) (le_refl _)) ?_
    rw [add_assoc (E (↑(y-2:ℕ)) + _), E_add, E_add, E_le]; omega
  have hv' : E (↑(y-2:ℕ)) ≤ score I (2^a) z' f' clear := by
    change _ ≤ R I (2^r) (2^a) z f _ _ + _ at hs
    linarith only [hs,hV,hsmall',hsmall2,hsmall3]
  have hnew : merit b y v < merit (b-30*d) (y-2) v := by unfold merit; omega
  have adm := make (d:=d) (b:=b-30*d) (r:=a) (y:=y-2) (v:=v)
    (by omega) (by omega) (by dsimp [a]; omega) (by omega) hI hn w' f' hv'
  exact (not_le_of_gt hnew) (maximal _ adm)

end High

open High in
theorem high_incidence (sc : Scale K j h) (hd : 100000000000000000000000000000000*h ≤ d)
    (hb : b ≤ 1000000000000*d) (hb' : b ≤ j+1)
    (hr : b+d ≤ r+y) (hI : Band j I) (hn : E ((j:ℤ)-v) ≤ (I.card:ℝ))
    (w : Walk K (2^(2^r)) z) (f : Tests b) (he : E y ≤ score I (2^r) z f clear) :
    y ≤ v+200*d := by
  by_contra hh
  have h0 := sc.hbig
  have hq : 15000000000000000*(d:ℤ) ≤ merit b y v := by unfold merit; omega
  have adm := make hb hb' (y:=y) (r:=r) (by omega) (by omega) hI hn w f he
  have upper : ∃ B, ∀ q, eligible K j d q → q ≤ B := by
    refine ⟨100000000000000000000000000*(d:ℤ), fun q hq ↦ ?_⟩
    obtain ⟨b',y',v',_,_,_,_,hb,_,hy,rfl,_⟩ := hq
    unfold merit; omega
  obtain ⟨m,hm,hmax⟩ := Int.exists_greatest_of_bdd upper ⟨_,adm⟩
  exact (not_lt_of_ge (hq.trans (hmax _ adm))) (bound_max sc hd hm hmax)

end Moat
