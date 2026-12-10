import Submission.Proof66.Work66.WordData
import Submission.Proof66.Work66.AuxCore
import Submission.Proof66.Work66.Factory
import Submission.Proof66.Work66.PrimeWindow

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace E66.Slot
open Filter Erdos66Aux

/-- Word-slot factory. One shift works for all words, all spacers, and all
color-budget parameters. Physical size is on the given logarithmic scale. -/
theorem eventually_word_slots (h : ℕ) :
    ∃ T : ℕ, 0 < T ∧ ∀ (b : Fin (2^(h+2)) → Bool) (S D r : ℕ),
     1 < S → 0 < D → D ≤ r^2 → ∀ᶠ t : ℝ in atTop,
      ∃ l : E66.Slot, ForWord b T S D r l ∧ t ≤ Real.log l.size ∧ Real.log l.size ≤ 2*t := by
  let J := 2^(h+2)
  obtain ⟨T,m,η,q,hT,hm,hη,_,_,_,hq,hs⟩ := exists_sign_progression_aux_prime J 1 (by decide)
  refine ⟨T, hT, fun b S D r hS hD hDr => ?_⟩
  let s : Fin J → ℤ := fun i => if b i then 1 else -1
  obtain ⟨a,ha,hclass⟩ := hs s (fun i => by dsimp [s]; split_ifs <;> simp)
  have hqd (i : Fin J) : q i ∣ T+i.val := ((hq i).2.2.2.2.2.1 i).mpr rfl
  have hq2 (i : Fin J) : ¬q i^2 ∣ T+i.val := by
    intro hbad
    have hf := ((hq i).2.1.pow_dvd_iff_le_factorization (by omega)).mp hbad
    rw [(hq i).2.2.2.2.2.2 i, if_pos rfl] at hf
    omega
  let f : Fin J → Bool := fun i => !(b i)
  have hposη : 0 < η := lt_trans (Nat.succ_pos (T+J)) hη
  have hfac := eventually_exists_protected_private f hT hposη hD hDr q
    (fun i => (hq i).2.1) hqd hq2 (fun i j hn => mt ((hq i).2.2.2.2.2.1 j).mp hn)
    (fun i => (hq i).2.2.2.1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hfac
  have hwin := E66.primes_in_window m a hm ha
  have hwin' : ∀ᶠ t : ℝ in atTop, ∃ p : ℕ, p.Prime ∧ p ≡ a [MOD m] ∧
      t/2 ≤ Real.log p ∧ Real.log p ≤ (3/2)*(t/2) :=
    (tendsto_id.atTop_div_const (by norm_num : (0:ℝ) < 2)).eventually hwin
  filter_upwards [hwin', eventually_gt_atTop (2*Real.log (N+2*(T+J)+1 : ℕ)),
     eventually_ge_atTop (4 * Real.log S)] with t ht hth hts
  obtain ⟨p,hp,hpa,hlo,hhi⟩ := ht
  let : Fact p.Prime := ⟨hp⟩
  have hz : Real.log (N+2*(T+J)+1 : ℕ) < Real.log p := by linarith
  have hlarge : N+2*(T+J)+1 < p := by
    exact_mod_cast (Real.log_lt_log_iff (by exact_mod_cast (by omega : 0 < N+2*(T+J)+1))
      (by exact_mod_cast hp.pos)).mp hz
  obtain ⟨_,hn,hh⟩ := hclass p hpa
  have hn' := (jacobiSym.legendreSym.to_jacobiSym p _).trans hn
  have hh' (i : Fin J) : legendreSym p ((T+i.val : ℕ) : ℤ) = s i :=
    (jacobiSym.legendreSym.to_jacobiSym p _).trans (hh i)
  have hf' (i : Fin J) : legendreSym p ((T+i.val : ℕ) : ℤ) = if f i then -1 else 1 := by
    rw [hh']; cases hb : b i <;> simp [f,s,hb]
  obtain ⟨l, hlp, hlS, hlC, hlprot, hlval⟩ := hN p (by omega) hf' hn' S hS
  subst p
  have hs0 : (S:ℝ) ≠ 0 := by exact_mod_cast (by omega : S ≠ 0)
  have hp0 : (l.p:ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hsize : Real.log l.size = 2*(Real.log S + Real.log l.p) := by
    simp only [size, hlS, Nat.cast_mul]
    rw [Real.log_mul (mul_ne_zero (mul_ne_zero hp0 hs0) hp0) hs0,
      Real.log_mul (mul_ne_zero hp0 hs0) hp0, Real.log_mul hp0 hs0]
    ring
  refine ⟨l, ⟨hp, hlS, by omega, hh', hlC, hlprot, hlval⟩, ?_, ?_⟩
  · rw [hsize]; linarith [Real.log_natCast_nonneg S]
  · rw [hsize]; linarith

end E66.Slot
