import Submission.Necessary
import Submission.Rankin
import Submission.WindowWeight
import Submission.CongruenceCount

/-!
# A necessary prime count

An abundance of Carmichael numbers forces a common modulus to contain the
predecessors of very many primes. Group the Carmichael numbers according
to an intermediate divisor `d`. Large values of `λ(d)` give a saving by
congruence counting and small values by a Rankin bound.
-/

namespace Erdos1057
open Finset Filter
open scoped Topology

private lemma small_moduli {K Y X : ℕ} (hK : 1 ≤ K) (hY : 1 ≤ Y)
    (hw : ∀ L : ℕ, 0 < L → L ≤ Y^2 → ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p-1 ∣ L) →
      (∑ p ∈ P, (p : ℝ) ^ (1 / (K : ℝ) - 1)) ≤ Real.log Y)
    (S : Finset ℕ) (hs : ∀ z ∈ S, 0 < z ∧ z ≤ X ∧ ∃ d L : ℕ, d ∣ z ∧ Y^(8*K) ≤ d ∧
      Squarefree d ∧ 0 < L ∧ L ≤ Y^2 ∧ ∀ p ∈ d.primeFactors, p-1 ∣ L) :
    S.card * Y^2 ≤ X := by
  classical
  let B (L : ℕ) := S.filter (fun z ↦ ∃ d : ℕ, d ∣ z ∧ Y^(8*K) ≤ d ∧
      Squarefree d ∧ ∀ p ∈ d.primeFactors, p-1 ∣ L)
  have hcov : S ⊆ (Icc 1 (Y^2)).biUnion B := by
    intro z hz
    obtain ⟨-, -, d, L, hdz, hd, hsq, hL, hL', hp⟩ := hs z hz
    exact mem_biUnion.mpr ⟨L, mem_Icc.mpr ⟨hL,hL'⟩, mem_filter.mpr ⟨hz,d,hdz,hd,hsq,hp⟩⟩
  have hb (L : ℕ) (hL : L ∈ Icc 1 (Y^2)) : (B L).card * Y^4 ≤ X := by
    obtain ⟨hL0, hL'⟩ := mem_Icc.mp hL
    let P := (Nat.primesLE (L + 1)).filter fun p ↦ p-1 ∣ L
    have hp (p : ℕ) (h : p ∈ P) := And.intro (Nat.prime_of_mem_primesLE (mem_filter.mp h).1)
      (mem_filter.mp h).2
    refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hY (by decide : 4 ≤ 7)))
      (rankin_count hY hK P _ (fun p h => (hp p h).1) (hw L hL0 hL' P hp) ?_)
    intro z hz
    obtain ⟨hzs,d,hd,hdY,hq,hp⟩ := mem_filter.mp hz
    refine ⟨(hs z hzs).1, (hs z hzs).2.1, d,hd,hdY,hq,?_⟩
    intro p hpd
    have hl := Nat.le_of_dvd hL0 (hp p hpd)
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_of_mem_primeFactors hpd⟩,
      hp p hpd⟩
  apply Nat.le_of_mul_le_mul_right _ (show 0 < Y^2 from Nat.pow_pos hY)
  rw [mul_assoc, ← pow_add]
  calc
    _ ≤ (∑ L ∈ Icc 1 (Y^2), (B L).card) * Y^4 :=
      Nat.mul_le_mul_right _ ((card_le_card hcov).trans card_biUnion_le)
    _ ≤ ∑ _L ∈ Icc 1 (Y^2), X := by rw [sum_mul]; exact sum_le_sum hb
    _ = _ := by rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul, mul_comm]

private lemma count_unless_weight {K Y D : ℕ} (hK : 1 ≤ K) (hY : 1 < Y)
    (hD : D = Y^(8*K))
    (hw : ∀ L : ℕ, 0 < L → L ≤ Y^2 → ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p-1 ∣ L) →
      (∑ p ∈ P, (p : ℝ) ^ (1 / (K : ℝ) - 1)) ≤ Real.log Y)
    (hlog : 4 + Real.log ((D^5 : ℕ) : ℝ) ≤ Y)
    (C : Finset ℕ) (hC : ∀ z ∈ C, IsCarmichael z ∧ z ≤ D^8) :
    C.card * Y ≤ D^8 := by
  classical
  let f := ArithmeticFunction.carmichael
  let A := C.filter fun z => ∃ d : ℕ, 1 ≤ d ∧ d ≤ D^5 ∧ d ∣ z ∧ Y^2 ≤ f d ∧ f d ∣ z-1
  let B := C \ (range D ∪ A)
  have hYD : Y ≤ D := hD ▸ Nat.le_self_pow (by positivity) _
  have hD1 := hY.trans_le hYD
  have hS (z : ℕ) (hz : z ∈ C) : 0 < z ∧ z ≤ D^8 :=
    ⟨zero_lt_one.trans (((hC z hz).1 1 le_rfl (Nat.coprime_one_right _)).2.2), (hC z hz).2⟩
  have hA := congruence_count (U := D^5) (X := D^8) (show 0 < Y^2 by positivity) f A <| by
    intro z hz
    obtain ⟨h,h'⟩ := mem_filter.mp hz
    exact ⟨(hS z h).1, (hS z h).2, h'⟩
  have hB : B.card * Y^2 ≤ D^8 := by
    apply small_moduli hK hY.le hw
    intro z hz
    obtain ⟨h, h'⟩ := mem_sdiff.mp hz
    have hDz : D ≤ z := not_lt.mp (fun hl => h' (mem_union_left _ (mem_range.mpr hl)))
    obtain ⟨d,hdz,hd,hd',hsq,hf,hf',hp⟩ := necessary_divisor (hC z h).1 hD1 hDz (hC z h).2
    refine ⟨(hS z h).1, (hS z h).2, d, f d, hdz, hD ▸ hd, hsq,hf,?_,hp⟩
    exact le_of_not_ge fun hg => h' (mem_union_right _
      (mem_filter.mpr ⟨h,d,hD1.le.trans hd,hd',hdz,hg,hf'⟩))
  have hcount : C.card ≤ D + A.card + B.card := by
    rw [← card_range D]
    exact le_add_tsub.trans (Nat.add_le_add (card_union_le _ _)
      (le_card_sdiff (range D ∪ A) C))
  have hpow : D^5 * Y^2 ≤ D^8 := by
    refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hYD 2)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have hpow' : D * Y^2 ≤ D^8 :=
    (Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide : 5 ≠ 0) _)).trans hpow
  apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < Y)
  rw [mul_assoc, ← sq]
  refine (Nat.mul_le_mul_right _ hcount).trans ?_
  rw [add_mul, add_mul]
  suffices (↑(D * Y^2) : ℝ) + ↑(A.card * Y^2) + ↑(B.card * Y^2) ≤ ↑(D^8 : ℕ) * (Y:ℝ)
    by exact_mod_cast this
  rw [Nat.cast_mul A.card]
  have hpowR : ↑(D^5 : ℕ) * (↑(Y^2 : ℕ) : ℝ) ≤ ↑(D^8 : ℕ) := by exact_mod_cast hpow
  linarith only [hA, hpowR, (Nat.cast_le (α := ℝ)).mpr hpow', (Nat.cast_le (α := ℝ)).mpr hB,
    mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (D^8))]

private lemma log_scale {K n : ℕ} (hn : 40*K+4 ≤ n) :
    4 + Real.log ((((n^n)^(8*K))^5 : ℕ) : ℝ) ≤ ((n^n : ℕ):ℝ) := by
  have hn3 : 3 ≤ n := by omega
  rw [← pow_mul, show 8*K*5=40*K by ring]
  push_cast
  rw [Real.log_pow, Real.log_pow]
  push_cast
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast show 1 ≤ n by omega
  have h2 : (40:ℝ)*K+4 ≤ n := by exact_mod_cast hn
  calc
    _ ≤ 4 + (40:ℝ) * K * (n * (n:ℝ)) := by gcongr; exact Real.log_le_self (by positivity)
    _ ≤ ((40:ℝ) * K + 4) * (n * (n:ℝ)) := by nlinarith [one_le_mul_of_one_le_of_one_le h1 h1]
    _ ≤ (n:ℝ) * (n * (n:ℝ)) := by gcongr
    _ = (n:ℝ)^3 := by ring
    _ ≤ (n:ℝ)^n := pow_le_pow_right₀ h1 hn3

private lemma many_at_powers {a : ℕ} (ha : 1 ≤ a)
    (h : Tendsto (fun x : ℝ =>
      Real.log (({z : ℕ | IsCarmichael z ∧ (z : ℝ) ≤ x}.ncard : ℝ)) / Real.log x)
      atTop (𝓝 1)) :
    ∀ᶠ Y : ℕ in atTop, ∃ C : Finset ℕ, Y^a < C.card * Y ∧
      ∀ z ∈ C, IsCarmichael z ∧ z ≤ Y^a := by
  have ha' : (0:ℝ) < a := Nat.cast_pos.mpr ha
  have hra : ((a : ℝ) - 1)/a < 1 := by rw [div_lt_one ha']; linarith
  have ht : Tendsto (fun Y : ℕ => ((Y^a : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop (Nat.ne_of_gt ha))
  filter_upwards [eventually_gt_atTop 1, ht.eventually (h.eventually_const_lt hra)]
    with Y hY hr
  let S := {z : ℕ | IsCarmichael z ∧ (z:ℝ) ≤ ↑(Y^a:ℕ)}
  have hfin : S.Finite := (Set.finite_Iic (Y^a)).subset fun z hz => Nat.cast_le.mp hz.2
  refine ⟨hfin.toFinset, ?_, ?_⟩
  · have hY' : 1 < (Y:ℝ) := by exact_mod_cast hY
    have hp : 0 < Real.log ((Y^a : ℕ):ℝ) := Real.log_pos (by
      exact_mod_cast Nat.one_lt_pow (Nat.ne_of_gt ha) hY)
    change ((a:ℝ)-1)/a < Real.log S.ncard / Real.log ((Y^a : ℕ):ℝ) at hr
    rw [Set.ncard_eq_toFinset_card S hfin, lt_div_iff₀ hp, Nat.cast_pow, Real.log_pow,
      ← mul_assoc, div_mul_cancel₀ _ ha'.ne'] at hr
    have hlog := Real.log_pos hY'
    have hnonneg : 1 ≤ (a : ℝ) := by exact_mod_cast ha
    have hc : 0 < hfin.toFinset.card := by
      by_contra! hf
      rw [Nat.eq_zero_of_le_zero hf, Nat.cast_zero, Real.log_zero] at hr
      exact (mul_nonneg (sub_nonneg.mpr hnonneg) hlog.le).not_gt hr
    by_contra! hb
    have hle : (hfin.toFinset.card:ℝ) * Y ≤ (Y:ℝ)^a := by exact_mod_cast hb
    have hl := Real.log_le_log (by positivity) hle
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hl
    linarith only [hl,hr]
  · intro z hz
    have hz' := hfin.mem_toFinset.mp hz
    exact ⟨hz'.1, Nat.cast_le.mp hz'.2⟩

/-- The asymptotic for Carmichael numbers implies a family of prime counts
at variable scales. -/
theorem prime_window_of_carmichael
    (h : Tendsto (fun x : ℝ =>
      Real.log (({z : ℕ | IsCarmichael z ∧ (z : ℝ) ≤ x}.ncard : ℝ)) / Real.log x)
      atTop (𝓝 1)) (M : ℕ) (hM : 2 ≤ M) :
    ∀ᶠ n : ℕ in atTop, PrimeWindow M n := by
  let K := 4*M*M
  have hK : 0 < K := by unfold K; positivity
  have ht : Tendsto (fun n : ℕ => n^n) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact Nat.le_self_pow hn.ne' _
  filter_upwards [weight_of_no_window hM, eventually_ge_atTop (40*K+4),
    ht.eventually (eventually_gt_atTop 1),
    ht.eventually (many_at_powers (a := 8*K*8) (by change 0 < _; positivity) h)] with n hw hn hY hm
  by_contra hnone
  obtain ⟨C,hcard,hC⟩ := hm
  rw [pow_mul] at hcard
  simp only [pow_mul _ (8*K) 8] at hC
  exact hcard.not_ge (count_unless_weight hK hY rfl (hw hnone) (log_scale hn) C hC)

end Erdos1057
