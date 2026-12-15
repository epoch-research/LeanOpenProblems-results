import Submission.Partial.Cubic
import Submission.Partial.Determinant

/-! A fourth-power-height attempt using independently checked three-point
geometry and the elementary squarefree sieve. -/

open Filter Asymptotics
open Independent208Cubic Independent208Determinant

namespace Independent208Quartic

/-- The determinant-cell estimate at the scales used in the quartic sieve. -/
theorem scaled_root_bound {X H M T C Z : ℕ}
    (hH : 0 < H) (hX : 0 < X) (hT : 0 < T) (hZ : 0 < Z) (hC : 0 < C)
    (hCbound : T^2*M ≤ C^6) (hCcurv : 384*M ≤ C^12)
    (hCerr : 8192 < C^6)
    (hXupper : X ≤ M*H^4)
    (hscale : H*((C*Z)^3*H)^2 ≤ T^2*X) :
    Z*(witnessRoots X H ((C*Z)^3*H)).card ≤ 1152*T*C^3*H := by
  let D := (C*Z)^3*H
  let L := Z^4
  have hD : 0 < D := by dsimp [D]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hscale' : H*D^2 ≤ T^2*X := hscale
  have hscaleM : H*D^2 ≤ T^2*(M*H^4) :=
    hscale'.trans (Nat.mul_le_mul_left (T^2) hXupper)
  have hcancel : C^6*Z^6 ≤ T^2*M*H := by
    apply Nat.le_of_mul_le_mul_right (c := H^3) _ (pow_pos hH 3)
    calc
      _ = H*D^2 := by dsimp [D]; ring
      _ ≤ T^2*(M*H^4) := hscaleM
      _ = _ := by ring
  have hCZ : C^6*Z ≤ C^6*H := by
    calc
      _ ≤ C^6*Z^6 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by norm_num) Z)
      _ ≤ T^2*M*H := hcancel
      _ ≤ C^6*H := Nat.mul_le_mul_right H hCbound
  have hZH : Z ≤ H := Nat.le_of_mul_le_mul_left hCZ (pow_pos hC 6)
  have hLD : L ≤ D := by
    dsimp [L, D]
    calc
      Z^4 = Z^3*Z := by ring
      _ ≤ Z^3*H := Nat.mul_le_mul_left _ hZH
      _ = 1*(Z^3*H) := by ring
      _ ≤ C^3*(Z^3*H) := Nat.mul_le_mul_right _ (pow_pos hC 3)
      _ = C^3*Z^3*H := by ring
      _ = (C*Z)^3*H := by ring
  have hfirst : 2*(192*X*L^3) ≤ D^4 := by
    calc
      _ = 384*X*Z^12 := by dsimp [L]; ring
      _ ≤ (384*M)*(H^4*Z^12) := by
        have hh := Nat.mul_le_mul_right (384*Z^12) hXupper
        nlinarith only [hh]
      _ ≤ C^12*(H^4*Z^12) := Nat.mul_le_mul_right _ hCcurv
      _ = D^4 := by dsimp [D]; ring
  have hcoef : 8192*C^6 < C^6*C^6 :=
    Nat.mul_lt_mul_of_pos_right hCerr (pow_pos hC 6)
  have hzpow : Z^10 ≤ Z^12 := Nat.pow_le_pow_right hZ (by norm_num)
  have hhpow : H^3 ≤ H^4 := Nat.pow_le_pow_right hH (by norm_num)
  have hfactor : Z^10*H^3 ≤ Z^12*H^4 := Nat.mul_le_mul hzpow hhpow
  have hfactorpos : 0 < Z^10*H^3 := by positivity
  have hsecond : 2*(4096*H*L*D^2) < D^4 := by
    calc
      _ = (8192*C^6)*(Z^10*H^3) := by dsimp [L, D]; ring
      _ < (C^6*C^6)*(Z^10*H^3) := Nat.mul_lt_mul_of_pos_right hcoef hfactorpos
      _ ≤ (C^6*C^6)*(Z^12*H^4) := Nat.mul_le_mul_left _ hfactor
      _ = D^4 := by dsimp [D]; ring
  have hsmall : 192*X*L^3 + 4096*H*L*D^2 < D^4 := by omega
  have hcard := card_witnessRoots_le hD hX hT hL hLD hscale' hsmall
  apply Nat.le_of_mul_le_mul_right (c := Z^3) _ (pow_pos hZ 3)
  calc
    _ = L*(witnessRoots X H D).card := by dsimp [L]; ring
    _ ≤ 1152*T*D := hcard
    _ = _ := by dsimp [D]; ring

/-- Multiplicative scales with ratio eight. -/
def levelD (C B H j : ℕ) : ℕ := (C*(B*2^j))^3*H

lemma levelD_zero (C B H : ℕ) : levelD C B H 0 = (C*B)^3*H := by
  simp [levelD]

lemma levelD_succ (C B H j : ℕ) : levelD C B H (j+1) = 8*levelD C B H j := by
  dsimp [levelD]
  rw [pow_succ]
  ring

lemma levelD_ge_H {C B H : ℕ} (hC : 0 < C) (hB : 0 < B) (j : ℕ) :
    H ≤ levelD C B H j := by
  have hp : 0 < (C*(B*2^j))^3 := by positivity
  exact Nat.le_mul_of_pos_left H hp

lemma levelD_pos {C B H : ℕ} (hC : 0 < C) (hB : 0 < B) (hH : 0 < H) (j : ℕ) :
    0 < levelD C B H j := by
  dsimp [levelD]
  positivity

/-- The first scale at which the cofactor tail is small always exists. -/
lemma exists_large_level {C B H T X : ℕ} (hC : 0 < C) (hB : 0 < B) (hH : 0 < H) :
    ∃ j : ℕ, T^2*X < H*(levelD C B H j)^2 := by
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (T^2*X) (by norm_num : (1:ℕ) < 2)
  refine ⟨j, hj.trans_le ?_⟩
  have hbase : 2^j ≤ C*(B*2^j) := by
    calc
      _ ≤ B*2^j := Nat.le_mul_of_pos_left _ hB
      _ ≤ C*(B*2^j) := Nat.le_mul_of_pos_left _ hC
  have hlevel : 2^j ≤ levelD C B H j := by
    calc
      _ ≤ C*(B*2^j) := hbase
      _ ≤ (C*(B*2^j))^3 := Nat.le_self_pow (by norm_num) _
      _ ≤ (C*(B*2^j))^3*H := by
        simpa only [mul_comm] using Nat.le_mul_of_pos_left ((C*(B*2^j))^3) hH
  calc
    _ ≤ levelD C B H j := hlevel
    _ ≤ (levelD C B H j)^2 := Nat.le_self_pow (by norm_num) _
    _ ≤ H*(levelD C B H j)^2 := Nat.le_mul_of_pos_left _ hH

/-- The level blocks cover everything between the initial scale and level J. -/
lemma level_cover (C B H J p : ℕ) (hlo : levelD C B H 0 < p)
    (hhi : p ≤ levelD C B H J) :
    ∃ j < J, levelD C B H j < p ∧ p ≤ 8*levelD C B H j := by
  induction J with
  | zero => omega
  | succ J ih =>
    by_cases h : p ≤ levelD C B H J
    · obtain ⟨j, hj, hjlo, hjhi⟩ := ih h
      exact ⟨j, by omega, hjlo, hjhi⟩
    · refine ⟨J, by omega, by omega, ?_⟩
      rw [← levelD_succ]
      exact hhi

/-- Simple size hypotheses imply all the coefficient conditions in the
scaled determinant estimate. -/
lemma coefficient_hypotheses {C T M : ℕ} (hC : 10000 ≤ C) (hTC : T ≤ C) (hMC : M ≤ C) :
    T^2*M ≤ C^6 ∧ 384*M ≤ C^12 ∧ 8192 < C^6 := by
  have hCpos : 0 < C := by omega
  have h₁ : T^2*M ≤ C^3 := by
    calc
      _ ≤ C^2*C := Nat.mul_le_mul (Nat.pow_le_pow_left hTC 2) hMC
      _ = C^3 := by ring
  have h₂ : 384*M ≤ C^2 := by
    calc
      _ ≤ C*C := Nat.mul_le_mul (by omega) hMC
      _ = C^2 := by ring
  have hc3 : C^3 ≤ C^6 := Nat.pow_le_pow_right hCpos (by norm_num)
  have hc2 : C^2 ≤ C^12 := Nat.pow_le_pow_right hCpos (by norm_num)
  have hc6 : C ≤ C^6 := Nat.le_self_pow (by norm_num) C
  exact ⟨h₁.trans hc3, h₂.trans hc2, by omega⟩

/-- Summing the block bounds gives a convergent geometric series; the
bound is uniform in the number of scales. -/
theorem sum_root_bounds {X H M T C B J : ℕ}
    (hH : 0 < H) (hX : 0 < X) (hT : 0 < T) (hC : 0 < C) (hB : 0 < B)
    (hCbound : T^2*M ≤ C^6) (hCcurv : 384*M ≤ C^12) (hCerr : 8192 < C^6)
    (hXupper : X ≤ M*H^4)
    (hscale : ∀ j < J, H*(levelD C B H j)^2 ≤ T^2*X) :
    ((∑ j ∈ Finset.range J, (witnessRoots X H (levelD C B H j)).card : ℕ) : ℝ)
      ≤ (2304:ℝ)*T*C^3*H/B := by
  have hBpos : (0:ℝ) < B := by exact_mod_cast hB
  let K : ℝ := (1152:ℝ)*T*C^3*H/B
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hpoint (j : ℕ) (hj : j ∈ Finset.range J) :
      ((witnessRoots X H (levelD C B H j)).card : ℝ) ≤ K*((1/2:ℝ)^j) := by
    have hj' : j < J := Finset.mem_range.mp hj
    have hZ : 0 < B*2^j := by positivity
    have hc := scaled_root_bound hH hX hT hZ hC hCbound hCcurv hCerr hXupper (hscale j hj')
    change (B*2^j)*(witnessRoots X H (levelD C B H j)).card ≤ 1152*T*C^3*H at hc
    have hcR : ((B:ℝ)*(2:ℝ)^j) * ((witnessRoots X H (levelD C B H j)).card : ℝ)
        ≤ (1152:ℝ)*T*C^3*H := by exact_mod_cast hc
    have hden : 0 < (B:ℝ)*(2:ℝ)^j := by positivity
    calc
      _ ≤ ((1152:ℝ)*T*C^3*H)/((B:ℝ)*(2:ℝ)^j) := by
        apply (le_div_iff₀ hden).mpr
        simpa only [mul_comm] using hcR
      _ = K*((1/2:ℝ)^j) := by
        dsimp [K]
        rw [div_pow]
        ring
  have hsum : (∑ j ∈ Finset.range J,
      ((witnessRoots X H (levelD C B H j)).card : ℝ)) ≤ K*2 := by
    calc
      _ ≤ ∑ j ∈ Finset.range J, K*((1/2:ℝ)^j) := Finset.sum_le_sum hpoint
      _ = K * (∑ j ∈ Finset.range J, ((1/2:ℝ)^j)) := by rw [Finset.mul_sum]
      _ ≤ K*2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le J) hK
  push_cast
  calc
    _ ≤ K*2 := hsum
    _ = (2304:ℝ)*T*C^3*H/B := by dsimp [K]; ring

/-- All square-divisor roots on the first J multiplicative scales. -/
noncomputable def levelRoots (X H C B J : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range J).biUnion (fun j => witnessRoots X H (levelD C B H j))

/-- Interval terms hit by one of the roots in the first J scales. -/
noncomputable def levelTerms (X H C B J : ℕ) : Finset ℕ := by
  classical
  exact (levelRoots X H C B J).biUnion
    (fun d => (Finset.Ioc X (X+H)).filter (fun t => d^2 ∣ t))

/-- Each root above H hits at most one term, so the root count controls the
number of terms without assuming uniqueness of a chosen witness. -/
theorem card_levelTerms_le {X H C B J : ℕ} (_hH : 0 < H) (hC : 0 < C) (hB : 0 < B) :
    (levelTerms X H C B J).card ≤ (levelRoots X H C B J).card := by
  classical
  let F (d : ℕ) := (Finset.Ioc X (X+H)).filter (fun t => d^2 ∣ t)
  have hpoint (d : ℕ) (hd : d ∈ levelRoots X H C B J) : (F d).card ≤ 1 := by
    have hd' : d ∈ (Finset.range J).biUnion
        (fun j => witnessRoots X H (levelD C B H j)) := by
      simpa only [levelRoots] using hd
    obtain ⟨j, hj, hdj⟩ := Finset.mem_biUnion.mp hd'
    have hdj' : d ∈ (Finset.Ioc (levelD C B H j) (8*levelD C B H j)).filter
        (fun d => ∃ k : ℕ, X ≤ d^2*k ∧ d^2*k ≤ X+H) := by
      simpa only [witnessRoots] using hdj
    have hdlo := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hdj').1).1
    have hHd : H < d := (levelD_ge_H hC hB j).trans_lt hdlo
    have hHsq : H < d^2 := hHd.trans_le (Nat.le_self_pow (by norm_num) d)
    have hdiv : H / d^2 = 0 := Nat.div_eq_of_lt hHsq
    have hh := card_multiples X H (d^2)
    simpa only [F, hdiv, zero_add] using hh
  calc
    (levelTerms X H C B J).card ≤ ∑ d ∈ levelRoots X H C B J, (F d).card := by
      exact Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ levelRoots X H C B J, 1 := Finset.sum_le_sum hpoint
    _ = (levelRoots X H C B J).card := by simp

/-- Squarefree integers in the half-open interval of interest. -/
noncomputable def squarefreeTerms (X H : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc X (X+H)).filter Squarefree

/-- Interval terms divisible by the square of a prime exceeding the
interval length. -/
noncomputable def largePrimeTerms (X H : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ioc X (X+H)).filter
    (fun t => ∃ p : ℕ, p.Prime ∧ H < p ∧ p^2 ∣ t)

/-- The number of large-prime-square terms is bounded by the small-prime
count, the determinant-block roots, and the cofactor tail. -/
theorem card_largePrimeTerms_le_levels {X H C B J : ℕ}
    (hH : 0 < H) (hC : 0 < C) (hB : 0 < B) :
    ((largePrimeTerms X H).card:ℝ) ≤
      (Nat.primeCounting (levelD C B H 0):ℝ)
      + ((levelRoots X H C B J).card:ℝ)
      + ((X:ℝ)+(levelD C B H J:ℕ))/(levelD C B H J:ℝ)^2 := by
  classical
  let R := levelD C B H 0
  let Q := levelD C B H J
  let A := mediumBad X H R
  let Bterms := levelTerms X H C B J
  let Tail := squareTail X H Q
  have hHQ : H ≤ Q := levelD_ge_H hC hB J
  have hQpos : 0 < Q := by omega
  have hcover : largePrimeTerms X H ⊆ A ∪ Bterms ∪ Tail := by
    intro t ht
    obtain ⟨htI, p, hp, hpH, hdiv⟩ := Finset.mem_filter.mp ht
    have ⟨htlo, hthi⟩ := Finset.mem_Ioc.mp htI
    by_cases hpR : p ≤ R
    · apply Finset.mem_union.mpr
      left
      apply Finset.mem_union.mpr
      left
      exact Finset.mem_filter.mpr ⟨htI, p, hp, hpH, hpR, hdiv⟩
    · by_cases hpQ : p ≤ Q
      · apply Finset.mem_union.mpr
        left
        apply Finset.mem_union.mpr
        right
        have hpR' : levelD C B H 0 < p := by dsimp [R] at hpR; omega
        have hpQ' : p ≤ levelD C B H J := hpQ
        obtain ⟨j, hj, hjlo, hjhi⟩ := level_cover C B H J p hpR' hpQ'
        have heq : p^2*(t/p^2) = t := Nat.mul_div_cancel' hdiv
        have hpw : p ∈ witnessRoots X H (levelD C B H j) := by
          apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_Ioc.mpr ⟨hjlo, hjhi⟩, t/p^2, ?_, ?_⟩ <;> rw [heq] <;> omega
        have hproot : p ∈ levelRoots X H C B J := by
          apply Finset.mem_biUnion.mpr
          exact ⟨j, Finset.mem_range.mpr hj, hpw⟩
        apply Finset.mem_biUnion.mpr
        exact ⟨p, hproot, Finset.mem_filter.mpr ⟨htI, hdiv⟩⟩
      · apply Finset.mem_union.mpr
        right
        exact Finset.mem_filter.mpr ⟨htI, p, by omega, hdiv⟩
  have hcard : (largePrimeTerms X H).card ≤ A.card+Bterms.card+Tail.card := by
    calc
      _ ≤ (A ∪ Bterms ∪ Tail).card := Finset.card_le_card hcover
      _ ≤ (A ∪ Bterms).card + Tail.card := Finset.card_union_le _ _
      _ ≤ A.card+Bterms.card+Tail.card := by
        have h := Finset.card_union_le A Bterms
        omega
  have hA : (A.card:ℝ) ≤ Nat.primeCounting R := by
    exact_mod_cast card_mediumBad_le X H R
  have hBterms : (Bterms.card:ℝ) ≤ (levelRoots X H C B J).card := by
    exact_mod_cast card_levelTerms_le hH hC hB
  have hTail : (Tail.card:ℝ) ≤ ((X:ℝ)+Q)/(Q:ℝ)^2 := by
    have hc := card_squareTail_le X H Q hHQ hQpos
    have hcR : (Tail.card:ℝ) ≤ (((X+Q)/Q^2 : ℕ):ℝ) := by exact_mod_cast hc
    have hd := Nat.cast_div_le (α := ℝ) (m := X+Q) (n := Q^2)
    push_cast at hd
    exact hcR.trans hd
  have hcardR : ((largePrimeTerms X H).card:ℝ) ≤ A.card+Bterms.card+Tail.card := by
    exact_mod_cast hcard
  dsimp only [R, Q] at hA hTail
  linarith

/-- Each small-prime survivor is either squarefree or is counted by a
large-prime-square witness. -/
theorem survivors_le_squarefree_add_largePrime (X H : ℕ) :
    ((survivors X H).card:ℝ) ≤
      ((squarefreeTerms X H).card:ℝ) + ((largePrimeTerms X H).card:ℝ) := by
  classical
  let Good := survivors X H
  let Free := Good.filter Squarefree
  let Bad := Good.filter (fun t => ¬Squarefree t)
  have hfree : Free.card ≤ (squarefreeTerms X H).card := by
    apply Finset.card_le_card
    intro t ht
    have ht' := Finset.mem_filter.mp ht
    have htI : t ∈ Finset.Ioc X (X+H) := (Finset.mem_filter.mp ht'.1).1
    exact Finset.mem_filter.mpr ⟨htI, ht'.2⟩
  have hbad : Bad.card ≤ (largePrimeTerms X H).card := by
    apply Finset.card_le_card
    intro t ht
    obtain ⟨htGood, htbad⟩ := Finset.mem_filter.mp ht
    have htI : t ∈ Finset.Ioc X (X+H) := (Finset.mem_filter.mp htGood).1
    obtain ⟨p, hp, hpH, hdiv⟩ := survivor_large_prime htGood htbad
    exact Finset.mem_filter.mpr ⟨htI, p, hp, hpH, hdiv⟩
  have hsplit : Free.card+Bad.card = Good.card :=
    Finset.card_filter_add_card_filter_not (s := Good) Squarefree
  have h := Nat.add_le_add hfree hbad
  rw [hsplit] at h
  exact_mod_cast h


/-- A squarefree-free interval has an empty squarefree-term finset. -/
lemma squarefreeTerms_empty_of_no {X H : ℕ}
    (hbad : ∀ t : ℕ, X < t → t ≤ X+H → ¬Squarefree t) :
    squarefreeTerms X H = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro t ht
  obtain ⟨htI, htSq⟩ := Finset.mem_filter.mp ht
  obtain ⟨htlo, hthi⟩ := Finset.mem_Ioc.mp htI
  exact hbad t htlo hthi htSq

/-- Any sufficiently long squarefree-free interval has many terms witnessed
by squares of primes larger than the interval length. -/
theorem gap_forces_many_largePrimeTerms :
    ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∀ X : ℕ,
      (∀ t : ℕ, X < t → t ≤ X+H → ¬Squarefree t) →
      (H:ℝ)/5 ≤ ((largePrimeTerms X H).card:ℝ) := by
  obtain ⟨H₀, hH₀⟩ := Filter.eventually_atTop.mp
    (prime_count_sublinear (1/20:ℝ) (by norm_num))
  refine ⟨H₀, fun H hH X hbad => ?_⟩
  have hπ := hH₀ H hH
  have hsurv := survivors_lower_pi X H
  have hsplit := survivors_le_squarefree_add_largePrime X H
  rw [squarefreeTerms_empty_of_no hbad, Finset.card_empty, Nat.cast_zero, zero_add] at hsplit
  linarith


/-- Uniformly in all positive heights below M*H^4, choose a prime cutoff
and a finite family of determinant blocks whose total sieve error is small. -/
theorem fourth_scale_control_general (M K : ℕ) (hK : 0 < K) :
    ∃ H₀ C B : ℕ, 0 < C ∧ 0 < B ∧ ∀ H : ℕ, H₀ ≤ H → ∀ X : ℕ,
      0 < X → X ≤ M*H^4 → ∃ J : ℕ,
        (Nat.primeCounting (levelD C B H 0):ℝ)
          + ((levelRoots X H C B J).card:ℝ)
          + ((X:ℝ)+(levelD C B H J:ℕ))/(levelD C B H J:ℝ)^2
          ≤ (H:ℝ)/(K:ℝ) + 1 := by
  let T : ℕ := 4*K
  let C : ℕ := 10000+T+M
  let B : ℕ := 2304*T*C^3*T
  let A : ℕ := (C*B)^3
  have hT : 0 < T := by dsimp [T]; positivity
  have hC : 0 < C := by dsimp [C]; omega
  have hB : 0 < B := by dsimp [B]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hCsize : 10000 ≤ C := by dsimp [C]; omega
  have hTC : T ≤ C := by dsimp [C]; omega
  have hMC : M ≤ C := by dsimp [C]; omega
  obtain ⟨hCbound, hCcurv, hCerr⟩ := coefficient_hypotheses hCsize hTC hMC
  let δ : ℝ := 1/((T:ℝ)*(A:ℝ))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (prime_count_sublinear δ hδ)
  refine ⟨max 10000 N, C, B, hC, hB, ?_⟩
  intro H hH X hX hXupper
  have hHbig : 10000 ≤ H := (le_max_left _ _).trans hH
  have hHN : N ≤ H := (le_max_right _ _).trans hH
  have hHpos : 0 < H := by omega
  let R := levelD C B H 0
  have hRe : R = A*H := by dsimp [R, A]; rw [levelD_zero]
  have hHR : H ≤ R := levelD_ge_H hC hB 0
  have hNR : N ≤ R := hHN.trans hHR
  have hπ := hN R hNR
  have hπbound : (Nat.primeCounting R:ℝ) ≤ (H:ℝ)/(T:ℝ) := by
    have heq : δ*(R:ℝ) = (H:ℝ)/(T:ℝ) := by
      rw [hRe]
      dsimp [δ]
      push_cast
      field_simp
    rwa [heq] at hπ
  have hex := exists_large_level (T := T) (X := X) hC hB hHpos
  let J := Nat.find hex
  let Q := levelD C B H J
  have hfail : T^2*X < H*Q^2 := Nat.find_spec hex
  have hscale : ∀ j < J, H*(levelD C B H j)^2 ≤ T^2*X := by
    intro j hj
    have hm := Nat.find_min hex hj
    omega
  have hQpos : 0 < Q := levelD_pos hC hB hHpos J
  have hQreal : (0:ℝ) < Q := by exact_mod_cast hQpos
  have hTreal : (0:ℝ) < T := by exact_mod_cast hT
  have hT2real : (0:ℝ) < (T:ℝ)^2 := pow_pos hTreal 2
  have hfailR : (T:ℝ)^2 * X < (H:ℝ)*(Q:ℝ)^2 := by exact_mod_cast hfail
  have hxdiv : (X:ℝ)/(Q:ℝ)^2 < (H:ℝ)/(T:ℝ)^2 := by
    apply (div_lt_div_iff₀ (pow_pos hQreal 2) hT2real).mpr
    simpa only [mul_comm] using hfailR
  have hqdiv : (Q:ℝ)/(Q:ℝ)^2 ≤ 1 := by
    apply (div_le_iff₀ (pow_pos hQreal 2)).mpr
    have hQone : (1:ℝ) ≤ Q := by exact_mod_cast hQpos
    nlinarith
  have hTleT2 : (T:ℝ) ≤ (T:ℝ)^2 := by
    exact_mod_cast (Nat.le_self_pow (by norm_num : (2:ℕ) ≠ 0) T)
  have htailDiv : (H:ℝ)/(T:ℝ)^2 ≤ (H:ℝ)/(T:ℝ) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg H) hTreal hTleT2
  have htail : ((X:ℝ)+Q)/(Q:ℝ)^2 ≤ (H:ℝ)/(T:ℝ)+1 := by
    have h := add_lt_add_of_lt_of_le hxdiv hqdiv
    rw [← add_div] at h
    linarith
  have hrootSum := sum_root_bounds hHpos hX hT hC hB hCbound hCcurv hCerr hXupper hscale
  have hrootCard : ((levelRoots X H C B J).card:ℝ) ≤
      ((∑ j ∈ Finset.range J, (witnessRoots X H (levelD C B H j)).card : ℕ):ℝ) := by
    exact_mod_cast (Finset.card_biUnion_le (s := Finset.range J)
      (t := fun j => witnessRoots X H (levelD C B H j)))
  have hrootBound : ((levelRoots X H C B J).card:ℝ) ≤ (H:ℝ)/(T:ℝ) := by
    have heq : (2304:ℝ)*T*C^3*H/B = (H:ℝ)/(T:ℝ) := by
      dsimp [B]
      push_cast
      field_simp
    exact (hrootCard.trans hrootSum).trans_eq heq
  have hKreal : (0:ℝ) < K := by exact_mod_cast hK
  have hHT : (H:ℝ)/(T:ℝ) = ((H:ℝ)/(K:ℝ))/4 := by
    dsimp [T]
    push_cast
    field_simp
  have hHK : 0 ≤ (H:ℝ)/(K:ℝ) := by positivity
  refine ⟨J, ?_⟩
  change (Nat.primeCounting R:ℝ) + ((levelRoots X H C B J).card:ℝ)
      + ((X:ℝ)+Q)/(Q:ℝ)^2 ≤ _
  linarith


/-- Uniformly for X ≤ M*H^4, terms with a prime-square divisor p^2,
p > H, form o(H). No gap assumption is needed. -/
theorem largePrimeTerms_sublinear_fourth_height (M : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∀ X : ℕ, X ≤ M*H^4 →
      ((largePrimeTerms X H).card:ℝ) ≤ ε*H := by
  classical
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hε)
  let K := k+1
  have hK : 0 < K := by dsimp [K]; omega
  have hKsmall : (1:ℝ)/(K:ℝ) < ε/2 := by
    dsimp [K]
    push_cast
    exact hk
  have hKreal : (0:ℝ) < K := by exact_mod_cast hK
  obtain ⟨H₀, C, B, hC, hB, hcontrol⟩ := fourth_scale_control_general M K hK
  obtain ⟨N, hN⟩ := exists_nat_gt (2/ε)
  refine ⟨max 1 (max H₀ N), ?_⟩
  intro H hH X hXupper
  have hHpos : 0 < H := (le_max_left _ _).trans hH
  have hH₀le : H₀ ≤ H := (le_max_left _ _).trans ((le_max_right _ _).trans hH)
  have hHN : N ≤ H := (le_max_right _ _).trans ((le_max_right _ _).trans hH)
  have hHNreal : (N:ℝ) ≤ H := by exact_mod_cast hHN
  have htwo : (2:ℝ) < ε*N := by
    have hh := (div_lt_iff₀ hε).mp hN
    nlinarith only [hh]
  have hlarge : (1:ℝ) ≤ ε*H/2 := by
    have hh := mul_le_mul_of_nonneg_left hHNreal hε.le
    linarith
  have hcoeff : (H:ℝ)/(K:ℝ) ≤ (ε/2)*H := by
    have hh := mul_le_mul_of_nonneg_right hKsmall.le (Nat.cast_nonneg H : (0:ℝ) ≤ H)
    simpa only [one_div, div_eq_mul_inv, one_mul, mul_one, mul_comm] using hh
  by_cases hX : 0 < X
  · obtain ⟨J, herr⟩ := hcontrol H hH₀le X hX hXupper
    have hc := card_largePrimeTerms_le_levels (X := X) (J := J) hHpos hC hB
    linarith
  · have hXzero : X = 0 := by omega
    subst X
    have hempty : largePrimeTerms 0 H = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro t ht
      obtain ⟨htI, p, hp, hpH, hdiv⟩ := Finset.mem_filter.mp ht
      have ⟨htlo, hthi⟩ := Finset.mem_Ioc.mp htI
      have hdivle : p^2 ≤ t := Nat.le_of_dvd (by omega) hdiv
      have hple : p ≤ p^2 := Nat.le_self_pow (by norm_num) p
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero]
    positivity

/-- The elementary sieve gives uniform density at least one quarter minus
any prescribed positive error in all intervals with X ≤ M*H^4. -/
theorem squarefree_density_fourth_height_near_quarter
    (M : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∀ X : ℕ, X ≤ M*H^4 →
      ((1/4:ℝ)-ε)*H ≤ ((squarefreeTerms X H).card:ℝ) := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (prime_count_sublinear (ε/2) (half_pos hε))
  obtain ⟨H₀, hH₀⟩ := largePrimeTerms_sublinear_fourth_height M (ε/2) (half_pos hε)
  refine ⟨max N H₀, ?_⟩
  intro H hH X hXupper
  have hHN : N ≤ H := (le_max_left _ _).trans hH
  have hHH₀ : H₀ ≤ H := (le_max_right _ _).trans hH
  have hπ := hN H hHN
  have hlarge := hH₀ H hHH₀ X hXupper
  have hsurv := survivors_lower_pi X H
  have hsplit := survivors_le_squarefree_add_largePrime X H
  linarith


/-- A convenient numerical form of the uniform positive-density result. -/
theorem squarefree_density_fourth_height (M : ℕ) :
    ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∀ X : ℕ, X ≤ M*H^4 →
      (H:ℝ)/5 ≤ ((squarefreeTerms X H).card:ℝ) := by
  obtain ⟨H₀, hH₀⟩ := squarefree_density_fourth_height_near_quarter M (1/20) (by norm_num)
  refine ⟨H₀, fun H hH X hX => ?_⟩
  have hh := hH₀ H hH X hX
  have heq : ((1/4:ℝ)-(1/20))*H = (H:ℝ)/5 := by ring
  rwa [heq] at hh


/-- Every squarefree-free interval of length H eventually starts beyond any
fixed multiple of H^4. -/
theorem squarefree_free_interval_superquartic (M : ℕ) :
    ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∀ X : ℕ,
      (∀ t : ℕ, X < t → t ≤ X+H → ¬Squarefree t) → M*H^4 ≤ X := by
  classical
  obtain ⟨H₀, hH₀⟩ := squarefree_density_fourth_height M
  refine ⟨max H₀ 1, ?_⟩
  intro H hH X hbad
  have hH₀le : H₀ ≤ H := (le_max_left _ _).trans hH
  have hHpos : 0 < H := (le_max_right _ _).trans hH
  by_contra hn
  have hXupper : X ≤ M*H^4 := by omega
  have hdensity := hH₀ H hH₀le X hXupper
  have hempty : squarefreeTerms X H = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨htI, htSq⟩ := Finset.mem_filter.mp ht
    obtain ⟨htlo, hthi⟩ := Finset.mem_Ioc.mp htI
    exact hbad t htlo hthi htSq
  rw [hempty, Finset.card_empty, Nat.cast_zero] at hdensity
  have hHreal : (0:ℝ) < H := by exact_mod_cast hHpos
  linarith

/-- The fourth powers of the gaps are little-o of the squarefree numbers,
expressed purely with natural-number quantifiers. -/
theorem eventual_gap_quartic_times (M : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → M*(s (n+1)-s n)^4 ≤ s n := by
  obtain ⟨H₀, hH₀⟩ := squarefree_free_interval_superquartic (16*M)
  let B := max H₀ 1 + 1
  let N := M*B^4
  refine ⟨N, fun n hn => ?_⟩
  have hslarge : M*B^4 ≤ s n := hn.trans (strictMono_s.id_le n)
  let g := s (n+1)-s n
  let H := g-1
  have hstep : s n < s (n+1) := strictMono_s (Nat.lt_succ_self n)
  have hgpos : 0 < g := by dsimp [g]; omega
  have hg : g = H+1 := by dsimp [H]; omega
  change M*g^4 ≤ s n
  by_cases hlarge : max H₀ 1 ≤ H
  · have hH₀le : H₀ ≤ H := (le_max_left _ _).trans hlarge
    have hHpos : 1 ≤ H := (le_max_right _ _).trans hlarge
    have hno : ∀ t : ℕ, s n < t → t ≤ s n+H → ¬Squarefree t := by
      intro t htlo hthi
      have htNext : t < s (n+1) := by dsimp [H, g] at hthi; omega
      exact no_squarefree_between n t htlo htNext
    have hx := hH₀ H hH₀le (s n) hno
    have hgle : g ≤ 2*H := by omega
    have hpow : g^4 ≤ 16*H^4 := by
      calc
        _ ≤ (2*H)^4 := Nat.pow_le_pow_left hgle 4
        _ = 16*H^4 := by ring
    calc
      M*g^4 ≤ M*(16*H^4) := Nat.mul_le_mul_left M hpow
      _ = (16*M)*H^4 := by ring
      _ ≤ s n := hx
  · have hsmall : g ≤ B := by dsimp [B]; omega
    exact (Nat.mul_le_mul_left M (Nat.pow_le_pow_left hsmall 4)).trans hslarge

/-- Unconditionally, the exact real-valued gap in the specification is
little-o of the fourth root of the squarefree number. -/
theorem gap_isLittleO_fourthroot :
    (fun n => (s (n+1)-s n : ℝ)) =o[atTop] (fun n => (s n:ℝ)^(1/4:ℝ)) := by
  apply Asymptotics.isLittleO_iff_nat_mul_le.mpr
  intro q
  obtain ⟨N, hN⟩ := eventual_gap_quartic_times (q^4)
  filter_upwards [Filter.eventually_ge_atTop N] with n hn
  have hbase0 : 0 ≤ (s n:ℝ) := Nat.cast_nonneg _
  have hroot : ((s n:ℝ)^(1/4:ℝ))^4 = (s n:ℝ) := by
    have hh := Real.rpow_inv_natCast_pow (n := 4) hbase0 (by norm_num)
    simpa only [Nat.cast_ofNat, one_div] using hh
  have hpow : (q:ℝ)^4 * (((s (n+1)-s n : ℕ):ℝ))^4 ≤ (s n:ℝ) := by
    exact_mod_cast hN n hn
  have hleft : 0 ≤ (q:ℝ)*(((s (n+1)-s n : ℕ):ℝ)) := by positivity
  have hright : 0 ≤ (s n:ℝ)^(1/4:ℝ) := Real.rpow_nonneg hbase0 _
  have hb : (q:ℝ)*(((s (n+1)-s n : ℕ):ℝ)) ≤ (s n:ℝ)^(1/4:ℝ) := by
    apply (pow_le_pow_iff_left₀ hleft hright (by norm_num : (4:ℕ) ≠ 0)).mp
    rw [mul_pow, hroot]
    exact hpow
  rw [Real.norm_eq_abs, abs_of_nonneg (gap_real_nonneg n), Real.norm_eq_abs,
    abs_of_nonneg hright]
  simpa only [gap_cast] using hb

/-- The specification is verified for every exponent at least one quarter;
in fact the estimate is little-o even at the endpoint. -/
theorem gap_isLittleO_of_one_fourth_le (ε : ℝ) (hε : (1:ℝ)/4 ≤ ε) :
    (fun n => (s (n+1)-s n : ℝ)) =o[atTop] (fun n => (s n:ℝ)^ε) := by
  apply gap_isLittleO_fourthroot.trans_isBigO
  apply Asymptotics.isBigO_iff'.mpr
  refine ⟨1, by norm_num, Filter.Eventually.of_forall ?_⟩
  intro n
  have hs : (1:ℝ) ≤ s n := by exact_mod_cast positive_s n
  have hb : (s n:ℝ)^(1/4:ℝ) ≤ (s n:ℝ)^ε :=
    Real.rpow_le_rpow_of_exponent_le hs hε
  simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _), one_mul]
    using hb

theorem bound_of_one_fourth_le (ε : ℝ) (hε : (1:ℝ)/4 ≤ ε) :
    (fun n => (s (n+1)-s n : ℝ)) =O[atTop] (fun n => (s n:ℝ)^ε) :=
  (gap_isLittleO_of_one_fourth_le ε hε).isBigO

/-- The polynomial-height interval property now holds through degree four. -/
theorem polynomial_intervals_le_four (k : ℕ) (hk : k ≤ 4) :
    ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∀ X : ℕ, X ≤ H^k →
      ∃ y : ℕ, X < y ∧ y ≤ X+H ∧ Squarefree y := by
  obtain ⟨H₀, hH₀⟩ := squarefree_free_interval_superquartic 2
  refine ⟨max H₀ 1, ?_⟩
  intro H hH X hX
  have hH₀le : H₀ ≤ H := (le_max_left _ _).trans hH
  have hHpos : 0 < H := (le_max_right _ _).trans hH
  by_contra hno
  push Not at hno
  have hbound := hH₀ H hH₀le X hno
  have hHpow : H^k ≤ H^4 := Nat.pow_le_pow_right hHpos hk
  have hpowpos : 0 < H^4 := pow_pos hHpos 4
  omega

/-- The remaining polynomial-height assertions start at degree five. -/
def PolynomialIntervalsFromFive : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∀ X : ℕ, X ≤ H^k →
    ∃ y : ℕ, X < y ∧ y ≤ X+H ∧ Squarefree y

theorem spec_iff_polynomial_intervals_from_five :
    TargetProp ↔ PolynomialIntervalsFromFive := by
  rw [spec_iff_polynomial_intervals]
  constructor
  · intro h k hk
    exact h k
  · intro h k
    by_cases hk : 5 ≤ k
    · exact h k hk
    · exact polynomial_intervals_le_four k (by omega)

theorem disproof_iff_empty_polynomial_intervals_from_five :
    ¬ TargetProp ↔
      ∃ k : ℕ, 5 ≤ k ∧ ∀ H₀ : ℕ, ∃ H : ℕ, H₀ ≤ H ∧
        ∃ X : ℕ, X ≤ H^k ∧ ∀ y : ℕ, X < y → y ≤ X+H → ¬Squarefree y := by
  rw [spec_iff_polynomial_intervals_from_five]
  unfold PolynomialIntervalsFromFive
  push Not
  rfl

/-- A disproof would force arbitrarily large polynomial-height intervals with
many distinct terms carrying prime-square witnesses above the interval length. -/
theorem disproof_implies_dense_large_prime_witnesses
    (hnot : ¬ TargetProp) :
    ∃ k : ℕ, 5 ≤ k ∧ ∀ H₀ : ℕ, ∃ H : ℕ, H₀ ≤ H ∧
      ∃ X : ℕ, X ≤ H^k ∧ (H:ℝ)/5 ≤ ((largePrimeTerms X H).card:ℝ) := by
  obtain ⟨k, hk, hgaps⟩ := disproof_iff_empty_polynomial_intervals_from_five.mp hnot
  obtain ⟨H₁, hforce⟩ := gap_forces_many_largePrimeTerms
  refine ⟨k, hk, fun H₀ => ?_⟩
  obtain ⟨H, hH, X, hX, hbad⟩ := hgaps (max H₀ H₁)
  have hH₀ : H₀ ≤ H := (le_max_left _ _).trans hH
  have hH₁ : H₁ ≤ H := (le_max_right _ _).trans hH
  exact ⟨H, hH₀, X, hX, hforce H hH₁ X hbad⟩

/-- A sufficient witness-distribution criterion for the remaining
polynomial-height range. It is not asserted to be necessary. -/
def LargePrimeTailSmallFromFive : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ H₀ : ℕ, ∀ H : ℕ, H₀ ≤ H → ∀ X : ℕ, X ≤ H^k →
    ((largePrimeTerms X H).card:ℝ) ≤ (H:ℝ)/16

theorem target_of_largePrimeTailSmallFromFive (hsmall : LargePrimeTailSmallFromFive) :
    TargetProp := by
  by_contra hnot
  obtain ⟨k, hk, hwitness⟩ := disproof_implies_dense_large_prime_witnesses hnot
  obtain ⟨H₀, hH₀⟩ := hsmall k hk
  obtain ⟨H, hH, X, hX, hmany⟩ := hwitness (max H₀ 1)
  have hH₀le : H₀ ≤ H := (le_max_left _ _).trans hH
  have hHpos : 0 < H := (le_max_right _ _).trans hH
  have hfew := hH₀ H hH₀le X hX
  have hHreal : (0:ℝ) < H := by exact_mod_cast hHpos
  linarith







end Independent208Quartic
