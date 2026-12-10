import Submission.Proof.CriticalCap

/-! # Transfer at the second-order square-root threshold

The square-height deficit is compared to the *ratio* between the side and
the original prime-count budget. Thus a bounded additive allowance in the
critical lower bound is harmless. The crop version retains the original
full-cover condition as well as a simultaneous deficit on every crop.
-/

namespace Erdos970.Research.Brun.Sharp
open Finset

/-- No coprime site for the stated modulus on an interval of `m` integers. -/
def Covered (n : ℕ) (a : ℤ) (m : ℕ) : Prop := ∀ i : ℕ, i < m → ¬ (a+i).natAbs.Coprime n

private theorem no_liv_of_covered {n x : ℕ} (hn : 0 < n) {a : ℤ} (hh : Covered n a (x^2)) :
    poolHeight x a n.primeFactors = 0 := by
  have he : liv n.primeFactors 1 a (x^2) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    obtain ⟨hI, -, hav⟩ := mem_filter.mp hv
    obtain ⟨hlo, hhi⟩ := mem_Ico.mp hI
    have hv' : (↑((v - a).toNat) : ℤ) = v-a := Int.toNat_of_nonneg (by omega)
    have hbad := hh (v-a).toNat (by omega)
    rw [hv', add_sub_cancel] at hbad
    obtain ⟨p,hp,hd,hpn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hbad
    exact hav _ (hp.mem_primeFactors hpn hn.ne') hd
  simp [poolHeight, he]

private theorem covered_crop {a : ℤ} {n j m l : ℕ} (h : Covered n a m) (hj : j+l ≤ m) :
    Covered n (a+j) l := by
  intro i hi
  simpa only [Nat.cast_add, add_assoc] using h (j+i) (by omega)

/-- A large square covered using only `k` labels has a deficit of at least
`log D` minus an absolute constant, when its side is at least `D*k`.
The bound is simultaneous in the modulus, the starting site and the side. -/
theorem covered_deficit {D k x n : ℕ} (hD : 0 < D) (_hk : 0 < k) (hx : 1 < x)
    (hside : D*k ≤ x) (hlarge : (D:ℝ) ≤ Real.log x) (hn : 0 < n) (hc : n.primeFactors.card ≤ k)
    (a : ℤ) (h : Covered n a (x^2)) :
    squareHeight x a ≤ Real.log (Real.log x) - Real.log D + (Real.log 4 + 134) := by
  let t := n.primeFactors.filter (fun p => x < p)
  have ht : t.card ≤ k := (card_filter_le ..).trans hc
  have hkx : k ≤ x := (Nat.le_mul_of_pos_left k hD).trans hside
  have hD' : 0 < (D:ℝ) := by exact_mod_cast hD
  have hxR : 0 < (x:ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hL := hD'.trans_le hlarge
  have hts : (t.card:ℝ)*D ≤ x := by exact_mod_cast ((Nat.mul_le_mul_right D ht).trans (by rwa [Nat.mul_comm k D]))
  have hratio : max 1 ((t.card:ℝ)*Real.log x/x) ≤ Real.log x/D := by
    apply max_le ((one_le_div hD').mpr hlarge)
    apply (div_le_div_iff₀ hxR hD').mpr
    linarith only [mul_le_mul_of_nonneg_right hts hL.le]
  have hlog := Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left ..)) hratio
  rw [Real.log_div hL.ne' hD'.ne'] at hlog
  have hcap := square_completion (fun _ => Nat.prime_of_mem_primeFactors) hx (ht.trans hkx) a
  rw [no_liv_of_covered hn h, zero_add] at hcap
  exact hcap.trans (add_le_add hlog (le_refl _))

/-- From unbounded length-to-`k²` ratio one may demand any lower bound on the
budget itself, while preserving actual full coverage at a specified side. -/
private theorem big_cover_of_not_quadratic
    (h : ¬ ∃ C > (0:ℝ), ∀ k : ℕ, 0 < k → (uniformLength k:ℝ) ≤ C*k^2) (C K : ℕ) :
    ∃ k : ℕ, K < k ∧ 0 < k ∧ ∃ n : ℕ, 0 < n ∧ n.primeFactors.card ≤ k ∧ ∃ a : ℤ,
      Covered n a ((C*k)^2) := by
  let M := (K+1)*primorial K
  let B := max (C^2) (M+1)
  have hB : 0 < B := (Nat.zero_lt_succ M).trans_le (le_max_right ..)
  obtain ⟨k, hk, hbad⟩ := not_quadratic_iff_bad.mp h _ hB
  have hlarge : K < k := by
    by_contra! hsmall
    apply hbad
    apply bound_mono_length (bound_antitone_count hsmall (bound_primorial_length K))
    change M ≤ B*k^2
    exact (Nat.le_succ M).trans ((le_max_right ..).trans (Nat.le_mul_of_pos_right B (pow_pos hk 2)))
  unfold IntervalBound at hbad
  push Not at hbad
  obtain ⟨n,hn,hc,a,hmiss⟩ := hbad
  refine ⟨k,hlarge,hk,n,hn,hc,a,fun i hi => hmiss _ (hi.trans_le ?_)⟩
  rw [mul_pow]
  exact Nat.mul_le_mul_right _ (le_max_left ..)

/-- Exact disproof quantifiers with square crops. Sparsity without the full
cover is not a disproof, and a single isolated gap is insufficient. -/
theorem not_quadratic_iff_critical_crops :
    (¬ ∃ C > (0:ℝ), ∀ k : ℕ, 0 < k → (uniformLength k:ℝ) ≤ C*k^2) ↔
      ∀ B : ℝ, ∃ D : ℕ, 0 < D ∧ ∀ C : ℕ, D ≤ C → ∀ K : ℕ,
        ∃ k : ℕ, K < k ∧ 0 < k ∧ ∃ n : ℕ, 0 < n ∧ n.primeFactors.card ≤ k ∧ ∃ a : ℤ,
          Covered n a ((C*k)^2) ∧ ∀ x j : ℕ, D*k ≤ x → j+x^2 ≤ (C*k)^2 →
            squareHeight x (a+j) < Real.log (Real.log x) - B := by
  constructor
  · intro h B
    obtain ⟨D, hD⟩ := exists_nat_gt (Real.exp (B+(Real.log 4+134)))
    have hD' := (Real.exp_pos _).trans hD
    have hlogD := (Real.lt_log_iff_exp_lt hD').mpr hD
    have hDN : 0 < D := by exact_mod_cast hD'
    refine ⟨D, hDN, fun C _ K => ?_⟩
    obtain ⟨K₁, h₁⟩ := exists_nat_gt (Real.exp (D:ℝ))
    obtain ⟨k, hkK, hk, n, hn, hc, a, hh⟩ := big_cover_of_not_quadratic h C (max K (K₁+1))
    refine ⟨k,(le_max_left ..).trans_lt hkK,hk,n,hn,hc,a,hh,?_⟩
    intro x j hx hj
    have hkx := (Nat.le_mul_of_pos_left k hDN).trans hx
    have hxs : 1 < x := by have := le_max_right K (K₁+1); omega
    have heK : Real.exp (D:ℝ) < x := h₁.trans_le (by exact_mod_cast (show K₁ ≤ x from
      (Nat.le_succ K₁).trans ((le_max_right ..).trans (hkK.le.trans hkx))))
    have hxlog := (Real.lt_log_iff_exp_lt (by exact_mod_cast (show 0 < x by omega))).mpr heK
    linarith only [covered_deficit hDN hk hxs hx hxlog.le hn hc _ (covered_crop hh hj), hlogD]
  · intro hall
    apply not_quadratic_iff_bad.mpr
    intro A _
    obtain ⟨D, -, hD⟩ := hall 0
    let C := max D A
    obtain ⟨k, -, hk, n, hn, hc, a, hh, -⟩ := hD C (le_max_left ..) 0
    refine ⟨k,hk,fun hbound => ?_⟩
    obtain ⟨i, hi, hcop⟩ := hbound _ hn hc a
    have hAC : A ≤ C^2 := (le_max_right ..).trans (Nat.le_self_pow (by decide : 2 ≠ 0) C)
    apply hh i _ hcop
    rw [mul_pow]
    exact hi.trans_le (Nat.mul_le_mul_right _ hAC)

/-- A matched, bounded-additive-error lower bound on *all* sufficiently large
critical squares would settle the uniform problem. No uniform lower bound of
this kind is assumed in the finite or contrapositive results above. -/
theorem quadratic_of_critical_lower
    (lower : ∃ B : ℝ, ∃ K : ℕ, ∀ x : ℕ, K ≤ x → ∀ a : ℤ,
      Real.log (Real.log x) - B ≤ squareHeight x a) :
    ∃ C > (0:ℝ), ∀ k : ℕ, 0 < k → (uniformLength k:ℝ) ≤ C*k^2 := by
  by_contra hn
  obtain ⟨B,K,hlo⟩ := lower
  obtain ⟨D,hD,hh⟩ := not_quadratic_iff_critical_crops.mp hn B
  obtain ⟨k,hk,-,n,-,-,a,-,hcrop⟩ := hh D le_rfl K
  have hKD : K ≤ D*k := hk.le.trans (Nat.le_mul_of_pos_left k hD)
  exact not_lt_of_ge (hlo _ hKD (a+0)) (hcrop (D*k) 0 le_rfl (by simp))

end Erdos970.Research.Brun.Sharp
