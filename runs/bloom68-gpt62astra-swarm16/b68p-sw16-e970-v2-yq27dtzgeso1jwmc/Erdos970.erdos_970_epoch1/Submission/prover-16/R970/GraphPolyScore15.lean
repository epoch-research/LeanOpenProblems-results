import Submission.R970.GraphPolyDefs15
import Submission.R970.Radial15

/-!
# A squared divisor score on a prime word

The raw polynomial uses a single constant row and one row per divisor and
site. When squaring, site requests are joined at each prime, including when
the two rows ask for different residues. For divisors of the CRT period, the
whole score is a radial score at a *single* shifted residue.
-/

noncomputable section
namespace Erdos970.GraphPoly
open Finset Erdos970.GraphSlope
open scoped Erdos970.GraphSlope

open scoped Classical in
/-- Count the matching sites in `[s,s+N)` separately for each divisor, with
its signed weight. The word supplies one residue per prime for all the tests. -/
def trialScore {S : Finset Nat.Primes} (N : ℕ) (s : ℤ) (A : Finset ℕ) (c : ℕ → ℝ)
    (w : Word S) : ℝ :=
  ∑ d ∈ A, c d * (((range N).filter fun j : ℕ => ∀ p : S, (p : ℕ) ∣ d →
    ((s + (j : ℤ) : ℤ) : ZMod (p : ℕ)) = w p).card : ℝ)

/-! ## Products of raw site observables -/

private theorem requests_union {S : Finset Nat.Primes} (J K : Sites) (w : Word S) :
    requests S (fun p => J p ∪ K p) w ↔ requests S J w ∧ requests S K w := by
  constructor
  · intro h
    exact ⟨fun p j hj => h p j (mem_union_left _ hj),
      fun p j hj => h p j (mem_union_right _ hj)⟩
  · rintro ⟨hJ, hK⟩ p j hj
    exact (mem_union.mp hj).elim (hJ p j) (hK p j)

private theorem atom_union {S : Finset Nat.Primes} (J K : Sites) (w : Word S) :
    atom S (fun p => J p ∪ K p) w = atom S J w * atom S K w := by
  classical
  simp only [atom, requests_union, ite_zero_mul_ite_zero, one_mul]

/-- Multiply the coefficients and impose *both* rows' requests. -/
def Raw.prod {S : Finset Nat.Primes} (F G : Raw S) : Raw S where
  idx := F.idx × G.idx
  coeff i := F.coeff i.1 * G.coeff i.2
  loc i p := F.loc i.1 p ∪ G.loc i.2 p

@[simp] theorem Raw.eval_prod {S : Finset Nat.Primes} (F G : Raw S) (w : Word S) :
    (F.prod G).eval w = F.eval w * G.eval w := by
  classical
  change (∑ i : F.idx × G.idx, (F.coeff i.1 * G.coeff i.2) *
    atom S (fun p => F.loc i.1 p ∪ G.loc i.2 p) w) = _
  rw [Fintype.sum_prod_type]
  simp only [Raw.eval, atom_union, sum_mul_sum]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  ring

@[simp] theorem Raw.cost_prod {S : Finset Nat.Primes} (F G : Raw S) :
    (F.prod G).cost = F.cost * G.cost := by
  change (∑ i : F.idx × G.idx, |F.coeff i.1 * G.coeff i.2|) = _
  rw [Fintype.sum_prod_type]
  simp only [Raw.cost, abs_mul, sum_mul_sum]

/-- The requests for the single site `t` at all primes dividing `d`. -/
def divisorSites (d : ℕ) (t : ℤ) : Sites := fun p =>
  if (p : ℕ) ∣ d then {t} else ∅

@[simp] theorem requests_divisorSites {S : Finset Nat.Primes} (d : ℕ) (t : ℤ) (w : Word S) :
    requests S (divisorSites d t) w ↔ ∀ p : S, (p : ℕ) ∣ d → (t : ZMod (p : ℕ)) = w p := by
  constructor
  · intro h p hp
    exact h p t (by simp [divisorSites, hp])
  · intro h p j hj
    by_cases hp : (p : ℕ) ∣ d
    · obtain rfl : j = t := by simpa [divisorSites, hp] using hj
      exact h p hp
    · simp [divisorSites, hp] at hj

/-- The untested constant row subtracts the exact radial main term. -/
def rawCentered {S : Finset Nat.Primes} (N : ℕ) (s : ℤ) (A : Finset ℕ) (c : ℕ → ℝ) : Raw S where
  idx := Option (A × Fin N)
  coeff
    | none => -Radial.main N A c
    | some i => c i.1
  loc
    | none => fun _ => ∅
    | some i => divisorSites i.1 (s + (i.2.val : ℤ))

private theorem atom_empty {S : Finset Nat.Primes} (w : Word S) :
    atom S (fun _ => ∅) w = 1 := by simp [atom, requests]

@[simp] theorem rawCentered_eval {S : Finset Nat.Primes} (N : ℕ) (s : ℤ) (A : Finset ℕ)
    (c : ℕ → ℝ) (w : Word S) :
    (rawCentered N s A c).eval w = trialScore N s A c w - Radial.main N A c := by
  classical
  change (∑ i : Option (A × Fin N), (rawCentered (S := S) N s A c).coeff i *
    atom S ((rawCentered (S := S) N s A c).loc i) w) = _
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [rawCentered,
    atom_empty, mul_one, trialScore, sub_eq_add_neg, add_comm (-Radial.main N A c)]
  congr 1
  rw [← sum_coe_sort A]
  apply sum_congr rfl; intro d _
  rw [← mul_sum]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun j => atom S (divisorSites (d : ℕ) (s + (j : ℤ))) w)]
  simp only [atom, requests_divisorSites, sum_boole]

/-- The full, untruncated square of the centered score. -/
def rawSquared {S : Finset Nat.Primes} (N : ℕ) (s : ℤ) (A : Finset ℕ) (c : ℕ → ℝ) : Raw S :=
  (rawCentered N s A c).prod (rawCentered N s A c)

@[simp] theorem rawSquared_eval {S : Finset Nat.Primes} (N : ℕ) (s : ℤ) (A : Finset ℕ)
    (c : ℕ → ℝ) (w : Word S) :
    (rawSquared N s A c).eval w = (trialScore N s A c w - Radial.main N A c)^2 := by
  simp only [rawSquared, Raw.eval_prod, rawCentered_eval, sq]

/-- Exact coefficient mass before squaring, with no divisibility hypotheses. -/
theorem rawCentered_cost {S : Finset Nat.Primes} (N : ℕ) (s : ℤ) (A : Finset ℕ) (c : ℕ → ℝ) :
    (rawCentered (S := S) N s A c).cost = |Radial.main N A c| + ∑ d ∈ A, (N : ℝ) * |c d| := by
  change (∑ i : Option (A × Fin N), |(rawCentered (S := S) N s A c).coeff i|) = _
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [rawCentered, abs_neg,
    sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← sum_coe_sort A]

/-- Explicit raw mass bound. Only positivity of the supported divisors and
the pointwise coefficient bound are used; there is no CRT assumption here. -/
theorem rawSquared_cost {S : Finset Nat.Primes} (N : ℕ) (s : ℤ) (A : Finset ℕ) (c : ℕ → ℝ)
    {C : ℝ} (hd : ∀ d ∈ A, 0 < d) (hc : ∀ d ∈ A, |c d| ≤ C) :
    (rawSquared (S := S) N s A c).cost ≤ (C * A.card * ((N : ℝ) + N))^2 := by
  have habs : |Radial.main N A c| ≤ ∑ _d ∈ A, (N : ℝ) * C := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun d hm => ?_)
    have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd d hm
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (N : ℝ)/d), mul_comm]
    exact mul_le_mul (div_le_self (Nat.cast_nonneg _) hd') (hc d hm) (abs_nonneg _)
      (Nat.cast_nonneg _)
  have hrows : (∑ d ∈ A, (N : ℝ) * |c d|) ≤ ∑ _d ∈ A, (N : ℝ) * C :=
    sum_le_sum fun d hm => mul_le_mul_of_nonneg_left (hc d hm) (Nat.cast_nonneg _)
  rw [rawSquared, Raw.cost_prod, ← sq]
  apply pow_le_pow_left₀ (Raw.cost_nonneg _) _ 2
  rw [rawCentered_cost]
  calc
    _ ≤ _ := add_le_add habs hrows
    _ = _ := by simp only [sum_const, nsmul_eq_mul]; ring

/-! ## Factorization inside the CRT period -/

/-- Each prime appears exactly once in `period S`. -/
theorem period_squarefree (S : Finset Nat.Primes) : Squarefree (period S) := by
  rw [period_eq]
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p _ q _ hpq => ?_)
    fun p _ => p.2.prime.squarefree
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes p.2 q.2).mpr
    (fun h => hpq (Subtype.ext h)))

private theorem prod_image_primes (S : Finset Nat.Primes) :
    (∏ p ∈ S.image (fun q : Nat.Primes => (q : ℕ)), p) = period S := by
  rw [period_eq]
  exact prod_image (f := fun n : ℕ => n) (g := fun q : Nat.Primes => (q : ℕ))
    Nat.Primes.coe_nat_injective.injOn

theorem primeFactors_period (S : Finset Nat.Primes) :
    (period S).primeFactors = S.image (fun p : Nat.Primes => (p : ℕ)) := by
  rw [← prod_image_primes]
  apply Nat.primeFactors_prod
  intro n hn
  obtain ⟨p, _, rfl⟩ := mem_image.mp hn
  exact p.2

/-- No factorization side condition is needed on a divisor of the period. -/
theorem period_filter_dvd_eq {S : Finset Nat.Primes} {d : ℕ} (hd : d ∣ period S) :
    period (S.filter fun p : Nat.Primes => (p : ℕ) ∣ d) = d := by
  have h := Nat.primeFactors_filter_dvd_of_dvd (NeZero.ne (period S)) hd
  rw [primeFactors_period, filter_image] at h
  rw [← prod_image_primes, h]
  exact Nat.prod_primeFactors_of_squarefree ((period_squarefree S).squarefree_of_dvd hd)

/-- Agreement on precisely the primes dividing `d` is congruence modulo `d`. -/
theorem modEq_iff_prime_casts {S : Finset Nat.Primes} {d : ℕ} (hd : d ∣ period S) (j a : ℕ) :
    j ≡ a [MOD d] ↔ ∀ p : S, (p : ℕ) ∣ d → (j : ZMod (p : ℕ)) = (a : ZMod (p : ℕ)) := by
  constructor
  · exact fun h p hp => (ZMod.natCast_eq_natCast_iff ..).mpr (h.of_dvd hp)
  · intro h
    let T := S.filter fun p : Nat.Primes => (p : ℕ) ∣ d
    have hT : period T = d := period_filter_dvd_eq hd
    rw [← hT, ← ZMod.natCast_eq_natCast_iff]
    apply (crt T).injective
    funext p
    have hf := mem_filter.mp p.property
    simpa only [map_natCast, Pi.natCast_apply] using h ⟨p.val, hf.1⟩ hf.2

/-! ## The single translated sampling residue -/

/-- Subtract the shift in `ZMod`, *then* take the least nonnegative
representative. This is a bijection even for negative `s` and the empty word. -/
def shiftedCRT (S : Finset Nat.Primes) (s : ℤ) : Word S ≃ Fin (period S) where
  toFun w := ⟨((crt S).symm w - (s : ZMod (period S))).val, ZMod.val_lt _⟩
  invFun i := crt S ((s + (i.val : ℤ) : ℤ) : ZMod (period S))
  left_inv w := by simp
  right_inv i := by
    apply Fin.ext
    simp [ZMod.val_natCast_of_lt i.isLt]

/-- Encoding `s+a` as a word makes every divisor test count the radial
class of `a`. No sign restriction is imposed on the starting site `s`. -/
theorem trialScore_shifted_crt {S : Finset Nat.Primes} (N : ℕ) (s : ℤ) (A : Finset ℕ)
    (c : ℕ → ℝ) (hd : ∀ d ∈ A, d ∣ period S) (a : ℕ) :
    trialScore N s A c (crt S ((s + (a : ℤ) : ℤ) : ZMod (period S))) =
      Radial.score N A c a := by
  classical
  unfold trialScore Radial.score
  apply sum_congr rfl; intro d hm
  have h (j : ℕ) :
      (∀ p : S, (p : ℕ) ∣ d → ((s + (j : ℤ) : ℤ) : ZMod (p : ℕ)) =
        crt S ((s + (a : ℤ) : ℤ) : ZMod (period S)) p) ↔ j ≡ a [MOD d] := by
    simp only [crt_int]
    simp only [Int.cast_add, Int.cast_natCast, add_right_inj]
    exact (modEq_iff_prime_casts (hd d hm) j a).symm
  rw [Radial.hits, filter_congr (fun j _ => h j)]

/-- Pointwise identification on *every* word. The same residue is used for
all divisors and all sites; in particular no independence assumption is used. -/
theorem trialScore_eq_score {S : Finset Nat.Primes} (N : ℕ) (s : ℤ) (A : Finset ℕ)
    (c : ℕ → ℝ) (hd : ∀ d ∈ A, d ∣ period S) (w : Word S) :
    trialScore N s A c w = Radial.score N A c (((crt S).symm w - (s : ZMod (period S))).val) := by
  calc
    _ = trialScore N s A c ((shiftedCRT S s).symm (shiftedCRT S s w)) := by
      rw [Equiv.symm_apply_apply]
    _ = _ := trialScore_shifted_crt N s A c hd (shiftedCRT S s w).val

/-- Equality in distribution under the finite uniform mean, stated for any
real-valued function of the score. -/
theorem mean_trialScore_comp {S : Finset Nat.Primes} (N : ℕ) (s : ℤ) (A : Finset ℕ)
    (c : ℕ → ℝ) (hd : ∀ d ∈ A, d ∣ period S) (f : ℝ → ℝ) :
    mean S (fun w => f (trialScore N s A c w)) =
      (∑ a ∈ range (period S), f (Radial.score N A c a)) / (period S : ℝ) := by
  unfold mean
  congr 1
  simp_rw [trialScore_eq_score N s A c hd]
  exact ((shiftedCRT S s).sum_comp (fun a => f (Radial.score N A c a.val))).trans
    (Fin.sum_univ_eq_sum_range (fun a => f (Radial.score N A c a)) _)

/-- The word score's exact mean, including signed coefficients. -/
theorem mean_trialScore {S : Finset Nat.Primes} (N : ℕ) (s : ℤ) (A : Finset ℕ)
    (c : ℕ → ℝ) (hd : ∀ d ∈ A, d ∣ period S) :
    mean S (trialScore N s A c) = Radial.main N A c :=
  (mean_trialScore_comp N s A c hd id).trans <| Radial.score_mean c (NeZero.pos _) fun d hm =>
    ⟨Nat.pos_of_dvd_of_pos (hd d hm) (NeZero.pos _), hd d hm⟩

/-- Exact equality with the complete-period radial variance. -/
theorem mean_rawSquared_eq {S : Finset Nat.Primes} (N : ℕ) (s : ℤ) (A : Finset ℕ)
    (c : ℕ → ℝ) (hd : ∀ d ∈ A, d ∣ period S) :
    mean S (rawSquared N s A c).eval = (∑ a ∈ range (period S),
      (Radial.score N A c a - Radial.main N A c)^2) / (period S : ℝ) :=
  (congrArg (mean S) (funext (rawSquared_eval N s A c))).trans
    (mean_trialScore_comp N s A c hd fun x => (x - Radial.main N A c)^2)

/-- Constant-one whole-word variance bound for arbitrary supported divisors.
For nonempty `A`, the hypotheses already force `0 < D` and `0 ≤ C`. -/
theorem mean_rawSquared_le {S : Finset Nat.Primes} (N : ℕ) (s : ℤ) (A : Finset ℕ)
    (c : ℕ → ℝ) {D : ℕ} {C : ℝ} (hA : A ⊆ Icc 1 D) (hd : ∀ d ∈ A, d ∣ period S)
    (hc : ∀ d ∈ A, |c d| ≤ C) :
    mean S (rawSquared N s A c).eval ≤ C^2 * N * (1 + Real.log D)^3 := by
  rw [mean_rawSquared_eq N s A c hd]
  rcases A.eq_empty_or_nonempty with rfl | ⟨d, hm⟩
  · simp only [Radial.score, Radial.main, sum_empty, sub_self, zero_pow (by decide : 2 ≠ 0),
      sum_const_zero, zero_div]
    positivity
  · have h := mem_Icc.mp (hA hm)
    exact Radial.variance_score_le A c (h.1.trans h.2) (NeZero.pos _) hA hd
      ((abs_nonneg _).trans (hc d hm)) hc

#print axioms rawSquared_eval
#print axioms rawSquared_cost
#print axioms period_filter_dvd_eq
#print axioms trialScore_eq_score
#print axioms mean_trialScore_comp
#print axioms mean_trialScore
#print axioms mean_rawSquared_eq
#print axioms mean_rawSquared_le

end Erdos970.GraphPoly
