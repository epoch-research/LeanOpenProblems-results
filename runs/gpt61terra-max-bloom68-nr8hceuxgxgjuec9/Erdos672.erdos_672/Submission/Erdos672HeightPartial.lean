import Mathlib.Data.Nat.Squarefree
import Mathlib.Algebra.BigOperators.Ring.Nat
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.NumberTheory.Primorial
import Mathlib.Tactic

/-!
# A height lemma and squarefree cores for Erdős 672

This file formalizes the two-squareclass spacing argument from
`Erdos672Deletion.md`.  The height estimate requires only two terms with a
common square coefficient: no coprimality or square-product hypothesis is
needed.  We also provide a squarefree core obtained from Mathlib's natural
decomposition, and prove prime support, parity, and product-budget bounds.
The repeated-core assertion and height bound are established for primitive
square products when `5 ≤ k ≤ 200`, including the exceptional length eight.
The corresponding unrestricted all-length assertion is **not** proved here.
-/

open scoped BigOperators

namespace Erdos672HeightPartial

/-- If two terms of an increasing natural-number AP have the same square
coefficient, their index gap controls the height of the *earlier term*.
The coefficient is not required to be squarefree. -/
theorem earlier_term_height_of_same_squareclass
    {n d i j a x y : ℕ} (hn : 0 < n) (hd : 0 < d) (hij : i < j)
    (hi : n + i*d = a*x^2) (hj : n + j*d = a*y^2) :
    4*(n+i*d) < ((j-i)*d)^2 := by
  have hterm : n+i*d < n+j*d :=
    Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hij hd) n
  have ha : 0 < a := by
    by_contra h
    have : a = 0 := by omega
    simp [this] at hi
    omega
  have hsq : x^2 < y^2 := (Nat.mul_lt_mul_left ha).mp (by simpa [hi, hj] using hterm)
  have hxy : x < y := (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp hsq
  have hspacing : x^2 + 2*x < y^2 := by
    have h := Nat.pow_le_pow_left (show x+1 ≤ y by omega) 2
    nlinarith
  have hspacing' := Nat.mul_lt_mul_of_pos_left hspacing ha
  have hdecomp : n+j*d = (n+i*d)+(j-i)*d := by
    have hindex : i + (j-i) = j := Nat.add_sub_of_le (Nat.le_of_lt hij)
    calc
      n+j*d = n+(i+(j-i))*d := by rw [hindex]
      _ = (n+i*d)+(j-i)*d := by ring
  have hgap : 2*a*x < (j-i)*d := by
    nlinarith [hi, hj, hdecomp, hspacing']
  have hearlier : n+i*d ≤ (a*x)^2 := by
    rw [hi, mul_pow]
    exact Nat.mul_le_mul_right (x^2) (Nat.le_self_pow (by decide : 2 ≠ 0) a)
  have hfour : 4*(n+i*d) ≤ (2*a*x)^2 := by
    calc
      4*(n+i*d) ≤ 4*(a*x)^2 := Nat.mul_le_mul_left 4 hearlier
      _ = (2*a*x)^2 := by ring
  exact hfour.trans_lt (Nat.pow_lt_pow_left hgap (by decide))

/-- The stated height bound follows from any two such terms before index `k`.
This is independent of primitivity and of the product of the progression. -/
theorem height_of_same_squareclass
    {n d i j k a x y : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hij : i < j) (hjk : j < k)
    (hi : n+i*d = a*x^2) (hj : n+j*d = a*y^2) :
    4*n < (k-1)^2*d^2 := by
  have hgap := earlier_term_height_of_same_squareclass hn hd hij hi hj
  have hindex : j-i ≤ k-1 := by omega
  have hbound : ((j-i)*d)^2 ≤ ((k-1)*d)^2 :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_right d hindex) 2
  calc
    4*n ≤ 4*(n+i*d) := by nlinarith
    _ < ((j-i)*d)^2 := hgap
    _ ≤ ((k-1)*d)^2 := hbound
    _ = (k-1)^2*d^2 := by ring

/-- A natural squarefree core, chosen from Mathlib's squarefree decomposition.
At zero the chosen squarefree core need not be unique; all uniqueness and
factorization results below are stated for nonzero inputs. -/
noncomputable def squarefreeCore (m : ℕ) : ℕ :=
  Classical.choose (Nat.sq_mul_squarefree m)

/-- The accompanying square-root factor. -/
noncomputable def squarePart (m : ℕ) : ℕ :=
  Classical.choose (Classical.choose_spec (Nat.sq_mul_squarefree m))

/-- The selected core is squarefree for every input. -/
theorem squarefreeCore_squarefree (m : ℕ) : Squarefree (squarefreeCore m) :=
  (Classical.choose_spec (Classical.choose_spec (Nat.sq_mul_squarefree m))).2

/-- The chosen core times the square of the chosen factor gives the input. -/
theorem squarefreeCore_mul_squarePart (m : ℕ) :
    m = squarefreeCore m * (squarePart m)^2 := by
  have h : (squarePart m)^2 * squarefreeCore m = m :=
    (Classical.choose_spec (Classical.choose_spec (Nat.sq_mul_squarefree m))).1
  exact h.symm.trans (Nat.mul_comm _ _)

/-- In any squarefree-times-square decomposition of a nonzero natural
number, the core's exponent at `p` is the input exponent modulo two. -/
theorem factorization_of_squarefree_decomposition {m a x : ℕ}
    (hm : m ≠ 0) (ha : Squarefree a) (h : m = a*x^2) (p : ℕ) :
    a.factorization p = m.factorization p % 2 := by
  have hx : x ≠ 0 := by
    intro hx
    apply hm
    simpa [hx] using h
  have he := ha.natFactorization_le_one p
  rw [h, Nat.factorization_mul ha.ne_zero (pow_ne_zero 2 hx), Finsupp.add_apply,
    Nat.factorization_pow, Finsupp.smul_apply, nsmul_eq_mul]
  omega

/-- The selected core has exactly the odd-exponent part of the factorization. -/
theorem squarefreeCore_factorization {m : ℕ} (hm : m ≠ 0) (p : ℕ) :
    (squarefreeCore m).factorization p = m.factorization p % 2 :=
  factorization_of_squarefree_decomposition hm (squarefreeCore_squarefree m)
    (squarefreeCore_mul_squarePart m) p

/-- A squarefree coefficient in any nonzero square decomposition is the
selected core; in particular the choice of decomposition does not matter. -/
theorem squarefreeCore_unique {m a x : ℕ} (hm : m ≠ 0)
    (ha : Squarefree a) (h : m = a*x^2) : squarefreeCore m = a := by
  apply Nat.eq_of_factorization_eq (squarefreeCore_squarefree m).ne_zero ha.ne_zero
  intro p
  rw [squarefreeCore_factorization hm, factorization_of_squarefree_decomposition hm ha h]

/-- For a prime `p`, divisibility of a core means odd multiplicity in the
original nonzero number. -/
theorem prime_dvd_squarefreeCore_iff {m p : ℕ} (hm : m ≠ 0) (hp : p.Prime) :
    p ∣ squarefreeCore m ↔ Odd (m.factorization p) := by
  rw [Nat.odd_iff, ← squarefreeCore_factorization hm,
    hp.dvd_iff_one_le_factorization (squarefreeCore_squarefree m).ne_zero]
  have h := (squarefreeCore_squarefree m).natFactorization_le_one p
  omega

/-- Equal squarefree cores among two terms imply the height bound. -/
theorem height_of_equal_squarefreeCore
    {n d i j k : ℕ} (hn : 0 < n) (hd : 0 < d)
    (hij : i < j) (hjk : j < k)
    (heq : squarefreeCore (n+i*d) = squarefreeCore (n+j*d)) :
    4*n < (k-1)^2*d^2 := by
  apply height_of_same_squareclass hn hd hij hjk
    (squarefreeCore_mul_squarePart (n+i*d))
  simpa [← heq] using squarefreeCore_mul_squarePart (n+j*d)

/-- The selected squarefree core divides the original number, even at zero. -/
theorem squarefreeCore_dvd (m : ℕ) : squarefreeCore m ∣ m :=
  ⟨(squarePart m)^2, squarefreeCore_mul_squarePart m⟩

/-- For any nonzero finite family whose product is a square, the number of
cores divisible by a given prime is even.  This is not specific to APs and
does not use primitivity. -/
theorem squarefreeCore_frequency_even {α : Type*} (s : Finset α) (f : α → ℕ)
    (hf : ∀ i ∈ s, f i ≠ 0) {q p : ℕ} (hp : p.Prime)
    (hprod : (∏ i ∈ s, f i) = q^2) :
    Even ((s.filter fun i => p ∣ squarefreeCore (f i)).card) := by
  classical
  have hsum : Even (∑ i ∈ s, (f i).factorization p) := by
    rw [← Nat.factorization_prod_apply hf, hprod, Nat.even_iff,
      Nat.factorization_pow, Finsupp.smul_apply]
    simp
  have hcount := (Finset.even_sum_iff_even_card_odd
    (fun i => (f i).factorization p)).mp hsum
  have hfilter : (s.filter fun i => Odd ((f i).factorization p)) =
      (s.filter fun i => p ∣ squarefreeCore (f i)) := by
    apply Finset.filter_congr
    intro i hi
    exact (prime_dvd_squarefreeCore_iff (hf i hi) hp).symm
  simpa only [hfilter] using hcount

/-- In a nonzero square product, a prime dividing one core also divides a
second core at a different index. -/
theorem prime_dvd_another_squarefreeCore {α : Type*} [DecidableEq α]
    (s : Finset α) (f : α → ℕ) (hf : ∀ i ∈ s, f i ≠ 0)
    {q p : ℕ} (hp : p.Prime) (hprod : (∏ i ∈ s, f i) = q^2)
    {i : α} (hi : i ∈ s) (hpi : p ∣ squarefreeCore (f i)) :
    ∃ j ∈ s, j ≠ i ∧ p ∣ squarefreeCore (f j) := by
  classical
  by_contra hnone
  push Not at hnone
  have hsingle : (s.filter fun j => p ∣ squarefreeCore (f j)) = {i} := by
    apply Finset.eq_singleton_iff_unique_mem.mpr
    refine ⟨Finset.mem_filter.mpr ⟨hi, hpi⟩, ?_⟩
    intro j hj
    obtain ⟨hjs, hpj⟩ := Finset.mem_filter.mp hj
    by_contra hji
    exact hnone j hjs hji hpj
  have heven := squarefreeCore_frequency_even s f hf hp hprod
  rw [hsingle] at heven
  norm_num at heven

/-- A prime dividing a term of a primitive AP cannot divide its difference. -/
theorem prime_not_dvd_step_of_dvd_term {n d i p : ℕ}
    (hcop : n.gcd d = 1) (hp : p.Prime) (hpi : p ∣ n+i*d) : ¬p ∣ d := by
  intro hpd
  have hpmul : p ∣ i*d := dvd_mul_of_dvd_right hpd i
  have hpn : p ∣ n := by
    have h := Nat.dvd_sub hpi hpmul
    simpa using h
  have hpone : p ∣ 1 := by
    rw [← hcop]
    exact Nat.dvd_gcd hpn hpd
  exact hp.not_dvd_one hpone

/-- A common prime divisor of two terms of a primitive AP divides their
index difference.  The indices need not be bounded by the AP length. -/
theorem prime_dvd_index_sub_of_dvd_terms {n d i j p : ℕ}
    (hcop : n.gcd d = 1) (hp : p.Prime)
    (hpi : p ∣ n+i*d) (hpj : p ∣ n+j*d) : p ∣ j-i := by
  have hpnd := prime_not_dvd_step_of_dvd_term hcop hp hpi
  have hdiff : p ∣ (j-i)*d := by
    have h := Nat.dvd_sub hpj hpi
    simpa only [Nat.add_sub_add_left, Nat.sub_mul] using h
  exact (hp.dvd_mul.mp hdiff).resolve_right hpnd

/-- A prime at least the length of a primitive AP can divide at most one
term of its length-`k` prefix. -/
theorem large_prime_dvd_terms_eq {n d i j k p : ℕ}
    (hcop : n.gcd d = 1) (hp : p.Prime) (hpk : k ≤ p)
    (hi : i < k) (hj : j < k) (hpi : p ∣ n+i*d) (hpj : p ∣ n+j*d) :
    i = j := by
  rcases le_total i j with hij | hji
  · by_contra hne
    have hdvd := prime_dvd_index_sub_of_dvd_terms hcop hp hpi hpj
    have hle := Nat.le_of_dvd (show 0 < j-i by omega) hdvd
    omega
  · by_contra hne
    have hdvd := prime_dvd_index_sub_of_dvd_terms hcop hp hpj hpi
    have hle := Nat.le_of_dvd (show 0 < i-j by omega) hdvd
    omega

/-- In a primitive square-product AP, every prime in any term's squarefree
core is smaller than `k` and does not divide the common difference. -/
theorem squarefreeCore_prime_support {n d k i p q : ℕ}
    (hn : 0 < n) (hcop : n.gcd d = 1) (hi : i < k) (hp : p.Prime)
    (hprod : (∏ j ∈ Finset.range k, (n+j*d)) = q^2)
    (hpi : p ∣ squarefreeCore (n+i*d)) : p < k ∧ ¬p ∣ d := by
  have hpterm : p ∣ n+i*d := hpi.trans (squarefreeCore_dvd _)
  refine ⟨?_, prime_not_dvd_step_of_dvd_term hcop hp hpterm⟩
  have hf : ∀ j ∈ Finset.range k, n+j*d ≠ 0 := by
    intro j _
    omega
  obtain ⟨j, hj, hji, hpj⟩ := prime_dvd_another_squarefreeCore
    (Finset.range k) (fun j => n+j*d) hf hp hprod (Finset.mem_range.mpr hi) hpi
  have hpjterm : p ∣ n+j*d := hpj.trans (squarefreeCore_dvd _)
  by_contra hnot
  have hpk : k ≤ p := by omega
  have heq := large_prime_dvd_terms_eq hcop hp hpk hi (Finset.mem_range.mp hj) hpterm hpjterm
  exact hji heq.symm

/-- The even-frequency property specialized to the progression. -/
theorem ap_squarefreeCore_frequency_even {n d k p q : ℕ}
    (hn : 0 < n) (hp : p.Prime)
    (hprod : (∏ j ∈ Finset.range k, (n+j*d)) = q^2) :
    Even (((Finset.range k).filter fun j => p ∣ squarefreeCore (n+j*d)).card) := by
  apply squarefreeCore_frequency_even (Finset.range k) (fun j => n+j*d) ?_ hp hprod
  intro j _
  omega

/-- The indices of terms divisible by a fixed prime in a primitive AP all
have the same residue modulo that prime. -/
theorem prime_dvd_terms_modEq {n d i j p : ℕ} (hcop : n.gcd d = 1)
    (hp : p.Prime) (hpi : p ∣ n+i*d) (hpj : p ∣ n+j*d) : i ≡ j [MOD p] := by
  rcases le_total i j with hij | hji
  · exact (Nat.modEq_iff_dvd' hij).mpr
      (prime_dvd_index_sub_of_dvd_terms hcop hp hpi hpj)
  · exact ((Nat.modEq_iff_dvd' hji).mpr
      (prime_dvd_index_sub_of_dvd_terms hcop hp hpj hpi)).symm

/-- A prime can divide at most `⌈k/p⌉` terms of a primitive length-`k` AP.
The proof injects the divisible indices into the possible quotients by `p`. -/
theorem ap_prime_term_frequency_le_ceil {n d k p : ℕ}
    (hcop : n.gcd d = 1) (hp : p.Prime) :
    (((Finset.range k).filter fun i => p ∣ n+i*d).card) ≤ k ⌈/⌉ p := by
  classical
  let s := (Finset.range k).filter fun i => p ∣ n+i*d
  have hceil : k ≤ (k ⌈/⌉ p)*p := by
    have h : k ≤ p*(k ⌈/⌉ p) := by
      simpa using (le_smul_ceilDiv (b := k) hp.pos)
    exact h.trans_eq (Nat.mul_comm _ _)
  have hmap : Set.MapsTo (fun i : ℕ => i/p) (s : Set ℕ) (Finset.range (k ⌈/⌉ p)) := by
    intro i hi
    have hik : i < k := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hil : i/p < k ⌈/⌉ p := (Nat.div_lt_iff_lt_mul hp.pos).mpr (hik.trans_le hceil)
    exact Finset.mem_range.mpr hil
  have hinj : Set.InjOn (fun i : ℕ => i/p) (s : Set ℕ) := by
    intro i hi j hj heq
    have hpi : p ∣ n+i*d := (Finset.mem_filter.mp hi).2
    have hpj : p ∣ n+j*d := (Finset.mem_filter.mp hj).2
    have hmod : i % p = j % p := prime_dvd_terms_modEq hcop hp hpi hpj
    have hi' := Nat.div_add_mod i p
    have hj' := Nat.div_add_mod j p
    change i/p = j/p at heq
    rw [heq, hmod] at hi'
    exact hi'.symm.trans hj'
  have hc := Finset.card_le_card_of_injOn (fun i : ℕ => i/p) hmap hinj
  simpa [s] using hc

/-- In a primitive square-product AP, the number of squarefree cores divisible
by `p` is at most the largest even integer no greater than `⌈k/p⌉`. -/
theorem ap_squarefreeCore_frequency_le {n d k p q : ℕ}
    (hn : 0 < n) (hcop : n.gcd d = 1) (hp : p.Prime)
    (hprod : (∏ j ∈ Finset.range k, (n+j*d)) = q^2) :
    (((Finset.range k).filter fun j => p ∣ squarefreeCore (n+j*d)).card) ≤
      2*((k ⌈/⌉ p)/2) := by
  have hsubset : (Finset.range k).filter (fun j => p ∣ squarefreeCore (n+j*d)) ⊆
      (Finset.range k).filter (fun j => p ∣ n+j*d) := by
    intro j hj
    obtain ⟨hjk, hpj⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hjk, hpj.trans (squarefreeCore_dvd _)⟩
  have hle := (Finset.card_le_card hsubset).trans (ap_prime_term_frequency_le_ceil hcop hp)
  have heven := Nat.even_iff.mp (ap_squarefreeCore_frequency_even hn hp hprod)
  omega

/-- In a product of squarefree natural numbers, the multiplicity of a prime
is exactly the number of factors it divides. -/
theorem factorization_prod_squarefree_eq_card {α : Type*}
    (s : Finset α) (a : α → ℕ) (ha : ∀ i ∈ s, Squarefree (a i))
    {p : ℕ} (hp : p.Prime) :
    (∏ i ∈ s, a i).factorization p = (s.filter fun i => p ∣ a i).card := by
  classical
  rw [Nat.factorization_prod_apply (fun i hi => (ha i hi).ne_zero)]
  calc
    (∑ i ∈ s, (a i).factorization p) =
        ∑ i ∈ s, if p ∣ a i then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h : p ∣ a i
      · simp [h, Nat.factorization_eq_one_of_squarefree (ha i hi) hp h]
      · simp [h, Nat.factorization_eq_zero_of_not_dvd h]
    _ = (s.filter fun i => p ∣ a i).card := by
      exact Finset.sum_boole (R := ℕ) (fun i => p ∣ a i) s

/-- A nonzero natural number is a square exactly when its squarefree core
is `1`. -/
theorem squarefreeCore_eq_one_iff_isSquare {m : ℕ} (hm : m ≠ 0) :
    squarefreeCore m = 1 ↔ IsSquare m := by
  constructor
  · intro h
    have hre := squarefreeCore_mul_squarePart m
    rw [h, one_mul] at hre
    exact (isSquare_iff_exists_sq m).mpr ⟨squarePart m, hre⟩
  · intro hs
    obtain ⟨x, hx⟩ := hs.exists_sq
    apply squarefreeCore_unique hm squarefree_one
    simpa only [one_mul] using hx

/-- For a finite family of nonzero natural numbers, the product is a square
if and only if the product of the squarefree cores is a square. -/
theorem product_isSquare_iff_core_product_isSquare {α : Type*}
    (s : Finset α) (f : α → ℕ) (hf : ∀ i ∈ s, f i ≠ 0) :
    IsSquare (∏ i ∈ s, f i) ↔ IsSquare (∏ i ∈ s, squarefreeCore (f i)) := by
  classical
  have hcores0 : (∏ i ∈ s, squarefreeCore (f i)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact (squarefreeCore_squarefree _).ne_zero
  constructor
  · intro hs
    obtain ⟨q, hq⟩ := hs.exists_sq
    apply (squarefreeCore_eq_one_iff_isSquare hcores0).mp
    apply Nat.eq_of_factorization_eq (squarefreeCore_squarefree _).ne_zero (by decide)
    intro p
    by_cases hp : p.Prime
    · have hexp := factorization_prod_squarefree_eq_card s
        (fun i => squarefreeCore (f i)) (fun i _ => squarefreeCore_squarefree _) hp
      have he := Nat.even_iff.mp (squarefreeCore_frequency_even s f hf hp hq)
      rw [squarefreeCore_factorization hcores0, hexp, he]
      simp
    · rw [squarefreeCore_factorization hcores0,
        Nat.factorization_eq_zero_of_not_prime _ hp]
      simp
  · intro hs
    have hre : (∏ i ∈ s, f i) =
        (∏ i ∈ s, squarefreeCore (f i)) * (∏ i ∈ s, squarePart (f i))^2 := by
      calc
        (∏ i ∈ s, f i) = ∏ i ∈ s, squarefreeCore (f i)*(squarePart (f i))^2 := by
          apply Finset.prod_congr rfl
          intro i _
          exact squarefreeCore_mul_squarePart (f i)
        _ = (∏ i ∈ s, squarefreeCore (f i)) * (∏ i ∈ s, squarePart (f i))^2 := by
          rw [Finset.prod_mul_distrib, Finset.prod_pow]
    rw [hre]
    exact hs.mul ((isSquare_iff_exists_sq _).mpr ⟨_, rfl⟩)

/-- The explicit finite prime-product `M(k)` from the deletion note. -/
def squarefreeCoreBudget (k : ℕ) : ℕ :=
  ∏ p ∈ (Finset.range k).filter Nat.Prime, p ^ (2*((k ⌈/⌉ p)/2))

/-- The prime-product budget is positive. -/
theorem squarefreeCoreBudget_pos (k : ℕ) : 0 < squarefreeCoreBudget k := by
  apply Finset.prod_pos
  intro p hp
  exact Nat.pow_pos (Finset.mem_filter.mp hp).2.pos

/-- The product of all squarefree cores divides `M(k)` for a primitive
square-product AP.  This is stronger than the upper bound from the note. -/
theorem squarefreeCore_product_dvd_budget {n d k q : ℕ}
    (hn : 0 < n) (hcop : n.gcd d = 1)
    (hprod : (∏ j ∈ Finset.range k, (n+j*d)) = q^2) :
    (∏ j ∈ Finset.range k, squarefreeCore (n+j*d)) ∣ squarefreeCoreBudget k := by
  classical
  have hcores0 : (∏ j ∈ Finset.range k, squarefreeCore (n+j*d)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro j _
    exact (squarefreeCore_squarefree _).ne_zero
  have hbudget0 : squarefreeCoreBudget k ≠ 0 := (squarefreeCoreBudget_pos k).ne'
  apply (Nat.factorization_prime_le_iff_dvd hcores0 hbudget0).mp
  intro p hp
  by_cases hpk : p < k
  · have hpmem : p ∈ (Finset.range k).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpk, hp⟩
    have hpow : p^(2*((k ⌈/⌉ p)/2)) ∣ squarefreeCoreBudget k :=
      Finset.dvd_prod_of_mem (fun r => r^(2*((k ⌈/⌉ r)/2))) hpmem
    have hbudget := (hp.pow_dvd_iff_le_factorization hbudget0).mp hpow
    rw [factorization_prod_squarefree_eq_card _ _ (fun i hi => squarefreeCore_squarefree _) hp]
    exact (ap_squarefreeCore_frequency_le hn hcop hp hprod).trans hbudget
  · have hpnot : ¬p ∣ ∏ j ∈ Finset.range k, squarefreeCore (n+j*d) := by
      intro hdiv
      obtain ⟨j, hj, hpj⟩ := (hp.prime.dvd_finsetProd_iff _).mp hdiv
      exact hpk ((squarefreeCore_prime_support hn hcop (Finset.mem_range.mp hj) hp hprod hpj).1)
    rw [Nat.factorization_eq_zero_of_not_dvd hpnot]
    exact Nat.zero_le _

/-- The numerical upper bound `∏ aᵢ ≤ M(k)`. -/
theorem squarefreeCore_product_le_budget {n d k q : ℕ}
    (hn : 0 < n) (hcop : n.gcd d = 1)
    (hprod : (∏ j ∈ Finset.range k, (n+j*d)) = q^2) :
    (∏ j ∈ Finset.range k, squarefreeCore (n+j*d)) ≤ squarefreeCoreBudget k :=
  Nat.le_of_dvd (squarefreeCoreBudget_pos k) (squarefreeCore_product_dvd_budget hn hcop hprod)

/-- A comparison criterion for the repeated-core step: if *every* set of
`k` distinct squarefree numbers has product greater than `M(k)`, any
primitive square-product AP of length `k` has a repeated core.  This theorem
does not prove that comparison for a particular or arbitrary `k`. -/
theorem repeated_core_of_squarefree_product_comparison {n d k q : ℕ}
    (hn : 0 < n) (hcop : n.gcd d = 1)
    (hprod : (∏ j ∈ Finset.range k, (n+j*d)) = q^2)
    (hcompare : ∀ s : Finset ℕ, s.card = k → (∀ a ∈ s, Squarefree a) →
      squarefreeCoreBudget k < ∏ a ∈ s, a) :
    ∃ i j, i < j ∧ j < k ∧ squarefreeCore (n+i*d) = squarefreeCore (n+j*d) := by
  classical
  let f : ℕ → ℕ := fun i => squarefreeCore (n+i*d)
  have hnotinj : ¬ Set.InjOn f (Finset.range k : Set ℕ) := by
    intro hinj
    let s := (Finset.range k).image f
    have hcard : s.card = k := by
      dsimp [s]
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have hsquarefree : ∀ a ∈ s, Squarefree a := by
      intro a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact squarefreeCore_squarefree _
    have hlarge := hcompare s hcard hsquarefree
    have hidentity : (∏ a ∈ s, a) = ∏ i ∈ Finset.range k, f i := by
      exact Finset.prod_image (f := id) hinj
    rw [hidentity] at hlarge
    have hsmall := squarefreeCore_product_le_budget hn hcop hprod
    change (∏ i ∈ Finset.range k, f i) ≤ squarefreeCoreBudget k at hsmall
    exact (Nat.not_lt_of_ge hsmall) hlarge
  simp only [Set.InjOn] at hnotinj
  push Not at hnotinj
  obtain ⟨i, hi, j, hj, heq, hne⟩ := hnotinj
  have hi' : i < k := Finset.mem_range.mp hi
  have hj' : j < k := Finset.mem_range.mp hj
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact ⟨i, j, hij, hj', heq⟩
  · exact ⟨j, i, hji, hi', heq.symm⟩

/-- The same conditional finite comparison yields the global height bound.
Establishing the comparison (and the exceptional case `k = 8`) is separate. -/
theorem height_of_squarefree_product_comparison {n d k q : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.gcd d = 1)
    (hprod : (∏ j ∈ Finset.range k, (n+j*d)) = q^2)
    (hcompare : ∀ s : Finset ℕ, s.card = k → (∀ a ∈ s, Squarefree a) →
      squarefreeCoreBudget k < ∏ a ∈ s, a) :
    4*n < (k-1)^2*d^2 := by
  obtain ⟨i, j, hij, hjk, heq⟩ :=
    repeated_core_of_squarefree_product_comparison hn hcop hprod hcompare
  exact height_of_equal_squarefreeCore hn hd hij hjk heq

/-- Each core in a primitive square-product AP divides the primorial of
`k-1`: it is squarefree and all of its prime divisors are below `k`. -/
theorem squarefreeCore_dvd_primorial {n d k i q : ℕ}
    (hn : 0 < n) (hcop : n.gcd d = 1) (hi : i < k)
    (hprod : (∏ j ∈ Finset.range k, (n+j*d)) = q^2) :
    squarefreeCore (n+i*d) ∣ primorial (k-1) := by
  have hsubset : (squarefreeCore (n+i*d)).primeFactors ⊆
      (primorial (k-1)).primeFactors := by
    intro p hmem
    obtain ⟨hp, hpi, _⟩ := Nat.mem_primeFactors.mp hmem
    have hpk := (squarefreeCore_prime_support hn hcop hi hp hprod hpi).1
    apply Nat.mem_primeFactors.mpr
    refine ⟨hp, hp.dvd_primorial_iff.mpr (by omega), primorial_ne_zero _⟩
  calc
    squarefreeCore (n+i*d) = ∏ p ∈ (squarefreeCore (n+i*d)).primeFactors, p :=
      (Nat.prod_primeFactors_of_squarefree (squarefreeCore_squarefree _)).symm
    _ ∣ primorial (k-1) := (Nat.prod_primeFactors_dvd_iff (primorial_ne_zero _)).mpr hsubset

/-- A separate, simple pigeonhole criterion: there are repeated cores when
`k` exceeds the number of divisors of the primorial of `k-1`. -/
theorem repeated_core_of_primorial_divisor_count {n d k q : ℕ}
    (hn : 0 < n) (hcop : n.gcd d = 1)
    (hprod : (∏ j ∈ Finset.range k, (n+j*d)) = q^2)
    (hcard : (primorial (k-1)).divisors.card < k) :
    ∃ i j, i < j ∧ j < k ∧ squarefreeCore (n+i*d) = squarefreeCore (n+j*d) := by
  classical
  let f : ℕ → ℕ := fun i => squarefreeCore (n+i*d)
  have hmap : Set.MapsTo f (Finset.range k : Set ℕ) ((primorial (k-1)).divisors : Set ℕ) := by
    intro i hi
    apply Nat.mem_divisors.mpr
    exact ⟨squarefreeCore_dvd_primorial hn hcop (Finset.mem_range.mp hi) hprod,
      primorial_ne_zero _⟩
  have hlt : (primorial (k-1)).divisors.card < (Finset.range k).card := by
    simpa using hcard
  obtain ⟨i, hi, j, hj, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt hmap
  have hi' : i < k := Finset.mem_range.mp hi
  have hj' : j < k := Finset.mem_range.mp hj
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact ⟨i, j, hij, hj', heq⟩
  · exact ⟨j, i, hji, hi', heq.symm⟩

/-- For length five, the only possible cores divide `6`, so five cores force
a repetition.  No global squarefree-product comparison is assumed. -/
theorem repeated_core_of_square_product_length_five {n d q : ℕ}
    (hn : 0 < n) (hcop : n.gcd d = 1)
    (hprod : (∏ j ∈ Finset.range 5, (n+j*d)) = q^2) :
    ∃ i j, i < j ∧ j < 5 ∧ squarefreeCore (n+i*d) = squarefreeCore (n+j*d) := by
  apply repeated_core_of_primorial_divisor_count hn hcop hprod
  decide

/-- Unconditional length-five instance of the height inequality, assuming
only a positive primitive progression and its square product. -/
theorem height_of_square_product_length_five {n d q : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.gcd d = 1)
    (hprod : (∏ j ∈ Finset.range 5, (n+j*d)) = q^2) :
    4*n < 16*d^2 := by
  obtain ⟨i, j, hij, hj5, heq⟩ := repeated_core_of_square_product_length_five hn hcop hprod
  have h := height_of_equal_squarefreeCore hn hd hij hj5 heq
  norm_num at h
  exact h

/-- It is enough to check the product comparison only on subsets of the
primorial's divisors, since every core is in that finite set. -/
theorem repeated_core_of_primorial_product_comparison {n d k q : ℕ}
    (hn : 0 < n) (hcop : n.gcd d = 1)
    (hprod : (∏ j ∈ Finset.range k, (n+j*d)) = q^2)
    (hcompare : ∀ s ∈ (primorial (k-1)).divisors.powerset, s.card = k →
      squarefreeCoreBudget k < ∏ a ∈ s, a) :
    ∃ i j, i < j ∧ j < k ∧ squarefreeCore (n+i*d) = squarefreeCore (n+j*d) := by
  classical
  let f : ℕ → ℕ := fun i => squarefreeCore (n+i*d)
  have hnotinj : ¬ Set.InjOn f (Finset.range k : Set ℕ) := by
    intro hinj
    let s := (Finset.range k).image f
    have hcard : s.card = k := by
      dsimp [s]
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have hsubset : s ⊆ (primorial (k-1)).divisors := by
      apply Finset.image_subset_iff.mpr
      intro i hi
      apply Nat.mem_divisors.mpr
      exact ⟨squarefreeCore_dvd_primorial hn hcop (Finset.mem_range.mp hi) hprod,
        primorial_ne_zero _⟩
    have hlarge := hcompare s (Finset.mem_powerset.mpr hsubset) hcard
    have heq : (∏ a ∈ s, a) = ∏ i ∈ Finset.range k, f i :=
      Finset.prod_image (f := id) hinj
    rw [heq] at hlarge
    have hsmall := squarefreeCore_product_le_budget hn hcop hprod
    change (∏ i ∈ Finset.range k, f i) ≤ squarefreeCoreBudget k at hsmall
    exact (Nat.not_lt_of_ge hsmall) hlarge
  simp only [Set.InjOn] at hnotinj
  push Not at hnotinj
  obtain ⟨i, hi, j, hj, heq, hne⟩ := hnotinj
  have hi' : i < k := Finset.mem_range.mp hi
  have hj' : j < k := Finset.mem_range.mp hj
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact ⟨i, j, hij, hj', heq⟩
  · exact ⟨j, i, hji, hi', heq.symm⟩

set_option maxRecDepth 8192 in
/-- Finite, kernel-checked product comparison for six distinct divisors
of `30`; the budget is `900`. -/
private theorem six_core_product_comparison :
    ∀ s ∈ (primorial (6-1)).divisors.powerset, s.card = 6 →
      squarefreeCoreBudget 6 < ∏ a ∈ s, a := by
  decide

set_option maxRecDepth 8192 in
/-- Finite, kernel-checked product comparison for seven distinct divisors
of `30`; the budget is `3600`. -/
private theorem seven_core_product_comparison :
    ∀ s ∈ (primorial (7-1)).divisors.powerset, s.card = 7 →
      squarefreeCoreBudget 7 < ∏ a ∈ s, a := by
  decide

/-- The repeated-core assertion at length six. -/
theorem repeated_core_of_square_product_length_six {n d q : ℕ}
    (hn : 0 < n) (hcop : n.gcd d = 1)
    (hprod : (∏ j ∈ Finset.range 6, (n+j*d)) = q^2) :
    ∃ i j, i < j ∧ j < 6 ∧ squarefreeCore (n+i*d) = squarefreeCore (n+j*d) :=
  repeated_core_of_primorial_product_comparison hn hcop hprod six_core_product_comparison

/-- The repeated-core assertion at length seven. -/
theorem repeated_core_of_square_product_length_seven {n d q : ℕ}
    (hn : 0 < n) (hcop : n.gcd d = 1)
    (hprod : (∏ j ∈ Finset.range 7, (n+j*d)) = q^2) :
    ∃ i j, i < j ∧ j < 7 ∧ squarefreeCore (n+i*d) = squarefreeCore (n+j*d) :=
  repeated_core_of_primorial_product_comparison hn hcop hprod seven_core_product_comparison

/-- Unconditional repeated-core result for lengths five through seven. -/
theorem repeated_core_of_square_product_five_to_seven {n d k q : ℕ}
    (hn : 0 < n) (hcop : n.gcd d = 1) (hk5 : 5 ≤ k) (hk7 : k ≤ 7)
    (hprod : (∏ j ∈ Finset.range k, (n+j*d)) = q^2) :
    ∃ i j, i < j ∧ j < k ∧ squarefreeCore (n+i*d) = squarefreeCore (n+j*d) := by
  interval_cases k
  · exact repeated_core_of_square_product_length_five hn hcop hprod
  · exact repeated_core_of_square_product_length_six hn hcop hprod
  · exact repeated_core_of_square_product_length_seven hn hcop hprod

/-- Consequently the height bound holds for every primitive positive
square-product AP of length `5`, `6`, or `7`. -/
theorem height_of_square_product_five_to_seven {n d k q : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.gcd d = 1) (hk5 : 5 ≤ k) (hk7 : k ≤ 7)
    (hprod : (∏ j ∈ Finset.range k, (n+j*d)) = q^2) :
    4*n < (k-1)^2*d^2 := by
  obtain ⟨i, j, hij, hjk, heq⟩ :=
    repeated_core_of_square_product_five_to_seven hn hcop hk5 hk7 hprod
  exact height_of_equal_squarefreeCore hn hd hij hjk heq

set_option maxRecDepth 8192 in
/-- Six distinct odd divisors of `105` must use one of `3,5,7` at least
three times.  This small finite certificate is checked by Lean's kernel. -/
private theorem odd_divisor_frequency_certificate :
    ∀ s ∈ (105 : ℕ).divisors.powerset, 6 ≤ s.card →
      2 < (s.filter fun a => 3 ∣ a).card ∨
      2 < (s.filter fun a => 5 ∣ a).card ∨
      2 < (s.filter fun a => 7 ∣ a).card := by
  decide

/-- In a hypothetical primitive eight-term square product with distinct
cores, exactly four of the cores are even. -/
private theorem eight_distinct_cores_have_four_even {n d q : ℕ}
    (hn : 0 < n) (hcop : n.gcd d = 1)
    (hprod : (∏ j ∈ Finset.range 8, (n+j*d)) = q^2)
    (hinj : Set.InjOn (fun i => squarefreeCore (n+i*d)) (Finset.range 8 : Set ℕ)) :
    ((Finset.range 8).filter fun i => 2 ∣ squarefreeCore (n+i*d)).card = 4 := by
  classical
  let f : ℕ → ℕ := fun i => squarefreeCore (n+i*d)
  let s := (Finset.range 8).image f
  have hs8 : s.card = 8 := by
    dsimp [s]
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have himage (p : ℕ) : (s.filter fun a => p ∣ a).card =
      ((Finset.range 8).filter fun i => p ∣ f i).card := by
    dsimp [s]
    rw [Finset.filter_image]
    apply Finset.card_image_of_injOn
    intro i hi j hj heq
    exact hinj (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 heq
  have htwo_le : (s.filter fun a => 2 ∣ a).card ≤ 4 := by
    rw [himage 2]
    have h := ap_squarefreeCore_frequency_le hn hcop Nat.prime_two hprod
    norm_num [Nat.ceilDiv_eq_add_pred_div] at h
    exact h
  have htwo_even : Even ((s.filter fun a => 2 ∣ a).card) := by
    rw [himage 2]
    exact ap_squarefreeCore_frequency_even hn Nat.prime_two hprod
  have hbound (p : ℕ) (hp : p.Prime) (hnum : 2*((8 ⌈/⌉ p)/2) = 2) :
      (s.filter fun a => p ∣ a).card ≤ 2 := by
    rw [himage p]
    have h := ap_squarefreeCore_frequency_le hn hcop hp hprod
    simpa only [hnum] using h
  have hsdiv : ∀ a ∈ s, a ∣ 210 := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    have h := squarefreeCore_dvd_primorial hn hcop (Finset.mem_range.mp hi) hprod
    have hprim : primorial (8-1) = 210 := by decide
    rw [hprim] at h
    exact h
  have hfour : (s.filter fun a => 2 ∣ a).card = 4 := by
    by_contra hne
    have hmod := Nat.even_iff.mp htwo_even
    have htwo : (s.filter fun a => 2 ∣ a).card ≤ 2 := by omega
    let t := s.filter fun a => ¬2 ∣ a
    have htcard : 6 ≤ t.card := by
      have hpartition := Finset.card_filter_add_card_filter_not (s := s) (fun a => 2 ∣ a)
      change (s.filter (fun a => 2 ∣ a)).card + t.card = s.card at hpartition
      omega
    have htsub : t ⊆ (105 : ℕ).divisors := by
      intro a ha
      obtain ⟨has, hanot⟩ := Finset.mem_filter.mp ha
      have hcop2 : a.Coprime 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hanot).symm
      apply Nat.mem_divisors.mpr
      refine ⟨hcop2.dvd_of_dvd_mul_left ?_, by decide⟩
      exact hsdiv a has
    have hfilter (p : ℕ) : t.filter (fun a => p ∣ a) ⊆ s.filter (fun a => p ∣ a) := by
      intro a ha
      obtain ⟨hat, hap⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hat).1, hap⟩
    have hthree := (Finset.card_le_card (hfilter 3)).trans (hbound 3 (by decide) (by decide))
    have hfive := (Finset.card_le_card (hfilter 5)).trans (hbound 5 (by decide) (by decide))
    have hseven := (Finset.card_le_card (hfilter 7)).trans (hbound 7 (by decide) (by decide))
    have hc := odd_divisor_frequency_certificate t (Finset.mem_powerset.mpr htsub) htcard
    rcases hc with h | h | h <;> omega
  rw [← himage 2]
  exact hfour

/-- With odd difference, exactly four of eight AP terms are even. -/
private theorem eight_even_terms_card (n d : ℕ) (hd : d % 2 = 1) :
    ((Finset.range 8).filter fun i => 2 ∣ n+i*d).card = 4 := by
  have hf : (Finset.range 8).filter (fun i => 2 ∣ n+i*d) =
      (Finset.range 8).filter (fun i => n%2 = i%2) := by
    apply Finset.filter_congr
    intro i _
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod, hd]
    have hn := Nat.mod_lt n (by decide : 0 < 2)
    have hi := Nat.mod_lt i (by decide : 0 < 2)
    omega
  rw [hf]
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn
  · rw [hn]; decide
  · rw [hn]; decide

/-- An eight-term AP with odd difference has a term congruent to `4 mod 8`.
The residue-class enumeration is finite and checked by the kernel. -/
private theorem eight_has_term_four_mod_eight (n d : ℕ) (hd : d % 2 = 1) :
    ∃ i < 8, (n+i*d) % 8 = 4 := by
  have cert : ∀ a ∈ Finset.range 8, ∀ b ∈ Finset.range 8, b%2=1 →
      ∃ i ∈ Finset.range 8, (a+i*b)%8=4 := by decide
  have hodd : (d%8)%2=1 := by omega
  obtain ⟨i, hi, hmod⟩ := cert (n%8) (Finset.mem_range.mpr (Nat.mod_lt n (by decide)))
    (d%8) (Finset.mem_range.mpr (Nat.mod_lt d (by decide))) hodd
  refine ⟨i, Finset.mem_range.mp hi, ?_⟩
  simpa [Nat.add_mod, Nat.mul_mod] using hmod

/-- A number congruent to `4 mod 8` has 2-adic exponent exactly two. -/
private theorem factorization_two_eq_two_of_mod_eight {m : ℕ} (hm : m%8=4) :
    m.factorization 2 = 2 := by
  have hm0 : m ≠ 0 := by omega
  have h4 : 2^2 ∣ m := by
    apply Nat.dvd_of_mod_eq_zero
    norm_num
    omega
  have h8 : ¬2^3 ∣ m := by
    intro hh
    have hh' := Nat.mod_eq_zero_of_dvd hh
    norm_num at hh'
    omega
  have hl := (Nat.prime_two.pow_dvd_iff_le_factorization hm0).mp h4
  have hu : ¬3 ≤ m.factorization 2 := fun h =>
    h8 ((Nat.prime_two.pow_dvd_iff_le_factorization hm0).mpr h)
  omega

/-- The exceptional length-eight repeated-core assertion.  Distinct cores
would force four even cores, and hence all four even terms to have even core;
but one term is `4 mod 8` and has 2-adic exponent exactly two. -/
theorem repeated_core_of_square_product_length_eight {n d q : ℕ}
    (hn : 0 < n) (hcop : n.gcd d = 1)
    (hprod : (∏ j ∈ Finset.range 8, (n+j*d)) = q^2) :
    ∃ i j, i < j ∧ j < 8 ∧ squarefreeCore (n+i*d) = squarefreeCore (n+j*d) := by
  classical
  by_contra hnone
  have hinj : Set.InjOn (fun i => squarefreeCore (n+i*d)) (Finset.range 8 : Set ℕ) := by
    intro i hi j hj heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact hnone ⟨i, j, hij, Finset.mem_range.mp hj, heq⟩
    · exact hnone ⟨j, i, hji, Finset.mem_range.mp hi, heq.symm⟩
  have hfour := eight_distinct_cores_have_four_even hn hcop hprod hinj
  have hnonempty : ((Finset.range 8).filter fun i => 2 ∣ squarefreeCore (n+i*d)).Nonempty := by
    apply Finset.card_pos.mp
    omega
  obtain ⟨u, hu⟩ := hnonempty
  obtain ⟨hu8, hu2⟩ := Finset.mem_filter.mp hu
  have hstep := (squarefreeCore_prime_support hn hcop (Finset.mem_range.mp hu8)
    Nat.prime_two hprod hu2).2
  have hdodd : d % 2 = 1 := by
    have hne : d % 2 ≠ 0 := by
      intro h
      exact hstep (Nat.dvd_of_mod_eq_zero h)
    have hb := Nat.mod_lt d (by decide : 0 < 2)
    omega
  have hterms := eight_even_terms_card n d hdodd
  have hsubset : (Finset.range 8).filter (fun i => 2 ∣ squarefreeCore (n+i*d)) ⊆
      (Finset.range 8).filter (fun i => 2 ∣ n+i*d) := by
    intro i hi
    obtain ⟨hi8, hpi⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hi8, hpi.trans (squarefreeCore_dvd _)⟩
  have heqset : (Finset.range 8).filter (fun i => 2 ∣ squarefreeCore (n+i*d)) =
      (Finset.range 8).filter (fun i => 2 ∣ n+i*d) := by
    apply Finset.eq_of_subset_of_card_le hsubset
    omega
  obtain ⟨i, hi, hmod⟩ := eight_has_term_four_mod_eight n d hdodd
  have himem : i ∈ (Finset.range 8).filter (fun j => 2 ∣ n+j*d) := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr hi, Nat.dvd_of_mod_eq_zero ?_⟩
    omega
  rw [← heqset] at himem
  have hpi := (Finset.mem_filter.mp himem).2
  have hfac := factorization_two_eq_two_of_mod_eight hmod
  have hodd := (prime_dvd_squarefreeCore_iff (show n+i*d ≠ 0 by omega) Nat.prime_two).mp hpi
  rw [hfac] at hodd
  norm_num at hodd

/-- The height bound, including the exceptional length-eight case, is
established for all primitive positive square-product APs of lengths `5` to
`8`.  No unrestricted all-length assertion is made. -/
theorem height_of_square_product_five_to_eight {n d k q : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.gcd d = 1) (hk5 : 5 ≤ k) (hk8 : k ≤ 8)
    (hprod : (∏ j ∈ Finset.range k, (n+j*d)) = q^2) :
    4*n < (k-1)^2*d^2 := by
  by_cases hk7 : k ≤ 7
  · exact height_of_square_product_five_to_seven hn hd hcop hk5 hk7 hprod
  · have hk : k = 8 := by omega
    subst k
    obtain ⟨i, j, hij, hj8, heq⟩ := repeated_core_of_square_product_length_eight hn hcop hprod
    exact height_of_equal_squarefreeCore hn hd hij hj8 heq

/-- A squarefree natural number either divides `primorial b` or has a
prime divisor larger than `b`. -/
private theorem squarefree_dvd_primorial_or_large_prime {a b : ℕ} (ha : Squarefree a) :
    a ∣ primorial b ∨ ∃ p, p.Prime ∧ p ∣ a ∧ b < p := by
  by_cases h : ∃ p, p.Prime ∧ p ∣ a ∧ b < p
  · exact Or.inr h
  · left
    have hsubset : a.primeFactors ⊆ (primorial b).primeFactors := by
      intro p hp
      obtain ⟨hpp, hpa, _⟩ := Nat.mem_primeFactors.mp hp
      have hle : p ≤ b := by
        by_contra hh
        exact h ⟨p, hpp, hpa, by omega⟩
      exact Nat.mem_primeFactors.mpr
        ⟨hpp, hpp.dvd_primorial_iff.mpr hle, primorial_ne_zero _⟩
    calc
      a = ∏ p ∈ a.primeFactors, p := (Nat.prod_primeFactors_of_squarefree ha).symm
      _ ∣ primorial b := (Nat.prod_primeFactors_dvd_iff (primorial_ne_zero _)).mpr hsubset

/-- A prime-incidence budget: allow all divisors of `primorial b`, then
charge every other core to a larger prime `p < k` dividing it. -/
def primeIncidenceBudget (b k : ℕ) : ℕ := (primorial b).divisors.card +
  ∑ p ∈ (Finset.range k).filter (fun p => p.Prime ∧ b < p), 2*((k ⌈/⌉ p)/2)

/-- A finite-set covering estimate for distinct squarefree numbers with the
prime support and frequency restrictions of a square-product AP. -/
theorem card_squarefree_set_le_primeIncidenceBudget (s : Finset ℕ) (b k : ℕ)
    (hsq : ∀ a ∈ s, Squarefree a)
    (hsupport : ∀ a ∈ s, ∀ p, p.Prime → p ∣ a → p < k)
    (hfreq : ∀ p, p.Prime → p < k → b < p →
      (s.filter fun a => p ∣ a).card ≤ 2*((k ⌈/⌉ p)/2)) :
    s.card ≤ primeIncidenceBudget b k := by
  classical
  let ps := (Finset.range k).filter (fun p => p.Prime ∧ b < p)
  let cover : ℕ → Finset ℕ := fun p => s.filter (fun a => p ∣ a)
  have hsubset : s ⊆ (primorial b).divisors ∪ ps.biUnion cover := by
    intro a ha
    rcases squarefree_dvd_primorial_or_large_prime (b := b) (hsq a ha) with
      hsmall | ⟨p, hp, hpa, hpbig⟩
    · exact Finset.mem_union.mpr
        (Or.inl (Nat.mem_divisors.mpr ⟨hsmall, primorial_ne_zero _⟩))
    · have hpk := hsupport a ha p hp hpa
      have hpmem : p ∈ ps := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hpk, hp, hpbig⟩
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr
        ⟨p, hpmem, Finset.mem_filter.mpr ⟨ha, hpa⟩⟩))
  have hsum : (∑ p ∈ ps, (cover p).card) ≤
      ∑ p ∈ ps, 2*((k ⌈/⌉ p)/2) := by
    apply Finset.sum_le_sum
    intro p hp
    obtain ⟨hpk, hprime, hpbig⟩ := Finset.mem_filter.mp hp
    exact hfreq p hprime (Finset.mem_range.mp hpk) hpbig
  calc
    s.card ≤ ((primorial b).divisors ∪ ps.biUnion cover).card := Finset.card_le_card hsubset
    _ ≤ (primorial b).divisors.card + (ps.biUnion cover).card := Finset.card_union_le _ _
    _ ≤ (primorial b).divisors.card + ∑ p ∈ ps, (cover p).card :=
      Nat.add_le_add_left Finset.card_biUnion_le _
    _ ≤ primeIncidenceBudget b k := Nat.add_le_add_left hsum _

/-- If any prime-incidence budget is smaller than the number of indices,
every primitive square-product AP has two equal cores. -/
theorem repeated_core_of_primeIncidenceBudget_lt {n d k q : ℕ} (b : ℕ)
    (hn : 0 < n) (hcop : n.gcd d = 1)
    (hprod : (∏ j ∈ Finset.range k, (n+j*d)) = q^2)
    (hbudget : primeIncidenceBudget b k < k) :
    ∃ i j, i < j ∧ j < k ∧ squarefreeCore (n+i*d) = squarefreeCore (n+j*d) := by
  classical
  let f : ℕ → ℕ := fun i => squarefreeCore (n+i*d)
  have hnotinj : ¬ Set.InjOn f (Finset.range k : Set ℕ) := by
    intro hinj
    let s := (Finset.range k).image f
    have hcard : s.card = k := by
      dsimp [s]
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    have hsq : ∀ a ∈ s, Squarefree a := by
      intro a ha
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
      exact squarefreeCore_squarefree _
    have hsupport : ∀ a ∈ s, ∀ p, p.Prime → p ∣ a → p < k := by
      intro a ha p hp hpa
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      exact (squarefreeCore_prime_support hn hcop (Finset.mem_range.mp hi) hp hprod hpa).1
    have hfreq : ∀ p, p.Prime → p < k → b < p →
        (s.filter fun a => p ∣ a).card ≤ 2*((k ⌈/⌉ p)/2) := by
      intro p hp _ _
      have himage : (s.filter fun a => p ∣ a).card =
          ((Finset.range k).filter fun i => p ∣ f i).card := by
        dsimp [s]
        rw [Finset.filter_image]
        apply Finset.card_image_of_injOn
        intro i hi j hj heq
        exact hinj (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 heq
      rw [himage]
      exact ap_squarefreeCore_frequency_le hn hcop hp hprod
    have hle := card_squarefree_set_le_primeIncidenceBudget s b k hsq hsupport hfreq
    omega
  simp only [Set.InjOn] at hnotinj
  push Not at hnotinj
  obtain ⟨i, hi, j, hj, heq, hne⟩ := hnotinj
  have hi' : i < k := Finset.mem_range.mp hi
  have hj' : j < k := Finset.mem_range.mp hj
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact ⟨i, j, hij, hj', heq⟩
  · exact ⟨j, i, hji, hi', heq.symm⟩

set_option maxRecDepth 8192 in
/-- Kernel-checked incidence-budget comparison for `9 ≤ k ≤ 14`, using
`primorial 3 = 6`. -/
private theorem incidence_budget_nine_to_fourteen :
    ∀ k ∈ Finset.range 15, 9 ≤ k → primeIncidenceBudget 3 k < k := by
  decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1500000 in
/-- Kernel-checked incidence-budget comparison for `15 ≤ k ≤ 200`, using
`primorial 5 = 30`. -/
private theorem incidence_budget_fifteen_to_two_hundred :
    ∀ k ∈ Finset.range 201, 15 ≤ k → primeIncidenceBudget 5 k < k := by
  decide

/-- Repeated cores are established unconditionally for the square-product
hypotheses at every length from `5` through `200`. -/
theorem repeated_core_of_square_product_five_to_two_hundred {n d k q : ℕ}
    (hn : 0 < n) (hcop : n.gcd d = 1) (hk5 : 5 ≤ k) (hk200 : k ≤ 200)
    (hprod : (∏ j ∈ Finset.range k, (n+j*d)) = q^2) :
    ∃ i j, i < j ∧ j < k ∧ squarefreeCore (n+i*d) = squarefreeCore (n+j*d) := by
  by_cases hk7 : k ≤ 7
  · exact repeated_core_of_square_product_five_to_seven hn hcop hk5 hk7 hprod
  · by_cases hk8 : k = 8
    · subst k
      exact repeated_core_of_square_product_length_eight hn hcop hprod
    · have hk9 : 9 ≤ k := by omega
      by_cases hk14 : k ≤ 14
      · have hb := incidence_budget_nine_to_fourteen k (Finset.mem_range.mpr (by omega)) hk9
        exact repeated_core_of_primeIncidenceBudget_lt 3 hn hcop hprod hb
      · have hk15 : 15 ≤ k := by omega
        have hb := incidence_budget_fifteen_to_two_hundred k
          (Finset.mem_range.mpr (by omega)) hk15
        exact repeated_core_of_primeIncidenceBudget_lt 5 hn hcop hprod hb

/-- Therefore the height inequality holds for every primitive positive
square-product AP of length `5 ≤ k ≤ 200`.  The general all-length result is
not proved here. -/
theorem height_of_square_product_five_to_two_hundred {n d k q : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.gcd d = 1) (hk5 : 5 ≤ k) (hk200 : k ≤ 200)
    (hprod : (∏ j ∈ Finset.range k, (n+j*d)) = q^2) :
    4*n < (k-1)^2*d^2 := by
  obtain ⟨i, j, hij, hjk, heq⟩ :=
    repeated_core_of_square_product_five_to_two_hundred hn hcop hk5 hk200 hprod
  exact height_of_equal_squarefreeCore hn hd hij hjk heq

/-- The same height bound holds for any even power, since it is a square. -/
theorem height_of_even_power_five_to_two_hundred {n d k l q : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.gcd d = 1) (hk5 : 5 ≤ k) (hk200 : k ≤ 200)
    (hl : 2 ∣ l) (hprod : (∏ j ∈ Finset.range k, (n+j*d)) = q^l) :
    4*n < (k-1)^2*d^2 := by
  obtain ⟨r, rfl⟩ := hl
  apply height_of_square_product_five_to_two_hundred (q := q^r) hn hd hcop hk5 hk200
  simpa only [← pow_mul, Nat.mul_comm] using hprod

/-- The proved height bound excludes square products in the complementary
region `4*n ≥ (k-1)^2*d^2`, for lengths from `5` to `200`. -/
theorem no_square_product_above_height_five_to_two_hundred {n d k q : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.gcd d = 1) (hk5 : 5 ≤ k) (hk200 : k ≤ 200)
    (hheight : (k-1)^2*d^2 ≤ 4*n) :
    (∏ j ∈ Finset.range k, (n+j*d)) ≠ q^2 := by
  intro hprod
  have hh := height_of_square_product_five_to_two_hundred hn hd hcop hk5 hk200 hprod
  omega

/-- The same complementary region excludes every even exponent. -/
theorem no_even_power_above_height_five_to_two_hundred {n d k l : ℕ}
    (hn : 0 < n) (hd : 0 < d) (hcop : n.gcd d = 1) (hk5 : 5 ≤ k) (hk200 : k ≤ 200)
    (hheight : (k-1)^2*d^2 ≤ 4*n) (hl : 2 ∣ l) (q : ℕ) :
    (∏ j ∈ Finset.range k, (n+j*d)) ≠ q^l := by
  obtain ⟨r, rfl⟩ := hl
  simpa only [← pow_mul, Nat.mul_comm] using
    no_square_product_above_height_five_to_two_hundred hn hd hcop hk5 hk200 hheight
      (q := q^r)

end Erdos672HeightPartial
