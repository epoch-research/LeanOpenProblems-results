import Submission.PairDensity

/-!
# Local roots for the pair sieve

The Chinese remainder theorem makes the root count for `q(kq+1)`
multiplicative.  At a prime, there is one root if the prime divides `k` and
two otherwise; for squarefree `d`, the count is exactly `d * ν(d)`.
-/

noncomputable section
open scoped BigOperators ArithmeticFunction.omega
open Finset Nat ArithmeticFunction
open Erdos821.PairDensity Erdos821.SieveDenominator
namespace Erdos821.PairRoots

/-- The polynomial whose two linear factors are to be sieved. -/
def pairPolynomial (k n : ℕ) : ℕ := n * (k * n + 1)

/-- Its roots modulo `d`, represented by their least nonnegative residues. -/
def residueRoots (k d : ℕ) : Finset ℕ :=
  (Finset.range d).filter (fun r => d ∣ pairPolynomial k r)

/-- Root predicate on `ZMod`. -/
def Root (k d : ℕ) (x : ZMod d) : Prop := x * ((k : ZMod d) * x + 1) = 0

theorem root_natCast_iff (k d n : ℕ) : Root k d (n : ZMod d) ↔ d ∣ pairPolynomial k n := by
  unfold Root pairPolynomial
  rw [← Nat.cast_one, ← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff]

/-- Roots represented in `ZMod d` are equivalent to their standard residues. -/
def rootEquivResidue (k d : ℕ) (hd : d ≠ 0) :
    {x : ZMod d // Root k d x} ≃ {r : ℕ // r ∈ residueRoots k d} := by
  letI : NeZero d := ⟨hd⟩
  refine {
    toFun := fun x => ⟨x.1.val, ?_⟩
    invFun := fun r => ⟨(r.1 : ZMod d), ?_⟩
    left_inv := ?_
    right_inv := ?_
  }
  · simp only [residueRoots, Finset.mem_filter, Finset.mem_range]
    refine ⟨ZMod.val_lt _, ?_⟩
    apply (root_natCast_iff k d _).1
    simpa only [ZMod.natCast_zmod_val] using x.2
  · apply (root_natCast_iff k d _).2
    exact (Finset.mem_filter.mp r.2).2
  · intro x
    apply Subtype.ext
    simp only [ZMod.natCast_zmod_val]
  · intro r
    apply Subtype.ext
    exact ZMod.val_natCast_of_lt ((Finset.mem_filter.mp r.2).1 |> Finset.mem_range.mp)

theorem residueRoots_card_eq (k d : ℕ) (hd : d ≠ 0) :
    (residueRoots k d).card = Nat.card {x : ZMod d // Root k d x} := by
  rw [Nat.card_congr (rootEquivResidue k d hd), Nat.card_eq_fintype_card,
    Fintype.card_coe]

/-- Roots over coprime moduli factor via the Chinese remainder theorem. -/
def crtRootEquiv (k m n : ℕ) (h : m.Coprime n) :
    {x : ZMod (m * n) // Root k (m * n) x} ≃
      ({x : ZMod m // Root k m x} × {x : ZMod n // Root k n x}) := by
  let e := ZMod.chineseRemainder h
  refine {
    toFun := fun x => (⟨(e x.1).1, ?_⟩, ⟨(e x.1).2, ?_⟩)
    invFun := fun xy => ⟨e.symm (xy.1.1, xy.2.1), ?_⟩
    left_inv := ?_
    right_inv := ?_
  }
  · have hh := congrArg Prod.fst (congrArg e x.2)
    simpa only [Root, map_mul, map_add, map_one, _root_.map_zero, map_natCast, Prod.fst_mul, Prod.fst_add,
      Prod.fst_one, Prod.fst_natCast, Prod.fst_zero] using hh
  · have hh := congrArg Prod.snd (congrArg e x.2)
    simpa only [Root, map_mul, map_add, map_one, _root_.map_zero, map_natCast, Prod.snd_mul, Prod.snd_add,
      Prod.snd_one, Prod.snd_natCast, Prod.snd_zero] using hh
  · apply e.injective
    simp only [Root, map_mul, map_add, map_one, _root_.map_zero, map_natCast, e.apply_symm_apply]
    apply Prod.ext
    · simpa only [Root, Prod.fst_mul, Prod.fst_add, Prod.fst_one, Prod.fst_natCast,
        Prod.fst_zero] using xy.1.2
    · simpa only [Root, Prod.snd_mul, Prod.snd_add, Prod.snd_one, Prod.snd_natCast,
        Prod.snd_zero] using xy.2.2
  · intro x
    apply Subtype.ext
    exact e.symm_apply_apply x.1
  · intro xy
    apply Prod.ext <;> apply Subtype.ext <;> simp only [e.apply_symm_apply]

theorem residueRoots_card_mul (k m n : ℕ) (h : m.Coprime n) :
    (residueRoots k (m * n)).card = (residueRoots k m).card * (residueRoots k n).card := by
  by_cases hm : m = 0
  · simp [hm, residueRoots]
  by_cases hn : n = 0
  · simp [hn, residueRoots]
  rw [residueRoots_card_eq _ _ (mul_ne_zero hm hn), residueRoots_card_eq _ _ hm,
    residueRoots_card_eq _ _ hn]
  rw [Nat.card_congr (crtRootEquiv k m n h), Nat.card_prod]

/-- At a prime, the polynomial has one root if the prime divides the
cofactor, and two otherwise. -/
theorem residueRoots_card_prime (k p : ℕ) (hp : p.Prime) :
    (residueRoots k p).card = if p ∣ k then 1 else 2 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero p := ⟨hp.ne_zero⟩
  rw [residueRoots_card_eq k p hp.ne_zero, Nat.card_eq_fintype_card,
    Fintype.card_subtype]
  by_cases hpk : p ∣ k
  · rw [if_pos hpk]
    have hk0 : (k : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff k p).2 hpk
    have hr : ∀ x : ZMod p, Root k p x ↔ x = 0 := by
      intro x; simp [Root, hk0]
    have hs : (Finset.univ.filter (Root k p)) = ({0} : Finset (ZMod p)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, hr]
    rw [hs]
    simp
  · rw [if_neg hpk]
    have hk0 : (k : ZMod p) ≠ 0 := by
      intro h
      exact hpk ((ZMod.natCast_eq_zero_iff k p).1 h)
    have hr : ∀ x : ZMod p,
        Root k p x ↔ x = 0 ∨ x = -(k : ZMod p)⁻¹ := by
      intro x
      unfold Root
      rw [_root_.mul_eq_zero]
      constructor
      · rintro (h0 | h1)
        · exact Or.inl h0
        · right
          apply mul_left_cancel₀ hk0
          calc
            (k : ZMod p) * x = -1 := by linear_combination h1
            _ = (k : ZMod p) * -(k : ZMod p)⁻¹ := by simp [hk0]
      · rintro (rfl | rfl)
        · exact Or.inl rfl
        · right
          simp [hk0]
    have hs : (Finset.univ.filter (Root k p)) = ({0, -(k : ZMod p)⁻¹} : Finset (ZMod p)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, hr]
    rw [hs]
    have hne : -(k : ZMod p)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hk0)
    simp [Ne.symm hne]

/-- Arithmetic root count; its multiplicativity follows from CRT. -/
def rho (k : ℕ) : ArithmeticFunction ℝ :=
  ⟨fun d => ((residueRoots k d).card : ℝ), by simp [residueRoots]⟩

theorem rho_mult (k : ℕ) : (rho k).IsMultiplicative := by
  constructor
  · simp [rho, residueRoots, pairPolynomial]
  · intro m n h
    change ((residueRoots k (m * n)).card : ℝ) =
      ((residueRoots k m).card : ℝ) * ((residueRoots k n).card : ℝ)
    rw [residueRoots_card_mul k m n h, Nat.cast_mul]

theorem rho_prime (k p : ℕ) (hp : p.Prime) :
    rho k p = (if p ∣ k then 1 else 2) := by
  change ((residueRoots k p).card : ℝ) = _
  rw [residueRoots_card_prime _ _ hp]
  split_ifs <;> norm_num

/-- For squarefree moduli, the CRT root count is exactly `d * ν(d)`. -/
theorem rho_eq_pairNu_mul (k d : ℕ) (hd : Squarefree d) :
    rho k d = pairNu k d * d := by
  have hleft : rho k d = ∏ p ∈ d.primeFactors, rho k p := by
    rw [← (rho_mult k).map_prod_of_subset_primeFactors d d.primeFactors (by rfl),
      Nat.prod_primeFactors_of_squarefree hd]
  have hright : pairNu k d = ∏ p ∈ d.primeFactors, pairNu k p := by
    rw [← (pairNu_complete k).isMultiplicative.map_prod_of_subset_primeFactors
      d d.primeFactors (by rfl), Nat.prod_primeFactors_of_squarefree hd]
  have hdcast : (d : ℝ) = ∏ p ∈ d.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hd]
  rw [hleft, hright, hdcast, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hpp.ne_zero
  rw [rho_prime _ _ hpp, pairNu_prime _ _ hpp]
  field_simp

/-- The root count is at most `2^ω(d)` for squarefree moduli. -/
theorem rho_le_two_pow_omega (k d : ℕ) (hd : Squarefree d) :
    rho k d ≤ (2 : ℝ) ^ ω d := by
  rw [rho_eq_pairNu_mul _ _ hd]
  exact pairNu_mul_le_two_pow_omega k d hd

#print axioms residueRoots_card_mul
#print axioms residueRoots_card_prime
#print axioms rho_eq_pairNu_mul
end Erdos821.PairRoots
