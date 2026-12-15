import FormalConjecturesUtil

/-!
# Parity of the ordered additive representation function

This file does not import `Submission.Spec` or assume the Erdős–Turán
conjecture.  It formalizes the coefficient identity
`F(z)^2 ≡ F(z^2) (mod 2)` by pairing each non-diagonal ordered pair
with its reversal.
-/

open Finset Set AdditiveCombinatorics
set_option linter.style.openClassical false
set_option linter.unusedSimpArgs false
open scoped Classical Pointwise

noncomputable section

namespace Erdos28GeneratingParity

/-- Ordered representations of `n` with the smaller coordinate first. -/
def lowerPairs (A : Set ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.HasAntidiagonal.antidiagonal n).filter (fun p => p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 < p.2)

/-- Diagonal ordered representations of `n`. -/
def diagonalPairs (A : Set ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.HasAntidiagonal.antidiagonal n).filter (fun p => p.1 ∈ A ∧ p.2 ∈ A ∧ p.1 = p.2)

/-- Ordered representations split into diagonal points and reversed pairs. -/
theorem rep_split (A : Set ℕ) (n : ℕ) :
    sumRep A n = 2 * (lowerPairs A n).card + (diagonalPairs A n).card := by
  classical
  let R := (Finset.HasAntidiagonal.antidiagonal n).filter (fun p => p.1 ∈ A ∧ p.2 ∈ A)
  let D := R.filter (fun p => p.1 = p.2)
  let O := R.filter (fun p => p.1 ≠ p.2)
  let L := O.filter (fun p => p.1 < p.2)
  let U := O.filter (fun p => ¬ p.1 < p.2)
  have hd : D = diagonalPairs A n := by
    ext ⟨a,b⟩
    simp only [D, R, diagonalPairs, Finset.mem_filter,
      Finset.HasAntidiagonal.mem_antidiagonal, Prod.fst, Prod.snd]
    tauto
  have hl : L = lowerPairs A n := by
    ext ⟨a,b⟩
    simp only [L, O, R, lowerPairs, Finset.mem_filter,
      Finset.HasAntidiagonal.mem_antidiagonal, Prod.fst, Prod.snd]
    constructor
    · rintro ⟨⟨⟨hs,ha,hb⟩,hne⟩,hlt⟩
      exact ⟨hs,ha,hb,hlt⟩
    · rintro ⟨hs,ha,hb,hlt⟩
      exact ⟨⟨⟨hs,ha,hb⟩,by omega⟩,hlt⟩
  have hsym : L.card = U.card := by
    apply Finset.card_bij (fun p _ => p.swap)
    · intro ⟨a,b⟩ hab
      simp only [L, U, O, R, Finset.mem_filter,
        Finset.HasAntidiagonal.mem_antidiagonal, Prod.fst, Prod.snd,
        Prod.swap_prod_mk] at hab ⊢
      rcases hab with ⟨⟨⟨hs,ha,hb⟩,hne⟩,hlt⟩
      exact ⟨⟨⟨by omega,hb,ha⟩,by omega⟩,by omega⟩
    · intro ⟨a,b⟩ _ ⟨c,d⟩ _ h
      simpa using congrArg Prod.swap h
    · intro ⟨a,b⟩ hab
      refine ⟨(b,a), ?_, rfl⟩
      simp only [L, U, O, R, Finset.mem_filter,
        Finset.HasAntidiagonal.mem_antidiagonal, Prod.fst, Prod.snd] at hab ⊢
      rcases hab with ⟨⟨⟨hs,ha,hb⟩,hne⟩,hle⟩
      exact ⟨⟨⟨by omega,hb,ha⟩,by omega⟩,by omega⟩
  have hpart1 : D.card + O.card = R.card := by
    simpa only [D, O] using
      (Finset.card_filter_add_card_filter_not (s := R) (fun p => p.1 = p.2))
  have hpart2 : L.card + U.card = O.card := by
    simpa only [L, U] using
      (Finset.card_filter_add_card_filter_not (s := O) (fun p => p.1 < p.2))
  rw [sumRep_def]
  change R.card = 2 * (lowerPairs A n).card + (diagonalPairs A n).card
  rw [←hl, ←hd]
  omega

/-- An even target has a diagonal representation exactly when its half is in `A`. -/
theorem diagonal_even (A : Set ℕ) (n : ℕ) :
    (diagonalPairs A (2*n)).card = if n ∈ A then 1 else 0 := by
  classical
  by_cases hn : n ∈ A
  · have h : diagonalPairs A (2*n) = {(n,n)} := by
      ext ⟨a,b⟩
      simp only [diagonalPairs, Finset.mem_filter,
        Finset.HasAntidiagonal.mem_antidiagonal, Prod.fst, Prod.snd,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hab, ha, hb, heq⟩
        constructor <;> omega
      · rintro ⟨rfl,rfl⟩
        exact ⟨by omega, hn, hn, rfl⟩
    simp [hn,h]
  · have h : diagonalPairs A (2*n) = ∅ := by
      ext ⟨a,b⟩
      simp only [diagonalPairs, Finset.mem_filter,
        Finset.HasAntidiagonal.mem_antidiagonal, Prod.fst, Prod.snd,
        Finset.notMem_empty, iff_false]
      rintro ⟨hab, ha, hb, heq⟩
      have : a=n := by omega
      exact hn (this ▸ ha)
    simp [hn,h]

/-- An odd target has no diagonal representations. -/
theorem diagonal_odd (A : Set ℕ) (n : ℕ) :
    (diagonalPairs A (2*n+1)).card = 0 := by
  classical
  have h : diagonalPairs A (2*n+1) = ∅ := by
    ext ⟨a,b⟩
    simp only [diagonalPairs, Finset.mem_filter,
      Finset.HasAntidiagonal.mem_antidiagonal, Prod.fst, Prod.snd,
      Finset.notMem_empty, iff_false]
    rintro ⟨hab, ha, hb, heq⟩
    omega
  simp [h]

theorem rep_even_parity (A : Set ℕ) (n : ℕ) :
    sumRep A (2*n) % 2 = if n ∈ A then 1 else 0 := by
  rw [rep_split, diagonal_even]
  split_ifs <;> omega

theorem rep_odd_parity (A : Set ℕ) (n : ℕ) :
    sumRep A (2*n+1) % 2 = 0 := by
  rw [rep_split, diagonal_odd]
  omega

/-- Eventual periodicity of representation parity forces eventual periodicity
of the characteristic function, with the same period. -/
theorem periodic_rep_parity_forces_set_periodic (A : Set ℕ) (q M : ℕ)
    (hperiod : ∀ n ≥ M, sumRep A (n+q) % 2 = sumRep A n % 2) :
    ∀ a ≥ M, a ∈ A ↔ a+q ∈ A := by
  classical
  intro a ha
  have h1 := hperiod (2*a) (by omega)
  have h2 := hperiod (2*a+q) (by omega)
  have h3 : sumRep A (2*(a+q)) % 2 = sumRep A (2*a) % 2 := by
    have heq : 2*(a+q) = (2*a+q)+q := by omega
    rw [heq, h2, h1]
  rw [rep_even_parity, rep_even_parity] at h3
  by_cases hx : a ∈ A <;> by_cases hy : a+q ∈ A <;> simp_all

/-- A progression of length `K+1` creates at least `K+1` ordered
representations of one sum. -/
theorem progression_forces_large_rep (A : Set ℕ) (a q K : ℕ) (hq : 0 < q)
    (hprog : ∀ j, a+j*q ∈ A) : K+1 ≤ sumRep A (2*a+K*q) := by
  classical
  let t := (Finset.HasAntidiagonal.antidiagonal (2*a+K*q)).filter
    (fun (p : ℕ × ℕ) => p.1 ∈ A ∧ p.2 ∈ A)
  let f : ℕ → ℕ × ℕ := fun j => (a+j*q,a+(K-j)*q)
  have hmap : Set.MapsTo f (Finset.range (K+1) : Set ℕ) (t : Set (ℕ × ℕ)) := by
    intro j hj
    simp only [Finset.mem_coe, Finset.mem_range] at hj
    simp only [Finset.mem_coe,t,Finset.mem_filter,
      Finset.HasAntidiagonal.mem_antidiagonal,f,Prod.fst,Prod.snd]
    have hmul : j*q+(K-j)*q=K*q := by
      rw [←Nat.add_mul, Nat.add_sub_of_le (by omega)]
    exact ⟨by omega,hprog j,hprog (K-j)⟩
  have hinj : Set.InjOn f (Finset.range (K+1) : Set ℕ) := by
    intro x hx y hy he
    have he' : a+x*q = a+y*q := congrArg Prod.fst he
    exact Nat.eq_of_mul_eq_mul_right hq (Nat.add_left_cancel he')
  have hc := Finset.card_le_card_of_injOn f hmap hinj
  rw [Finset.card_range] at hc
  simpa only [sumRep_def] using hc

/-- No infinite set with bounded ordered representations has an eventually
periodic representation function modulo two.  This uses no basis hypothesis. -/
theorem periodic_rep_parity_bounded_finite (A : Set ℕ) (q M K : ℕ) (hq : 0 < q)
    (hperiod : ∀ n ≥ M, sumRep A (n+q) % 2 = sumRep A n % 2)
    (hbound : ∀ n, sumRep A n ≤ K) : A.Finite := by
  classical
  apply (Set.finite_lt_nat M).subset
  intro a ha
  by_contra hna
  change ¬ a < M at hna
  have hMa : M ≤ a := by omega
  have hset := periodic_rep_parity_forces_set_periodic A q M hperiod
  have hprog : ∀ j, a+j*q ∈ A := by
    intro j
    induction j with
    | zero => simpa using ha
    | succ j ih =>
      have hnext := (hset (a+j*q) (by omega)).mp ih
      simpa only [Nat.succ_mul, Nat.add_assoc] using hnext
  have hl := progression_forces_large_rep A a q K hq hprog
  have hu := hbound (2*a+K*q)
  omega

/-- For an infinite set, eventual periodicity of representation parity
forces arbitrarily large counts on every tail. -/
theorem periodic_rep_parity_unbounded_on_tails (A : Set ℕ) (q M : ℕ)
    (hq : 0 < q) (hA : A.Infinite)
    (hperiod : ∀ n ≥ M, sumRep A (n+q) % 2 = sumRep A n % 2) :
    ∀ K N, ∃ n ≥ N, K < sumRep A n := by
  classical
  intro K N
  obtain ⟨a,ha,hMa⟩ := hA.exists_gt M
  have hset := periodic_rep_parity_forces_set_periodic A q M hperiod
  have hprog : ∀ j, a+j*q ∈ A := by
    intro j
    induction j with
    | zero => simpa using ha
    | succ j ih =>
      have hnext := (hset (a+j*q) (by omega)).mp ih
      simpa only [Nat.succ_mul, Nat.add_assoc] using hnext
  have hl := progression_forces_large_rep A a q (K+N) hq hprog
  have hq' : 1 ≤ q := by omega
  have hm : K+N ≤ (K+N)*q := by nlinarith
  refine ⟨2*a+(K+N)*q, ?_, ?_⟩ <;> omega

/-- In the eventual-periodicity special case, the exact `ℕ∞` limsup
conclusion from the specification holds without assuming the specification. -/
theorem periodic_rep_parity_limsup (A : Set ℕ) (q M : ℕ)
    (hq : 0 < q) (hA : A.Infinite)
    (hperiod : ∀ n ≥ M, sumRep A (n+q) % 2 = sumRep A n % 2) :
    Filter.limsup (fun n => (sumRep A n : ℕ∞)) Filter.atTop = (⊤ : ℕ∞) := by
  apply ENat.eq_top_iff_forall_ge.mpr
  intro K
  apply Filter.le_limsup_of_frequently_le'
  apply Filter.frequently_atTop.mpr
  intro N
  obtain ⟨n,hn,hk⟩ := periodic_rep_parity_unbounded_on_tails A q M hq hA hperiod K N
  exact ⟨n,hn,ENat.natCast_le_natCast.mpr (Nat.le_of_lt hk)⟩

/-- The exact cofinite-basis conclusion, with the additional hypothesis that
representation parity is eventually periodic. -/
theorem erdos_28_of_periodic_rep_parity (A : Set ℕ) (hcof : (A+A)ᶜ.Finite)
    (q M : ℕ) (hq : 0 < q)
    (hperiod : ∀ n ≥ M, sumRep A (n+q) % 2 = sumRep A n % 2) :
    Filter.limsup (fun n => (sumRep A n : ℕ∞)) Filter.atTop = (⊤ : ℕ∞) := by
  have hA : A.Infinite := by
    intro hfinite
    exact (hfinite.add hfinite).not_infinite (Set.infinite_of_finite_compl hcof)
  exact periodic_rep_parity_limsup A q M hq hA hperiod

#print axioms rep_split
#print axioms rep_even_parity
#print axioms rep_odd_parity
#print axioms periodic_rep_parity_bounded_finite
#print axioms erdos_28_of_periodic_rep_parity

end Erdos28GeneratingParity
