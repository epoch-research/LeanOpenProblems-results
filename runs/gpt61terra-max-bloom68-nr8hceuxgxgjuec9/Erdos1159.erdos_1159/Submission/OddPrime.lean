import FormalConjecturesUtil
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Data.Set.Card.Arithmetic

/-!
# A (p+1)-blocking set over finite fields of odd characteristic p

This is a construction in the Desarguesian projective plane over a finite field
of odd prime characteristic.  It does not address arbitrary finite projective
planes or give a bound independent of the characteristic.

Take a nonsquare `g`.  The blocking set consists of the points on the two
Frobenius graphs `x ↦ x^p` and `x ↦ g*x^p`, together with the common vertical
point at infinity.  For a nonvertical line, the two associated additive maps
cannot both have nonzero kernels: otherwise `g` would be a `(p-1)`-st power,
hence a square.  Thus one map is bijective (one root), whereas the other
polynomial has at most `p` roots.  Vertical lines have at most three points.
-/

open Polynomial Configuration Projectivization Matrix
open scoped LinearAlgebra.Projectivization

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

namespace Erdos1159.OddPrime

variable (p : ℕ) [Fact p.Prime]
variable (K : Type*) [Field K] [Finite K] [CharP K p]

lemma prime_one_lt : 1 < p := (Fact.out : p.Prime).one_lt

lemma odd_prime_three_le (hp : Odd p) : 3 ≤ p :=
  ((Fact.out : p.Prime).odd_iff).mp hp

/-- The additive part of the intersection equation of a line with a Frobenius graph. -/
noncomputable def primeForm (b c : K) : K →+ K where
  toFun x := b*x + c*x^p
  map_zero' := by
    have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    simp [hp]
  map_add' := by
    intro x y
    have hfrob : (x+y)^p=x^p+y^p := add_pow_char _ _ p
    simp only [hfrob]
    ring

lemma nonsquare_nonzero {g : K} (hg : ¬ IsSquare g) : g ≠ 0 := by
  intro h
  subst g
  apply hg
  rw [isSquare_iff_exists_sq]
  exact ⟨0, by simp⟩

/-- The two Frobenius forms cannot both have a nonzero kernel element. -/
lemma pair_not_both_nonzero_kernel (hp : Odd p) (g b c x y : K)
    (hg : ¬ IsSquare g) (hc : c ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hx0 : primeForm p K b c x = 0) (hy0 : primeForm p K b (c*g) y = 0) : False := by
  have hpexp : p - 1 + 1 = p := Nat.sub_add_cancel (by have := prime_one_lt p; omega)
  have hxp : x^p = x^(p-1)*x := by
    simpa only [hpexp] using (pow_succ x (p-1))
  have hyp : y^p = y^(p-1)*y := by
    simpa only [hpexp] using (pow_succ y (p-1))
  have hx1 : b + c*x^(p-1) = 0 := by
    have hfact : x*(b+c*x^(p-1))=0 := by
      calc
        _ = b*x+c*x^p := by rw [hxp]; ring
        _ = 0 := hx0
    exact (mul_eq_zero.mp hfact).resolve_left hx
  have hy1 : b + c*g*y^(p-1) = 0 := by
    have hfact : y*(b+c*g*y^(p-1))=0 := by
      calc
        _ = b*y+(c*g)*y^p := by rw [hyp]; ring
        _ = 0 := hy0
    exact (mul_eq_zero.mp hfact).resolve_left hy
  have heq : c*x^(p-1) = c*(g*y^(p-1)) := by linear_combination hx1 - hy1
  have hpows : x^(p-1) = g*y^(p-1) := (mul_left_cancel₀ hc) heq
  have hdiv : g = (x/y)^(p-1) := by
    rw [div_pow]
    apply (eq_div_iff (pow_ne_zero _ hy)).2
    exact hpows.symm
  apply hg
  rw [hdiv]
  exact (Nat.Odd.sub_odd hp odd_one).isSquare_pow (x/y)

lemma either_injective (hp : Odd p) (g b c : K) (hg : ¬ IsSquare g) (hc : c ≠ 0) :
    Function.Injective (primeForm p K b c) ∨ Function.Injective (primeForm p K b (c*g)) := by
  classical
  by_contra h
  push Not at h
  have h1 : ¬ ∀ x : K, primeForm p K b c x = 0 → x = 0 := by
    intro hz
    exact h.1 ((injective_iff_map_eq_zero (primeForm p K b c)).2 hz)
  have h2 : ¬ ∀ y : K, primeForm p K b (c*g) y = 0 → y = 0 := by
    intro hz
    exact h.2 ((injective_iff_map_eq_zero (primeForm p K b (c*g))).2 hz)
  push Not at h1 h2
  obtain ⟨x, hx0, hx⟩ := h1
  obtain ⟨y, hy0, hy⟩ := h2
  exact pair_not_both_nonzero_kernel p K hp g b c x y hg hc hx hy hx0 hy0

noncomputable def frobPoly (a b c : K) : K[X] :=
  C a + monomial 1 b + monomial p c

lemma frobPoly_ne_zero (a b c : K) (hc : c ≠ 0) : frobPoly p K a b c ≠ 0 := by
  intro hz
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have h1p : 1 ≠ p := by have := prime_one_lt p; omega
  have h := congrArg (fun f : K[X] => f.coeff p) hz
  simp [frobPoly, coeff_monomial, coeff_C, hp0, h1p] at h
  exact hc h

lemma frobPoly_degree_le (a b c : K) : (frobPoly p K a b c).natDegree ≤ p := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  have h1 : 1 ≠ n := by have := prime_one_lt p; omega
  have hp : p ≠ n := by omega
  have h0 : n ≠ 0 := by have := prime_one_lt p; omega
  simp [frobPoly, coeff_monomial, coeff_C, h1, hp, h0]

lemma frobPoly_eval (a b c x : K) :
    (frobPoly p K a b c).eval x = a + primeForm p K b c x := by
  simp [frobPoly, primeForm, eval_monomial, pow_one]
  ring

def rootFiber (a b c : K) : Set K := {x | a + primeForm p K b c x = 0}

lemma rootFiber_le_prime (a b c : K) (hc : c ≠ 0) :
    (rootFiber p K a b c).ncard ≤ p := by
  have hsubset : rootFiber p K a b c ⊆ (frobPoly p K a b c).rootSet K := by
    intro x hx
    rw [mem_rootSet_of_ne (frobPoly_ne_zero p K a b c hc)]
    simpa [frobPoly_eval, rootFiber] using hx
  calc
    _ ≤ ((frobPoly p K a b c).rootSet K).ncard := Set.ncard_le_ncard hsubset
    _ ≤ (frobPoly p K a b c).natDegree := Polynomial.ncard_rootSet_le _ _
    _ ≤ p := frobPoly_degree_le p K a b c

lemma rootFiber_le_one (a b c : K) (hi : Function.Injective (primeForm p K b c)) :
    (rootFiber p K a b c).ncard ≤ 1 := by
  apply (Set.ncard_le_one).2
  intro x hx y hy
  apply hi
  change a + primeForm p K b c x = 0 at hx
  change a + primeForm p K b c y = 0 at hy
  linear_combination hx - hy

lemma rootFiber_nonempty (a b c : K) (hi : Function.Injective (primeForm p K b c)) :
    (rootFiber p K a b c).Nonempty := by
  obtain ⟨x, hx⟩ := (Finite.surjective_of_injective hi) (-a)
  refine ⟨x, ?_⟩
  change a + primeForm p K b c x = 0
  rw [hx]
  simp

lemma linearFiber_le_one (a b : K) (hab : a ≠ 0 ∨ b ≠ 0) :
    (rootFiber p K a b 0).ncard ≤ 1 := by
  apply (Set.ncard_le_one).2
  intro x hx y hy
  change a + (b*x + 0*x^p) = 0 at hx
  change a + (b*y + 0*y^p) = 0 at hy
  simp only [zero_mul, add_zero] at hx hy
  by_cases hb : b = 0
  · subst b
    simp only [zero_mul, add_zero] at hx
    exact (hab.resolve_right (not_not_intro rfl) hx).elim
  · apply (mul_left_cancel₀ hb)
    linear_combination hx - hy


/-- Both points and lines are projective classes of nonzero triples; incidence
is Mathlib's `Configuration.ofField` dot-product incidence. -/
abbrev PG := ℙ K (Fin 3 → K)

/-- This incidence structure is the actual Desarguesian projective plane. -/
@[instance_reducible] noncomputable def desarguesian_plane : ProjectivePlane (PG K) (PG K) := by
  classical
  infer_instance

def graphVector (t x : K) : Fin 3 → K := ![1, x, t*x^p]

lemma graphVector_ne_zero (t x : K) : graphVector p K t x ≠ 0 := by
  intro hv
  have h := congrFun hv 0
  simp [graphVector] at h

noncomputable def graphPoint (t x : K) : PG K :=
  Projectivization.mk K (graphVector p K t x) (graphVector_ne_zero p K t x)

noncomputable def verticalInfinity : PG K :=
  Projectivization.mk K ![0, 0, 1] (by simp)

lemma graphPoint_mem_line (t x : K) (w : Fin 3 → K) (hw : w ≠ 0) :
    graphPoint p K t x ∈ Projectivization.mk K w hw ↔
      x ∈ rootFiber p K (w 0) (w 1) ((w 2)*t) := by
  rw [graphPoint, Configuration.ofField.mem_iff, Projectivization.orthogonal_mk]
  simp [graphVector, dotProduct, Fin.sum_univ_three, rootFiber, primeForm]
  ring_nf

lemma infinity_mem_line (w : Fin 3 → K) (hw : w ≠ 0) :
    verticalInfinity K ∈ Projectivization.mk K w hw ↔ w 2 = 0 := by
  rw [verticalInfinity, Configuration.ofField.mem_iff, Projectivization.orthogonal_mk]
  simp [dotProduct, Fin.sum_univ_three]

noncomputable def graphSet (t : K) : Set (PG K) := Set.range (graphPoint p K t)
noncomputable def blockingSet (g : K) : Set (PG K) :=
  {verticalInfinity K} ∪ (graphSet p K 1 ∪ graphSet p K g)

lemma graph_inter_eq_image (t : K) (w : Fin 3 → K) (hw : w ≠ 0) :
    graphSet p K t ∩ {q : PG K | q ∈ Projectivization.mk K w hw} =
      graphPoint p K t '' rootFiber p K (w 0) (w 1) ((w 2)*t) := by
  ext q
  constructor
  · rintro ⟨⟨x, rfl⟩, hl⟩
    exact ⟨x, (graphPoint_mem_line p K t x w hw).mp hl, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, (graphPoint_mem_line p K t x w hw).mpr hx⟩

lemma nonzero_first_two (w : Fin 3 → K) (hw : w ≠ 0) (hc : w 2 = 0) :
    w 0 ≠ 0 ∨ w 1 ≠ 0 := by
  by_contra h
  push Not at h
  apply hw
  funext i
  fin_cases i
  · exact h.1
  · exact h.2
  · exact hc

lemma line_upper_with_infinity (g : K) (w : Fin 3 → K) (hw : w ≠ 0) :
    (blockingSet p K g ∩ {q : PG K | q ∈ Projectivization.mk K w hw}).ncard ≤
      1 + (rootFiber p K (w 0) (w 1) (w 2)).ncard +
        (rootFiber p K (w 0) (w 1) ((w 2)*g)).ncard := by
  let A := graphPoint p K 1 '' rootFiber p K (w 0) (w 1) ((w 2)*1)
  let B := graphPoint p K g '' rootFiber p K (w 0) (w 1) ((w 2)*g)
  have hcover : blockingSet p K g ∩ {q : PG K | q ∈ Projectivization.mk K w hw} ⊆
      {verticalInfinity K} ∪ (A ∪ B) := by
    rintro q ⟨hp, hl⟩
    rcases hp with hp | hp | hp
    · exact Or.inl hp
    · exact Or.inr (Or.inl (by
        apply (graph_inter_eq_image p K 1 w hw).subset
        exact ⟨hp, hl⟩))
    · exact Or.inr (Or.inr (by
        apply (graph_inter_eq_image p K g w hw).subset
        exact ⟨hp, hl⟩))
  have hA : A.ncard ≤ (rootFiber p K (w 0) (w 1) ((w 2)*1)).ncard :=
    Set.ncard_image_le
  have hB : B.ncard ≤ (rootFiber p K (w 0) (w 1) ((w 2)*g)).ncard :=
    Set.ncard_image_le
  have hs := Set.ncard_le_ncard hcover
  have hUnion := Set.ncard_union_le {verticalInfinity K} (A ∪ B)
  have hAB := Set.ncard_union_le A B
  rw [Set.ncard_singleton] at hUnion
  simp only [mul_one] at hA
  omega

lemma line_upper_without_infinity (g : K) (w : Fin 3 → K) (hw : w ≠ 0) (hc : w 2 ≠ 0) :
    (blockingSet p K g ∩ {q : PG K | q ∈ Projectivization.mk K w hw}).ncard ≤
      (rootFiber p K (w 0) (w 1) (w 2)).ncard +
        (rootFiber p K (w 0) (w 1) ((w 2)*g)).ncard := by
  let A := graphPoint p K 1 '' rootFiber p K (w 0) (w 1) ((w 2)*1)
  let B := graphPoint p K g '' rootFiber p K (w 0) (w 1) ((w 2)*g)
  have hinf : verticalInfinity K ∉ Projectivization.mk K w hw := by
    intro hi
    exact hc ((infinity_mem_line K w hw).mp hi)
  have hcover : blockingSet p K g ∩ {q : PG K | q ∈ Projectivization.mk K w hw} ⊆ A ∪ B := by
    rintro q ⟨hp, hl⟩
    rcases hp with hp | hp | hp
    · simp only [Set.mem_singleton_iff] at hp
      subst q
      exact (hinf hl).elim
    · exact Or.inl (by
        apply (graph_inter_eq_image p K 1 w hw).subset
        exact ⟨hp, hl⟩)
    · exact Or.inr (by
        apply (graph_inter_eq_image p K g w hw).subset
        exact ⟨hp, hl⟩)
  have hA : A.ncard ≤ (rootFiber p K (w 0) (w 1) ((w 2)*1)).ncard :=
    Set.ncard_image_le
  have hB : B.ncard ≤ (rootFiber p K (w 0) (w 1) ((w 2)*g)).ncard :=
    Set.ncard_image_le
  have hs := Set.ncard_le_ncard hcover
  have hAB := Set.ncard_union_le A B
  simp only [mul_one] at hA
  omega

/-- The two graphs and the vertical point meet every line, in at most `p + 1` points. -/
theorem blocking (hp : Odd p) (g : K) (hg : ¬ IsSquare g) :
    ∀ l : PG K,
      1 ≤ (blockingSet p K g ∩ {q : PG K | q ∈ l}).ncard ∧
      (blockingSet p K g ∩ {q : PG K | q ∈ l}).ncard ≤ p + 1 := by
  classical
  intro l
  induction l using Projectivization.ind with
  | h w hw =>
    by_cases hc : w 2 = 0
    · have hpos : (blockingSet p K g ∩ {q : PG K | q ∈ Projectivization.mk K w hw}).Nonempty := by
        refine ⟨verticalInfinity K, ?_, ?_⟩
        · exact Or.inl rfl
        · exact (infinity_mem_line K w hw).mpr hc
      have hlinear := linearFiber_le_one p K (w 0) (w 1) (nonzero_first_two K w hw hc)
      have hu := line_upper_with_infinity p K g w hw
      simp only [hc, zero_mul] at hu
      have hp3 := odd_prime_three_le p hp
      constructor
      · exact (Set.ncard_pos).2 hpos
      · omega
    · have hpair := either_injective p K hp g (w 1) (w 2) hg hc
      have hfirst := rootFiber_le_prime p K (w 0) (w 1) (w 2) hc
      have hsecond := rootFiber_le_prime p K (w 0) (w 1) ((w 2)*g)
        (mul_ne_zero hc (nonsquare_nonzero K hg))
      have hu := line_upper_without_infinity p K g w hw hc
      rcases hpair with hi | hi
      · have hone := rootFiber_le_one p K (w 0) (w 1) (w 2) hi
        have hsome := rootFiber_nonempty p K (w 0) (w 1) (w 2) hi
        obtain ⟨x, hx⟩ := hsome
        have hx' : x ∈ rootFiber p K (w 0) (w 1) ((w 2)*1) := by simpa using hx
        have hpos : (blockingSet p K g ∩ {q : PG K | q ∈ Projectivization.mk K w hw}).Nonempty := by
          refine ⟨graphPoint p K 1 x, ?_, ?_⟩
          · exact Or.inr (Or.inl ⟨x, rfl⟩)
          · exact (graphPoint_mem_line p K 1 x w hw).mpr hx'
        exact ⟨(Set.ncard_pos).2 hpos, by omega⟩
      · have hone := rootFiber_le_one p K (w 0) (w 1) ((w 2)*g) hi
        have hsome := rootFiber_nonempty p K (w 0) (w 1) ((w 2)*g) hi
        obtain ⟨x, hx⟩ := hsome
        have hpos : (blockingSet p K g ∩ {q : PG K | q ∈ Projectivization.mk K w hw}).Nonempty := by
          refine ⟨graphPoint p K g x, ?_, ?_⟩
          · exact Or.inr (Or.inr ⟨x, rfl⟩)
          · exact (graphPoint_mem_line p K g x w hw).mpr hx
        exact ⟨(Set.ncard_pos).2 hpos, by omega⟩

/-- Every finite field of odd prime characteristic has a `(p+1)`-blocking set
in its Desarguesian projective plane, with the standard dot-product incidence. -/
theorem exists_blocking (hp : Odd p) :
    ∃ S : Set (PG K), ∀ l : PG K,
      1 ≤ (S ∩ {q : PG K | q ∈ l}).ncard ∧
      (S ∩ {q : PG K | q ∈ l}).ncard ≤ p + 1 := by
  have hpne : p ≠ 2 := by have := odd_prime_three_le p hp; omega
  have hchar : ringChar K ≠ 2 := by rw [ringChar.eq K p]; exact hpne
  obtain ⟨g, hg⟩ := FiniteField.exists_nonsquare (F := K) hchar
  exact ⟨blockingSet p K g, blocking p K hp g hg⟩

/-- A version with primality as an ordinary hypothesis rather than a typeclass. -/
theorem exists_blocking_of_odd_prime (p : ℕ) (hprime : p.Prime) (hodd : Odd p)
    (K : Type*) [Field K] [Finite K] [CharP K p] :
    ∃ S : Set (PG K), ∀ l : PG K,
      1 ≤ (S ∩ {q : PG K | q ∈ l}).ncard ∧
      (S ∩ {q : PG K | q ∈ l}).ncard ≤ p + 1 := by
  letI : Fact p.Prime := ⟨hprime⟩
  exact exists_blocking p K hodd

/-- Explicit specialization to all finite Galois fields of odd characteristic. -/
theorem galois_blocking (hp : Odd p) (h : ℕ) :
    ∃ S : Set (PG (GaloisField p h)), ∀ l : PG (GaloisField p h),
      1 ≤ (S ∩ {q : PG (GaloisField p h) | q ∈ l}).ncard ∧
      (S ∩ {q : PG (GaloisField p h) | q ∈ l}).ncard ≤ p + 1 := by
  exact exists_blocking p _ hp

/-- For each fixed odd prime, the Galois-plane bound is uniform in the extension degree. -/
theorem galois_uniform (hp : Odd p) :
    ∃ C : ℕ, 1 < C ∧ ∀ h : ℕ,
      ∃ S : Set (PG (GaloisField p h)), ∀ l : PG (GaloisField p h),
        1 ≤ (S ∩ {q : PG (GaloisField p h) | q ∈ l}).ncard ∧
        (S ∩ {q : PG (GaloisField p h) | q ∈ l}).ncard ≤ C := by
  refine ⟨p + 1, ?_, galois_blocking p hp⟩
  have h := prime_one_lt p
  omega


end Erdos1159.OddPrime
