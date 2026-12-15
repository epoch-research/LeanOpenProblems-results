import FormalConjecturesUtil
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Blocking sets from additive power maps

Let `d > 1`, and suppose the power map `x ↦ x^d` is additive on a finite
field `K`.  If `K` contains an element that is not a `(d-1)`-st power, the
two graphs `x ↦ x^d` and `x ↦ g*x^d`, together with their common vertical
point at infinity, block the Desarguesian plane with at most `d+1` points
on each line.  A common prime factor of `d-1` and `|Kˣ|` guarantees the
required non-power.  Positive powers of the characteristic are additive;
the Galois-field corollary gives bounds uniform in the extension degree
when a fixed exponent divides it.

These characteristic-dependent results do not settle the universal
problem for arbitrary projective planes.
-/
open Polynomial Configuration Projectivization Matrix
open scoped LinearAlgebra.Projectivization
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
namespace Erdos1159.PowerGraph

/-- An exponent larger than one for which the power map is additive. -/
class AdditiveExponent (K : Type*) [Field K] (d : ℕ) : Prop where
  one_lt : 1 < d
  add_pow : ∀ x y : K, (x + y)^d = x^d + y^d

variable (d : ℕ) (K : Type*) [Field K] [Finite K] [AdditiveExponent K d]
lemma exponent_one_lt (K : Type*) [Field K] [AdditiveExponent K d] : 1 < d := AdditiveExponent.one_lt K

/-- The additive part of the intersection equation of a line with a Frobenius graph. -/
noncomputable def powerForm (b c : K) : K →+ K where
  toFun x := b*x + c*x^d
  map_zero' := by
    have hp : d ≠ 0 := by have := exponent_one_lt d K; omega
    simp [hp]
  map_add' := by
    intro x y
    have hfrob : (x+y)^d=x^d+y^d := AdditiveExponent.add_pow x y
    simp only [hfrob]
    ring

lemma nonpower_nonzero {g : K} (hg : ¬ ∃ z : K, z^(d-1) = g) : g ≠ 0 := by
  intro h
  subst g
  apply hg
  refine ⟨0, ?_⟩
  have h : d - 1 ≠ 0 := by have := exponent_one_lt d K; omega
  simp [h]

/-- The two Frobenius forms cannot both have a nonzero kernel element. -/
lemma pair_not_both_nonzero_kernel (g b c x y : K)
    (hg : ¬ ∃ z : K, z^(d-1) = g) (hc : c ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hx0 : powerForm d K b c x = 0) (hy0 : powerForm d K b (c*g) y = 0) : False := by
  have hpexp : d - 1 + 1 = d := Nat.sub_add_cancel (by have := exponent_one_lt d K; omega)
  have hxp : x^d = x^(d-1)*x := by
    simpa only [hpexp] using (pow_succ x (d-1))
  have hyp : y^d = y^(d-1)*y := by
    simpa only [hpexp] using (pow_succ y (d-1))
  have hx1 : b + c*x^(d-1) = 0 := by
    have hfact : x*(b+c*x^(d-1))=0 := by
      calc
        _ = b*x+c*x^d := by rw [hxp]; ring
        _ = 0 := hx0
    exact (mul_eq_zero.mp hfact).resolve_left hx
  have hy1 : b + c*g*y^(d-1) = 0 := by
    have hfact : y*(b+c*g*y^(d-1))=0 := by
      calc
        _ = b*y+(c*g)*y^d := by rw [hyp]; ring
        _ = 0 := hy0
    exact (mul_eq_zero.mp hfact).resolve_left hy
  have heq : c*x^(d-1) = c*(g*y^(d-1)) := by linear_combination hx1 - hy1
  have hpows : x^(d-1) = g*y^(d-1) := (mul_left_cancel₀ hc) heq
  have hdiv : g = (x/y)^(d-1) := by
    rw [div_pow]
    apply (eq_div_iff (pow_ne_zero _ hy)).2
    exact hpows.symm
  exact hg ⟨x / y, hdiv.symm⟩

lemma either_injective (g b c : K) (hg : ¬ ∃ z : K, z^(d-1) = g) (hc : c ≠ 0) :
    Function.Injective (powerForm d K b c) ∨ Function.Injective (powerForm d K b (c*g)) := by
  classical
  by_contra h
  push Not at h
  have h1 : ¬ ∀ x : K, powerForm d K b c x = 0 → x = 0 := by
    intro hz
    exact h.1 ((injective_iff_map_eq_zero (powerForm d K b c)).2 hz)
  have h2 : ¬ ∀ y : K, powerForm d K b (c*g) y = 0 → y = 0 := by
    intro hz
    exact h.2 ((injective_iff_map_eq_zero (powerForm d K b (c*g))).2 hz)
  push Not at h1 h2
  obtain ⟨x, hx0, hx⟩ := h1
  obtain ⟨y, hy0, hy⟩ := h2
  exact pair_not_both_nonzero_kernel d K g b c x y hg hc hx hy hx0 hy0

noncomputable def frobPoly (a b c : K) : K[X] :=
  C a + monomial 1 b + monomial d c

lemma frobPoly_ne_zero (a b c : K) (hc : c ≠ 0) : frobPoly d K a b c ≠ 0 := by
  intro hz
  have hp0 : d ≠ 0 := by have := exponent_one_lt d K; omega
  have h1p : 1 ≠ d := by have := exponent_one_lt d K; omega
  have h := congrArg (fun f : K[X] => f.coeff d) hz
  simp [frobPoly, coeff_monomial, coeff_C, hp0, h1p] at h
  exact hc h

lemma frobPoly_degree_le (a b c : K) : (frobPoly d K a b c).natDegree ≤ d := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  have h1 : 1 ≠ n := by have := exponent_one_lt d K; omega
  have hp : d ≠ n := by omega
  have h0 : n ≠ 0 := by have := exponent_one_lt d K; omega
  simp [frobPoly, coeff_monomial, coeff_C, h1, hp, h0]

lemma frobPoly_eval (a b c x : K) :
    (frobPoly d K a b c).eval x = a + powerForm d K b c x := by
  simp [frobPoly, powerForm, eval_monomial, pow_one]
  ring

def rootFiber (a b c : K) : Set K := {x | a + powerForm d K b c x = 0}

lemma rootFiber_le_exponent (a b c : K) (hc : c ≠ 0) :
    (rootFiber d K a b c).ncard ≤ d := by
  have hsubset : rootFiber d K a b c ⊆ (frobPoly d K a b c).rootSet K := by
    intro x hx
    rw [mem_rootSet_of_ne (frobPoly_ne_zero d K a b c hc)]
    simpa [frobPoly_eval, rootFiber] using hx
  calc
    _ ≤ ((frobPoly d K a b c).rootSet K).ncard := Set.ncard_le_ncard hsubset
    _ ≤ (frobPoly d K a b c).natDegree := Polynomial.ncard_rootSet_le _ _
    _ ≤ d := frobPoly_degree_le d K a b c

lemma rootFiber_le_one (a b c : K) (hi : Function.Injective (powerForm d K b c)) :
    (rootFiber d K a b c).ncard ≤ 1 := by
  apply (Set.ncard_le_one).2
  intro x hx y hy
  apply hi
  change a + powerForm d K b c x = 0 at hx
  change a + powerForm d K b c y = 0 at hy
  linear_combination hx - hy

lemma rootFiber_nonempty (a b c : K) (hi : Function.Injective (powerForm d K b c)) :
    (rootFiber d K a b c).Nonempty := by
  obtain ⟨x, hx⟩ := (Finite.surjective_of_injective hi) (-a)
  refine ⟨x, ?_⟩
  change a + powerForm d K b c x = 0
  rw [hx]
  simp

lemma linearFiber_le_one (a b : K) (hab : a ≠ 0 ∨ b ≠ 0) :
    (rootFiber d K a b 0).ncard ≤ 1 := by
  apply (Set.ncard_le_one).2
  intro x hx y hy
  change a + (b*x + 0*x^d) = 0 at hx
  change a + (b*y + 0*y^d) = 0 at hy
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

def graphVector (t x : K) : Fin 3 → K := ![1, x, t*x^d]

lemma graphVector_ne_zero (t x : K) : graphVector d K t x ≠ 0 := by
  intro hv
  have h := congrFun hv 0
  simp [graphVector] at h

noncomputable def graphPoint (t x : K) : PG K :=
  Projectivization.mk K (graphVector d K t x) (graphVector_ne_zero d K t x)

noncomputable def verticalInfinity : PG K :=
  Projectivization.mk K ![0, 0, 1] (by simp)

lemma graphPoint_mem_line (t x : K) (w : Fin 3 → K) (hw : w ≠ 0) :
    graphPoint d K t x ∈ Projectivization.mk K w hw ↔
      x ∈ rootFiber d K (w 0) (w 1) ((w 2)*t) := by
  rw [graphPoint, Configuration.ofField.mem_iff, Projectivization.orthogonal_mk]
  simp [graphVector, dotProduct, Fin.sum_univ_three, rootFiber, powerForm]
  ring_nf

lemma infinity_mem_line (w : Fin 3 → K) (hw : w ≠ 0) :
    verticalInfinity K ∈ Projectivization.mk K w hw ↔ w 2 = 0 := by
  rw [verticalInfinity, Configuration.ofField.mem_iff, Projectivization.orthogonal_mk]
  simp [dotProduct, Fin.sum_univ_three]

noncomputable def graphSet (t : K) : Set (PG K) := Set.range (graphPoint d K t)
noncomputable def blockingSet (g : K) : Set (PG K) :=
  {verticalInfinity K} ∪ (graphSet d K 1 ∪ graphSet d K g)

lemma graph_inter_eq_image (t : K) (w : Fin 3 → K) (hw : w ≠ 0) :
    graphSet d K t ∩ {q : PG K | q ∈ Projectivization.mk K w hw} =
      graphPoint d K t '' rootFiber d K (w 0) (w 1) ((w 2)*t) := by
  ext q
  constructor
  · rintro ⟨⟨x, rfl⟩, hl⟩
    exact ⟨x, (graphPoint_mem_line d K t x w hw).mp hl, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, (graphPoint_mem_line d K t x w hw).mpr hx⟩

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
    (blockingSet d K g ∩ {q : PG K | q ∈ Projectivization.mk K w hw}).ncard ≤
      1 + (rootFiber d K (w 0) (w 1) (w 2)).ncard +
        (rootFiber d K (w 0) (w 1) ((w 2)*g)).ncard := by
  let A := graphPoint d K 1 '' rootFiber d K (w 0) (w 1) ((w 2)*1)
  let B := graphPoint d K g '' rootFiber d K (w 0) (w 1) ((w 2)*g)
  have hcover : blockingSet d K g ∩ {q : PG K | q ∈ Projectivization.mk K w hw} ⊆
      {verticalInfinity K} ∪ (A ∪ B) := by
    rintro q ⟨hp, hl⟩
    rcases hp with hp | hp | hp
    · exact Or.inl hp
    · exact Or.inr (Or.inl (by
        apply (graph_inter_eq_image d K 1 w hw).subset
        exact ⟨hp, hl⟩))
    · exact Or.inr (Or.inr (by
        apply (graph_inter_eq_image d K g w hw).subset
        exact ⟨hp, hl⟩))
  have hA : A.ncard ≤ (rootFiber d K (w 0) (w 1) ((w 2)*1)).ncard :=
    Set.ncard_image_le
  have hB : B.ncard ≤ (rootFiber d K (w 0) (w 1) ((w 2)*g)).ncard :=
    Set.ncard_image_le
  have hs := Set.ncard_le_ncard hcover
  have hUnion := Set.ncard_union_le {verticalInfinity K} (A ∪ B)
  have hAB := Set.ncard_union_le A B
  rw [Set.ncard_singleton] at hUnion
  simp only [mul_one] at hA
  omega

lemma line_upper_without_infinity (g : K) (w : Fin 3 → K) (hw : w ≠ 0) (hc : w 2 ≠ 0) :
    (blockingSet d K g ∩ {q : PG K | q ∈ Projectivization.mk K w hw}).ncard ≤
      (rootFiber d K (w 0) (w 1) (w 2)).ncard +
        (rootFiber d K (w 0) (w 1) ((w 2)*g)).ncard := by
  let A := graphPoint d K 1 '' rootFiber d K (w 0) (w 1) ((w 2)*1)
  let B := graphPoint d K g '' rootFiber d K (w 0) (w 1) ((w 2)*g)
  have hinf : verticalInfinity K ∉ Projectivization.mk K w hw := by
    intro hi
    exact hc ((infinity_mem_line K w hw).mp hi)
  have hcover : blockingSet d K g ∩ {q : PG K | q ∈ Projectivization.mk K w hw} ⊆ A ∪ B := by
    rintro q ⟨hp, hl⟩
    rcases hp with hp | hp | hp
    · simp only [Set.mem_singleton_iff] at hp
      subst q
      exact (hinf hl).elim
    · exact Or.inl (by
        apply (graph_inter_eq_image d K 1 w hw).subset
        exact ⟨hp, hl⟩)
    · exact Or.inr (by
        apply (graph_inter_eq_image d K g w hw).subset
        exact ⟨hp, hl⟩)
  have hA : A.ncard ≤ (rootFiber d K (w 0) (w 1) ((w 2)*1)).ncard :=
    Set.ncard_image_le
  have hB : B.ncard ≤ (rootFiber d K (w 0) (w 1) ((w 2)*g)).ncard :=
    Set.ncard_image_le
  have hs := Set.ncard_le_ncard hcover
  have hAB := Set.ncard_union_le A B
  simp only [mul_one] at hA
  omega

/-- The two graphs and the vertical point meet every line, in at most `d + 1` points. -/
theorem blocking (g : K) (hg : ¬ ∃ z : K, z^(d-1) = g) :
    ∀ l : PG K,
      1 ≤ (blockingSet d K g ∩ {q : PG K | q ∈ l}).ncard ∧
      (blockingSet d K g ∩ {q : PG K | q ∈ l}).ncard ≤ d + 1 := by
  classical
  intro l
  induction l using Projectivization.ind with
  | h w hw =>
    by_cases hc : w 2 = 0
    · have hpos : (blockingSet d K g ∩ {q : PG K | q ∈ Projectivization.mk K w hw}).Nonempty := by
        refine ⟨verticalInfinity K, ?_, ?_⟩
        · exact Or.inl rfl
        · exact (infinity_mem_line K w hw).mpr hc
      have hlinear := linearFiber_le_one d K (w 0) (w 1) (nonzero_first_two K w hw hc)
      have hu := line_upper_with_infinity d K g w hw
      simp only [hc, zero_mul] at hu
      have hp3 := exponent_one_lt d K
      constructor
      · exact (Set.ncard_pos).2 hpos
      · omega
    · have hpair := either_injective d K g (w 1) (w 2) hg hc
      have hfirst := rootFiber_le_exponent d K (w 0) (w 1) (w 2) hc
      have hsecond := rootFiber_le_exponent d K (w 0) (w 1) ((w 2)*g)
        (mul_ne_zero hc (nonpower_nonzero d K hg))
      have hu := line_upper_without_infinity d K g w hw hc
      rcases hpair with hi | hi
      · have hone := rootFiber_le_one d K (w 0) (w 1) (w 2) hi
        have hsome := rootFiber_nonempty d K (w 0) (w 1) (w 2) hi
        obtain ⟨x, hx⟩ := hsome
        have hx' : x ∈ rootFiber d K (w 0) (w 1) ((w 2)*1) := by simpa using hx
        have hpos : (blockingSet d K g ∩ {q : PG K | q ∈ Projectivization.mk K w hw}).Nonempty := by
          refine ⟨graphPoint d K 1 x, ?_, ?_⟩
          · exact Or.inr (Or.inl ⟨x, rfl⟩)
          · exact (graphPoint_mem_line d K 1 x w hw).mpr hx'
        exact ⟨(Set.ncard_pos).2 hpos, by omega⟩
      · have hone := rootFiber_le_one d K (w 0) (w 1) ((w 2)*g) hi
        have hsome := rootFiber_nonempty d K (w 0) (w 1) ((w 2)*g) hi
        obtain ⟨x, hx⟩ := hsome
        have hpos : (blockingSet d K g ∩ {q : PG K | q ∈ Projectivization.mk K w hw}).Nonempty := by
          refine ⟨graphPoint d K g x, ?_, ?_⟩
          · exact Or.inr (Or.inr ⟨x, rfl⟩)
          · exact (graphPoint_mem_line d K g x w hw).mpr hx
        exact ⟨(Set.ncard_pos).2 hpos, by omega⟩


/-- A non-(d-1)-power coefficient supplies a blocker of cap d+1. -/
theorem exists_blocking_of_nonpower (g : K) (hg : ¬ ∃ z : K, z^(d-1) = g) :
    ∃ S : Set (PG K), ∀ l : PG K,
      1 ≤ (S ∩ {q : PG K | q ∈ l}).ncard ∧
      (S ∩ {q : PG K | q ∈ l}).ncard ≤ d + 1 := by
  exact ⟨blockingSet d K g, blocking d K g hg⟩

/-- A common prime factor of d-1 and the unit-group order gives a non-power. -/
theorem exists_nonpower_of_common_factor (r : ℕ) [Fact r.Prime]
    (hrd : r ∣ d-1) (hrcard : r ∣ Nat.card Kˣ) :
    ∃ g : K, ¬ ∃ z : K, z^(d-1) = g := by
  classical
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := Kˣ) r hrcard
  have huone : u ≠ 1 := by
    intro h
    have horder := (orderOf_eq_one_iff).2 h
    have hp := (Fact.out : r.Prime).one_lt
    omega
  have hueq : u^(d-1) = 1 := (orderOf_dvd_iff_pow_eq_one).1 (by rw [hu]; exact hrd)
  have hun : (u : K) ≠ 1 := by
    intro h
    apply huone
    ext
    exact h
  have hupow : (u : K)^(d-1) = 1 := by
    have h := congrArg (fun v : Kˣ => (v : K)) hueq
    simpa using h
  have hnotinj : ¬ Function.Injective (fun x : K => x^(d-1)) := by
    intro hi
    apply hun
    apply hi
    simpa using hupow
  have hnotSurj : ¬ Function.Surjective (fun x : K => x^(d-1)) := by
    exact fun hs => hnotinj (Finite.injective_iff_surjective.mpr hs)
  simpa [Function.Surjective, eq_comm] using hnotSurj

/-- A common prime factor gives a blocker of cap d+1. -/
theorem exists_blocking_of_common_factor (r : ℕ) [Fact r.Prime]
    (hrd : r ∣ d-1) (hrcard : r ∣ Nat.card Kˣ) :
    ∃ S : Set (PG K), ∀ l : PG K,
      1 ≤ (S ∩ {q : PG K | q ∈ l}).ncard ∧
      (S ∩ {q : PG K | q ∈ l}).ncard ≤ d + 1 := by
  obtain ⟨g, hg⟩ := exists_nonpower_of_common_factor d K r hrd hrcard
  exact exists_blocking_of_nonpower d K g hg

/-- Non-coprime exponent and multiplicative-group order suffice. -/
theorem exists_blocking_of_not_coprime
    (h : ¬ Nat.Coprime (d-1) (Nat.card Kˣ)) :
    ∃ S : Set (PG K), ∀ l : PG K,
      1 ≤ (S ∩ {q : PG K | q ∈ l}).ncard ∧
      (S ∩ {q : PG K | q ∈ l}).ncard ≤ d + 1 := by
  have hgcd : Nat.gcd (d-1) (Nat.card Kˣ) ≠ 1 := h
  obtain ⟨r, hrprime, hrgcd⟩ := Nat.exists_prime_and_dvd hgcd
  letI : Fact r.Prime := ⟨hrprime⟩
  exact exists_blocking_of_common_factor d K r
    (dvd_trans hrgcd (Nat.gcd_dvd_left _ _))
    (dvd_trans hrgcd (Nat.gcd_dvd_right _ _))

section PrimePower
variable (p k : ℕ) [Fact p.Prime]
variable (F : Type*) [Field F] [Finite F] [CharP F p]

/-- Positive powers of the characteristic are additive exponents. -/
theorem primePowerExponent (hk : k ≠ 0) : AdditiveExponent F (p^k) where
  one_lt := Nat.one_lt_pow hk (Fact.out : p.Prime).one_lt
  add_pow := by intro x y; exact add_pow_char_pow x y p k

/-- Any suitable common prime factor produces a bounded blocker for all
finite fields of a fixed characteristic. -/
theorem prime_power_blocking (hk : k ≠ 0) (r : ℕ) [Fact r.Prime]
    (hrd : r ∣ p^k-1) (hrcard : r ∣ Nat.card Fˣ) :
    ∃ S : Set (PG F), ∀ l : PG F,
      1 ≤ (S ∩ {q : PG F | q ∈ l}).ncard ∧
      (S ∩ {q : PG F | q ∈ l}).ncard ≤ p^k + 1 := by
  letI : AdditiveExponent F (p^k) := primePowerExponent p k F hk
  exact exists_blocking_of_common_factor (p^k) F r hrd hrcard

/-- Non-coprimality is a convenient form of the criterion for prime powers. -/
theorem prime_power_blocking_of_not_coprime (hk : k ≠ 0)
    (h : ¬ Nat.Coprime (p^k-1) (Nat.card Fˣ)) :
    ∃ S : Set (PG F), ∀ l : PG F,
      1 ≤ (S ∩ {q : PG F | q ∈ l}).ncard ∧
      (S ∩ {q : PG F | q ∈ l}).ncard ≤ p^k + 1 := by
  letI : AdditiveExponent F (p^k) := primePowerExponent p k F hk
  exact exists_blocking_of_not_coprime (p^k) F h

/-- If a positive exponent k divides the extension degree n and p^k>2,
then the same construction gives the bound p^k+1 in GF(p^n). -/
theorem galois_multiple_blocking (hk : k ≠ 0) (hpk : 2 < p^k)
    (n : ℕ) (hn : n ≠ 0) (hkn : k ∣ n) :
    ∃ S : Set (PG (GaloisField p n)), ∀ l : PG (GaloisField p n),
      1 ≤ (S ∩ {q : PG (GaloisField p n) | q ∈ l}).ncard ∧
      (S ∩ {q : PG (GaloisField p n) | q ∈ l}).ncard ≤ p^k + 1 := by
  apply prime_power_blocking_of_not_coprime p k (GaloisField p n) hk
  intro hc
  have hdvd : p^k - 1 ∣ Nat.card (GaloisField p n)ˣ := by
    rw [Nat.card_units, GaloisField.card p n hn]
    exact Nat.pow_sub_one_dvd_pow_sub_one p hkn
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_eq_left hdvd] at hc
  omega

end PrimePower

end Erdos1159.PowerGraph


namespace Erdos1159.PowerGraph

variable (p d : ℕ) [Fact p.Prime] [AdditiveExponent (ZMod p) d]

/-- On a prime field, a nontrivial additive exponent is at least the characteristic. -/
theorem exponent_ge_characteristic : p ≤ d := by
  classical
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hd : 1 < d := AdditiveExponent.one_lt (ZMod p)
  let f : ZMod p →+ ZMod p := {
    toFun := fun x => x^d
    map_zero' := by
      have hd0 : d ≠ 0 := by omega
      simp [hd0]
    map_add' := by intro x y; exact AdditiveExponent.add_pow x y }
  have hall : ∀ x : ZMod p, x^d = x := by
    intro x
    have hv := f.map_nsmul x.val 1
    have hf : f (x.val : ZMod p) = (x.val : ZMod p) := by
      simpa [nsmul_eq_mul, f] using hv
    simpa [ZMod.natCast_zmod_val, f] using hf
  let poly : (ZMod p)[X] := X^d - X
  have hne : poly ≠ 0 := by
    intro heq
    have hc := congrArg (fun F : (ZMod p)[X] => F.coeff d) heq
    have h1d : 1 ≠ d := by omega
    simp [poly, coeff_sub, coeff_X_pow, coeff_X, h1d] at hc
  have hroots : poly.rootSet (ZMod p) = Set.univ := by
    ext x
    simp only [Set.mem_univ, iff_true, mem_rootSet_of_ne hne]
    simp only [poly, map_sub, aeval_X_pow, aeval_X, sub_eq_zero]
    exact hall x
  have hdegree : poly.natDegree ≤ d := by
    calc
      _ ≤ max (X^d : (ZMod p)[X]).natDegree (X : (ZMod p)[X]).natDegree := natDegree_sub_le _ _
      _ = d := by rw [natDegree_X_pow, natDegree_X, max_eq_left (by omega : 1 ≤ d)]
  have hcard := Polynomial.ncard_rootSet_le poly (ZMod p)
  rw [hroots, Set.ncard_univ, Nat.card_eq_fintype_card, ZMod.card] at hcard
  omega

/-- No fixed exponent can satisfy this method's hypotheses over every prime field. -/
theorem no_uniform_exponent :
    ¬ ∃ D : ℕ, ∀ (p : ℕ) [Fact p.Prime],
      ∃ d : ℕ, d ≤ D ∧ AdditiveExponent (ZMod p) d := by
  rintro ⟨D, hD⟩
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (D+1)
  letI : Fact p.Prime := ⟨hprime⟩
  obtain ⟨d, hle, hadd⟩ := hD p
  letI : AdditiveExponent (ZMod p) d := hadd
  have hpd := exponent_ge_characteristic p d
  omega


end Erdos1159.PowerGraph

namespace Erdos1159.PowerGraph

variable (p d : ℕ) [Fact p.Prime] [AdditiveExponent (ZMod p) d]

lemma prime_power_identity (x : ZMod p) : x^d = x := by
  letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hd : 1 < d := AdditiveExponent.one_lt (ZMod p)
  let f : ZMod p →+ ZMod p := {
    toFun := fun x => x^d
    map_zero' := by
      have hd0 : d ≠ 0 := by omega
      simp [hd0]
    map_add' := by intro x y; exact AdditiveExponent.add_pow x y }
  have hv := f.map_nsmul x.val 1
  have hf : f (x.val : ZMod p) = (x.val : ZMod p) := by
    simpa [nsmul_eq_mul, f] using hv
  simpa [ZMod.natCast_zmod_val, f] using hf

lemma graph_inj (g : ZMod p) : Function.Injective (graphPoint d (ZMod p) g) := by
  intro x y h
  change Projectivization.mk (ZMod p) (graphVector d (ZMod p) g x) _ =
    Projectivization.mk (ZMod p) (graphVector d (ZMod p) g y) _ at h
  obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' (ZMod p) _ _ _ _).1 h
  have ha0 := congrFun ha 0
  have ha1 := congrFun ha 1
  simp [graphVector, Pi.smul_apply, smul_eq_mul] at ha0 ha1
  simpa [ha0] using ha1.symm

/-- In a prime field this particular graph construction has a line with at
least p selected points, regardless of the second coefficient. -/
theorem actual_graph_has_rich_line (g : ZMod p) :
    ∃ l : PG (ZMod p),
      p ≤ (blockingSet d (ZMod p) g ∩ {q : PG (ZMod p) | q ∈ l}).ncard := by
  classical
  let w : Fin 3 → ZMod p := ![0, 1, -1]
  have hw : w ≠ 0 := by
    intro h
    have h1 := congrFun h 1
    simp [w] at h1
  let l : PG (ZMod p) := Projectivization.mk (ZMod p) w hw
  have hs : graphSet d (ZMod p) 1 ⊆
      blockingSet d (ZMod p) g ∩ {q : PG (ZMod p) | q ∈ l} := by
    rintro q ⟨x, rfl⟩
    refine ⟨Or.inr (Or.inl ⟨x, rfl⟩), ?_⟩
    change graphPoint d (ZMod p) 1 x ∈ Projectivization.mk (ZMod p) w hw
    rw [graphPoint_mem_line]
    simp [rootFiber, powerForm, w, prime_power_identity p d x]
  have hr : (graphSet d (ZMod p) 1).ncard = p := by
    rw [graphSet, Set.ncard_range_of_injective (graph_inj p d 1),
      Nat.card_eq_fintype_card, ZMod.card]
  refine ⟨l, ?_⟩
  calc
    p = (graphSet d (ZMod p) 1).ncard := hr.symm
    _ ≤ _ := Set.ncard_le_ncard hs


end Erdos1159.PowerGraph

namespace Erdos1159.PowerGraph

/-- For a prime p above C, this particular graph set cannot have cap C. -/
theorem actual_graph_beats_constant (C p d : ℕ) [Fact p.Prime]
    [AdditiveExponent (ZMod p) d] (hp : C < p) (g : ZMod p) :
    ∃ l : PG (ZMod p),
      C < (blockingSet d (ZMod p) g ∩ {q : PG (ZMod p) | q ∈ l}).ncard := by
  obtain ⟨l, hl⟩ := actual_graph_has_rich_line p d g
  exact ⟨l, lt_of_lt_of_le hp hl⟩

end Erdos1159.PowerGraph
