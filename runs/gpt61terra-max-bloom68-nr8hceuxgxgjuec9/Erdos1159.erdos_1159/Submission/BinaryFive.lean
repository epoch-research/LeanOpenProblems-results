import Submission.BinarySix

/-!
# A five-blocker in many binary projective planes

If a finite field `K` has characteristic two and its multiplicative group
has order divisible by three, then two fourth-Frobenius graphs, together
with their vertical point at infinity, block the Desarguesian plane with
at most five points per line.  In particular this applies to Galois fields
of positive even degree over `ZMod 2`; the degree-zero case is treated
separately with a whole projective line.

This result concerns a family of Desarguesian planes and does not settle
the universal problem for arbitrary finite projective planes.
-/

open Polynomial Configuration Projectivization Matrix
open scoped LinearAlgebra.Projectivization
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false
namespace Erdos1159.BinaryFive
variable (K : Type*) [Field K] [Finite K] [CharP K 2]
local instance : Fact (Nat.Prime 2) := ⟨by norm_num⟩

/-- The additive part of the intersection equation of a line with a Frobenius graph. -/
noncomputable def quarticForm (b c : K) : K →+ K where
  toFun x := b*x + c*x^4
  map_zero' := by
    have hp : 4 ≠ 0 := by norm_num
    simp [hp]
  map_add' := by
    intro x y
    have hfrob : (x+y)^4=x^4+y^4 := by
      simpa using (add_pow_char_pow x y 2 2)
    simp only [hfrob]
    ring

lemma noncube_nonzero {g : K} (hg : ¬ ∃ z : K, z^3 = g) : g ≠ 0 := by
  intro h
  subst g
  apply hg
  exact ⟨0, by simp⟩

/-- The two Frobenius forms cannot both have a nonzero kernel element. -/
lemma pair_not_both_nonzero_kernel (g b c x y : K)
    (hg : ¬ ∃ z : K, z^3 = g) (hc : c ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hx0 : quarticForm K b c x = 0) (hy0 : quarticForm K b (c*g) y = 0) : False := by
  have hpexp : 4 - 1 + 1 = 4 := Nat.sub_add_cancel (by omega)
  have hxp : x^4 = x^(4-1)*x := by
    simpa only [hpexp] using (pow_succ x (4-1))
  have hyp : y^4 = y^(4-1)*y := by
    simpa only [hpexp] using (pow_succ y (4-1))
  have hx1 : b + c*x^(4-1) = 0 := by
    have hfact : x*(b+c*x^(4-1))=0 := by
      calc
        _ = b*x+c*x^4 := by rw [hxp]; ring
        _ = 0 := hx0
    exact (mul_eq_zero.mp hfact).resolve_left hx
  have hy1 : b + c*g*y^(4-1) = 0 := by
    have hfact : y*(b+c*g*y^(4-1))=0 := by
      calc
        _ = b*y+(c*g)*y^4 := by rw [hyp]; ring
        _ = 0 := hy0
    exact (mul_eq_zero.mp hfact).resolve_left hy
  have heq : c*x^(4-1) = c*(g*y^(4-1)) := by linear_combination hx1 - hy1
  have hpows : x^(4-1) = g*y^(4-1) := (mul_left_cancel₀ hc) heq
  have hdiv : g = (x/y)^(4-1) := by
    rw [div_pow]
    apply (eq_div_iff (pow_ne_zero _ hy)).2
    exact hpows.symm
  exact hg ⟨x / y, by simpa using hdiv.symm⟩

lemma either_injective (g b c : K) (hg : ¬ ∃ z : K, z^3 = g) (hc : c ≠ 0) :
    Function.Injective (quarticForm K b c) ∨ Function.Injective (quarticForm K b (c*g)) := by
  classical
  by_contra h
  push Not at h
  have h1 : ¬ ∀ x : K, quarticForm K b c x = 0 → x = 0 := by
    intro hz
    exact h.1 ((injective_iff_map_eq_zero (quarticForm K b c)).2 hz)
  have h2 : ¬ ∀ y : K, quarticForm K b (c*g) y = 0 → y = 0 := by
    intro hz
    exact h.2 ((injective_iff_map_eq_zero (quarticForm K b (c*g))).2 hz)
  push Not at h1 h2
  obtain ⟨x, hx0, hx⟩ := h1
  obtain ⟨y, hy0, hy⟩ := h2
  exact pair_not_both_nonzero_kernel K g b c x y hg hc hx hy hx0 hy0

noncomputable def quarticPoly (a b c : K) : K[X] :=
  C a + monomial 1 b + monomial 4 c

lemma quarticPoly_ne_zero (a b c : K) (hc : c ≠ 0) : quarticPoly K a b c ≠ 0 := by
  intro hz
  have hp0 : 4 ≠ 0 := by norm_num
  have h1p : 1 ≠ 4 := by omega
  have h := congrArg (fun f : K[X] => f.coeff 4) hz
  simp [quarticPoly, coeff_monomial, coeff_C, hp0, h1p] at h
  exact hc h

lemma quarticPoly_degree_le (a b c : K) : (quarticPoly K a b c).natDegree ≤ 4 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  have h1 : 1 ≠ n := by omega
  have hp : 4 ≠ n := by omega
  have h0 : n ≠ 0 := by omega
  simp [quarticPoly, coeff_monomial, coeff_C, h1, hp, h0]

lemma quarticPoly_eval (a b c x : K) :
    (quarticPoly K a b c).eval x = a + quarticForm K b c x := by
  simp [quarticPoly, quarticForm, eval_monomial, pow_one]
  ring

def rootFiber (a b c : K) : Set K := {x | a + quarticForm K b c x = 0}

lemma rootFiber_le_four (a b c : K) (hc : c ≠ 0) :
    (rootFiber K a b c).ncard ≤ 4 := by
  have hsubset : rootFiber K a b c ⊆ (quarticPoly K a b c).rootSet K := by
    intro x hx
    rw [mem_rootSet_of_ne (quarticPoly_ne_zero K a b c hc)]
    simpa [quarticPoly_eval, rootFiber] using hx
  calc
    _ ≤ ((quarticPoly K a b c).rootSet K).ncard := Set.ncard_le_ncard hsubset
    _ ≤ (quarticPoly K a b c).natDegree := Polynomial.ncard_rootSet_le _ _
    _ ≤ 4 := quarticPoly_degree_le K a b c

lemma rootFiber_le_one (a b c : K) (hi : Function.Injective (quarticForm K b c)) :
    (rootFiber K a b c).ncard ≤ 1 := by
  apply (Set.ncard_le_one).2
  intro x hx y hy
  apply hi
  change a + quarticForm K b c x = 0 at hx
  change a + quarticForm K b c y = 0 at hy
  linear_combination hx - hy

lemma rootFiber_nonempty (a b c : K) (hi : Function.Injective (quarticForm K b c)) :
    (rootFiber K a b c).Nonempty := by
  obtain ⟨x, hx⟩ := (Finite.surjective_of_injective hi) (-a)
  refine ⟨x, ?_⟩
  change a + quarticForm K b c x = 0
  rw [hx]
  simp

lemma linearFiber_le_one (a b : K) (hab : a ≠ 0 ∨ b ≠ 0) :
    (rootFiber K a b 0).ncard ≤ 1 := by
  apply (Set.ncard_le_one).2
  intro x hx y hy
  change a + (b*x + 0*x^4) = 0 at hx
  change a + (b*y + 0*y^4) = 0 at hy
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

def graphVector (t x : K) : Fin 3 → K := ![1, x, t*x^4]

lemma graphVector_ne_zero (t x : K) : graphVector K t x ≠ 0 := by
  intro hv
  have h := congrFun hv 0
  simp [graphVector] at h

noncomputable def graphPoint (t x : K) : PG K :=
  Projectivization.mk K (graphVector K t x) (graphVector_ne_zero K t x)

noncomputable def verticalInfinity : PG K :=
  Projectivization.mk K ![0, 0, 1] (by simp)

lemma graphPoint_mem_line (t x : K) (w : Fin 3 → K) (hw : w ≠ 0) :
    graphPoint K t x ∈ Projectivization.mk K w hw ↔
      x ∈ rootFiber K (w 0) (w 1) ((w 2)*t) := by
  rw [graphPoint, Configuration.ofField.mem_iff, Projectivization.orthogonal_mk]
  simp [graphVector, dotProduct, Fin.sum_univ_three, rootFiber, quarticForm]
  ring_nf

lemma infinity_mem_line (w : Fin 3 → K) (hw : w ≠ 0) :
    verticalInfinity K ∈ Projectivization.mk K w hw ↔ w 2 = 0 := by
  rw [verticalInfinity, Configuration.ofField.mem_iff, Projectivization.orthogonal_mk]
  simp [dotProduct, Fin.sum_univ_three]

noncomputable def graphSet (t : K) : Set (PG K) := Set.range (graphPoint K t)
noncomputable def blockingSet (g : K) : Set (PG K) :=
  {verticalInfinity K} ∪ (graphSet K 1 ∪ graphSet K g)

lemma graph_inter_eq_image (t : K) (w : Fin 3 → K) (hw : w ≠ 0) :
    graphSet K t ∩ {q : PG K | q ∈ Projectivization.mk K w hw} =
      graphPoint K t '' rootFiber K (w 0) (w 1) ((w 2)*t) := by
  ext q
  constructor
  · rintro ⟨⟨x, rfl⟩, hl⟩
    exact ⟨x, (graphPoint_mem_line K t x w hw).mp hl, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨x, rfl⟩, (graphPoint_mem_line K t x w hw).mpr hx⟩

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
    (blockingSet K g ∩ {q : PG K | q ∈ Projectivization.mk K w hw}).ncard ≤
      1 + (rootFiber K (w 0) (w 1) (w 2)).ncard +
        (rootFiber K (w 0) (w 1) ((w 2)*g)).ncard := by
  let A := graphPoint K 1 '' rootFiber K (w 0) (w 1) ((w 2)*1)
  let B := graphPoint K g '' rootFiber K (w 0) (w 1) ((w 2)*g)
  have hcover : blockingSet K g ∩ {q : PG K | q ∈ Projectivization.mk K w hw} ⊆
      {verticalInfinity K} ∪ (A ∪ B) := by
    rintro q ⟨hp, hl⟩
    rcases hp with hp | hp | hp
    · exact Or.inl hp
    · exact Or.inr (Or.inl (by
        apply (graph_inter_eq_image K 1 w hw).subset
        exact ⟨hp, hl⟩))
    · exact Or.inr (Or.inr (by
        apply (graph_inter_eq_image K g w hw).subset
        exact ⟨hp, hl⟩))
  have hA : A.ncard ≤ (rootFiber K (w 0) (w 1) ((w 2)*1)).ncard :=
    Set.ncard_image_le
  have hB : B.ncard ≤ (rootFiber K (w 0) (w 1) ((w 2)*g)).ncard :=
    Set.ncard_image_le
  have hs := Set.ncard_le_ncard hcover
  have hUnion := Set.ncard_union_le {verticalInfinity K} (A ∪ B)
  have hAB := Set.ncard_union_le A B
  rw [Set.ncard_singleton] at hUnion
  simp only [mul_one] at hA
  omega

lemma line_upper_without_infinity (g : K) (w : Fin 3 → K) (hw : w ≠ 0) (hc : w 2 ≠ 0) :
    (blockingSet K g ∩ {q : PG K | q ∈ Projectivization.mk K w hw}).ncard ≤
      (rootFiber K (w 0) (w 1) (w 2)).ncard +
        (rootFiber K (w 0) (w 1) ((w 2)*g)).ncard := by
  let A := graphPoint K 1 '' rootFiber K (w 0) (w 1) ((w 2)*1)
  let B := graphPoint K g '' rootFiber K (w 0) (w 1) ((w 2)*g)
  have hinf : verticalInfinity K ∉ Projectivization.mk K w hw := by
    intro hi
    exact hc ((infinity_mem_line K w hw).mp hi)
  have hcover : blockingSet K g ∩ {q : PG K | q ∈ Projectivization.mk K w hw} ⊆ A ∪ B := by
    rintro q ⟨hp, hl⟩
    rcases hp with hp | hp | hp
    · simp only [Set.mem_singleton_iff] at hp
      subst q
      exact (hinf hl).elim
    · exact Or.inl (by
        apply (graph_inter_eq_image K 1 w hw).subset
        exact ⟨hp, hl⟩)
    · exact Or.inr (by
        apply (graph_inter_eq_image K g w hw).subset
        exact ⟨hp, hl⟩)
  have hA : A.ncard ≤ (rootFiber K (w 0) (w 1) ((w 2)*1)).ncard :=
    Set.ncard_image_le
  have hB : B.ncard ≤ (rootFiber K (w 0) (w 1) ((w 2)*g)).ncard :=
    Set.ncard_image_le
  have hs := Set.ncard_le_ncard hcover
  have hAB := Set.ncard_union_le A B
  simp only [mul_one] at hA
  omega

/-- The two graphs and the vertical point meet every line, in at most `4 + 1` points. -/
theorem blocking (g : K) (hg : ¬ ∃ z : K, z^3 = g) :
    ∀ l : PG K,
      1 ≤ (blockingSet K g ∩ {q : PG K | q ∈ l}).ncard ∧
      (blockingSet K g ∩ {q : PG K | q ∈ l}).ncard ≤ 4 + 1 := by
  classical
  intro l
  induction l using Projectivization.ind with
  | h w hw =>
    by_cases hc : w 2 = 0
    · have hpos : (blockingSet K g ∩ {q : PG K | q ∈ Projectivization.mk K w hw}).Nonempty := by
        refine ⟨verticalInfinity K, ?_, ?_⟩
        · exact Or.inl rfl
        · exact (infinity_mem_line K w hw).mpr hc
      have hlinear := linearFiber_le_one K (w 0) (w 1) (nonzero_first_two K w hw hc)
      have hu := line_upper_with_infinity K g w hw
      simp only [hc, zero_mul] at hu
      have hp3 : 3 ≤ 4 := by omega
      constructor
      · exact (Set.ncard_pos).2 hpos
      · omega
    · have hpair := either_injective K g (w 1) (w 2) hg hc
      have hfirst := rootFiber_le_four K (w 0) (w 1) (w 2) hc
      have hsecond := rootFiber_le_four K (w 0) (w 1) ((w 2)*g)
        (mul_ne_zero hc (noncube_nonzero K hg))
      have hu := line_upper_without_infinity K g w hw hc
      rcases hpair with hi | hi
      · have hone := rootFiber_le_one K (w 0) (w 1) (w 2) hi
        have hsome := rootFiber_nonempty K (w 0) (w 1) (w 2) hi
        obtain ⟨x, hx⟩ := hsome
        have hx' : x ∈ rootFiber K (w 0) (w 1) ((w 2)*1) := by simpa using hx
        have hpos : (blockingSet K g ∩ {q : PG K | q ∈ Projectivization.mk K w hw}).Nonempty := by
          refine ⟨graphPoint K 1 x, ?_, ?_⟩
          · exact Or.inr (Or.inl ⟨x, rfl⟩)
          · exact (graphPoint_mem_line K 1 x w hw).mpr hx'
        exact ⟨(Set.ncard_pos).2 hpos, by omega⟩
      · have hone := rootFiber_le_one K (w 0) (w 1) ((w 2)*g) hi
        have hsome := rootFiber_nonempty K (w 0) (w 1) ((w 2)*g) hi
        obtain ⟨x, hx⟩ := hsome
        have hpos : (blockingSet K g ∩ {q : PG K | q ∈ Projectivization.mk K w hw}).Nonempty := by
          refine ⟨graphPoint K g x, ?_, ?_⟩
          · exact Or.inr (Or.inr ⟨x, rfl⟩)
          · exact (graphPoint_mem_line K g x w hw).mpr hx
        exact ⟨(Set.ncard_pos).2 hpos, by omega⟩


/-- A noncube gives a five-blocker in the standard binary projective plane. -/
theorem exists_blocking_of_noncube (g : K) (hg : ¬ ∃ z : K, z^3 = g) :
    ∃ S : Set (PG K), ∀ l : PG K,
      1 ≤ (S ∩ {q : PG K | q ∈ l}).ncard ∧
      (S ∩ {q : PG K | q ∈ l}).ncard ≤ 5 := by
  exact ⟨blockingSet K g, blocking K g hg⟩

/-- Divisibility of the multiplicative group by three guarantees a noncube. -/
theorem exists_noncube (hcard : 3 ∣ Nat.card Kˣ) :
    ∃ g : K, ¬ ∃ z : K, z^3 = g := by
  classical
  letI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' (G := Kˣ) 3 hcard
  have huone : u ≠ 1 := by
    intro h
    have horder := (orderOf_eq_one_iff).2 h
    omega
  have hueq : u^3 = 1 := (orderOf_dvd_iff_pow_eq_one).1 (by rw [hu])
  have hun : (u : K) ≠ 1 := by
    intro h
    apply huone
    ext
    exact h
  have hu3 : (u : K)^3 = 1 := by
    have h := congrArg (fun v : Kˣ => (v : K)) hueq
    simpa using h
  have hnotinj : ¬ Function.Injective (fun x : K => x^3) := by
    intro hi
    apply hun
    apply hi
    simpa using hu3
  have hnotSurj : ¬ Function.Surjective (fun x : K => x^3) := by
    exact fun hs => hnotinj (Finite.injective_iff_surjective.mpr hs)
  simpa [Function.Surjective, eq_comm] using hnotSurj

/-- The five-point bound when the multiplicative-group order is a multiple of 3. -/
theorem exists_blocking_of_three_dvd (hcard : 3 ∣ Nat.card Kˣ) :
    ∃ S : Set (PG K), ∀ l : PG K,
      1 ≤ (S ∩ {q : PG K | q ∈ l}).ncard ∧
      (S ∩ {q : PG K | q ∈ l}).ncard ≤ 5 := by
  obtain ⟨g, hg⟩ := exists_noncube K hcard
  exact exists_blocking_of_noncube K g hg

/-- The degree-zero Galois field in Mathlib is its prime field. -/
lemma binary_galois_zero_card : Nat.card (GaloisField 2 0) = 2 := by
  letI : Polynomial.IsSplittingField (ZMod 2) (ZMod 2) (X ^ 2 ^ 0 - X : (ZMod 2)[X]) := by
    simpa using (Polynomial.isSplittingField_C (0 : ZMod 2))
  let e : GaloisField 2 0 ≃ₐ[ZMod 2] ZMod 2 :=
    (Polynomial.IsSplittingField.algEquiv (ZMod 2) (X ^ 2 ^ 0 - X : (ZMod 2)[X])).symm
  calc
    Nat.card (GaloisField 2 0) = Nat.card (ZMod 2) := Nat.card_congr e.toEquiv
    _ = 2 := by simp [Nat.card_eq_fintype_card]

/-- Even-degree binary Galois planes admit a five-blocker. -/
theorem galois_even_blocking (h : ℕ) :
    ∃ S : Set (PG (GaloisField 2 (2*h))), ∀ l : PG (GaloisField 2 (2*h)),
      1 ≤ (S ∩ {q : PG (GaloisField 2 (2*h)) | q ∈ l}).ncard ∧
      (S ∩ {q : PG (GaloisField 2 (2*h)) | q ∈ l}).ncard ≤ 5 := by
  classical
  by_cases hh : h = 0
  · subst h
    letI : Fintype (GaloisField 2 0) := Fintype.ofFinite _
    obtain ⟨S, hS⟩ := BinarySix.line_blocking (GaloisField 2 0)
    refine ⟨S, fun l => ⟨(hS l).1, ?_⟩⟩
    calc
      _ ≤ Nat.card (GaloisField 2 0) + 1 := (hS l).2
      _ ≤ 5 := by rw [binary_galois_zero_card]; omega
  · apply exists_blocking_of_three_dvd
    rw [Nat.card_units, GaloisField.card 2 (2*h) (by omega), pow_mul]
    have hp : 0 < (4 : ℕ)^h := pow_pos (by decide) _
    have hpos : 1 ≤ (4 : ℕ)^h := by omega
    have hbase : (4 : ℕ) ≡ 1 [MOD 3] := by decide
    have hpow : (4 : ℕ)^h ≡ 1 [MOD 3] := by simpa using hbase.pow h
    have hsub : (4 : ℕ)^h - 1 ≡ 0 [MOD 3] := by
      have hv := Nat.ModEq.sub hpos (le_refl 1) hpow (Nat.ModEq.refl 1)
      simpa using hv
    exact Nat.modEq_zero_iff_dvd.mp (by simpa using hsub)

end Erdos1159.BinaryFive
