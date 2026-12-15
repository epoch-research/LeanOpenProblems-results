import FormalConjecturesUtil
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.GroupTheory.Index

/-!
# A six-blocker in finite Desarguesian planes of characteristic two

The points are three quadratic graphs with coefficients `a`, `b`, `a+b`,
together with their common vertical point at infinity. The image of the
Artin–Schreier map `x ↦ x²+x` has index two. Hence, of any two elements and
their sum, at least one belongs to the image. This proves the blocking
property; quadratic root bounds give the cap six. The smallest field is
handled by taking an entire line.
-/

open Polynomial Configuration Projectivization Matrix
open scoped LinearAlgebra.Projectivization CharTwo

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

namespace Erdos1159.BinarySix

variable (K : Type*) [Field K] [Fintype K] [CharP K 2]

/-- The additive Artin–Schreier map in characteristic two. -/
noncomputable def artinSchreier : K →+ K where
  toFun x := x ^ 2 + x
  map_zero' := by simp
  map_add' := by
    intro x y
    rw [CharTwo.add_sq]
    ring

lemma artinSchreier_kernel (x : K) : artinSchreier K x = 0 ↔ x = 0 ∨ x = 1 := by
  change x ^ 2 + x = 0 ↔ x = 0 ∨ x = 1
  constructor
  · intro h
    have hm : x * (x + 1) = 0 := by
      calc
        _ = x ^ 2 + x := by ring
        _ = 0 := h
    rcases mul_eq_zero.mp hm with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (CharTwo.add_eq_zero.mp h1)
  · rintro (rfl | rfl) <;> simp

lemma artinSchreier_kernel_card : Nat.card (artinSchreier K).ker = 2 := by
  have hs : ((artinSchreier K).ker : Set K) = {0, 1} := by
    ext x
    change artinSchreier K x = 0 ↔ x = 0 ∨ x = 1
    exact artinSchreier_kernel K x
  change Nat.card ↥((artinSchreier K).ker : Set K) = 2
  rw [Nat.card_coe_set_eq, hs, Set.ncard_pair (zero_ne_one : (0 : K) ≠ 1)]

/-- The Artin–Schreier image is an additive subgroup of index two. -/
lemma artinSchreier_range_index : (artinSchreier K).range.index = 2 := by
  rw [AddSubgroup.index_range, artinSchreier_kernel_card]

/-- Among `u`, `v`, and `u+v`, at least one is an Artin–Schreier value. -/
theorem artinSchreier_three (u v : K) :
    (∃ x : K, x ^ 2 + x = u) ∨
    (∃ x : K, x ^ 2 + x = v) ∨
    (∃ x : K, x ^ 2 + x = u + v) := by
  classical
  by_cases hu : ∃ x : K, x ^ 2 + x = u
  · exact Or.inl hu
  by_cases hv : ∃ x : K, x ^ 2 + x = v
  · exact Or.inr (Or.inl hv)
  let H := (artinSchreier K).range
  let Q := K ⧸ H
  have hcard : Nat.card Q = 2 := artinSchreier_range_index K
  obtain ⟨z, hz, hzunique⟩ := (Nat.card_eq_two_iff' (0 : Q)).mp hcard
  have huq : (u : Q) ≠ 0 := by
    intro h
    have hm : u ∈ H := (QuotientAddGroup.eq_zero_iff u).mp h
    exact hu (by simpa [H, artinSchreier] using (AddMonoidHom.mem_range.mp hm))
  have hvq : (v : Q) ≠ 0 := by
    intro h
    have hm : v ∈ H := (QuotientAddGroup.eq_zero_iff v).mp h
    exact hv (by simpa [H, artinSchreier] using (AddMonoidHom.mem_range.mp hm))
  have heq : (u : Q) = (v : Q) := (hzunique _ huq).trans (hzunique _ hvq).symm
  have hmem : u + v ∈ H := by
    have hd : u - v ∈ H := QuotientAddGroup.eq_iff_sub_mem.mp heq
    simpa using hd
  exact Or.inr (Or.inr (by
    simpa [H, artinSchreier] using (AddMonoidHom.mem_range.mp hmem)))

/-- The affine intersection equation for a quadratic graph and a line. -/
def rootFiber (d m n : K) : Set K := {x | d + m*x + n*x^2 = 0}

noncomputable def quadratic (d m n : K) : K[X] :=
  C d + monomial 1 m + monomial 2 n

lemma quadratic_ne_zero (d m n : K) (hn : n ≠ 0) : quadratic K d m n ≠ 0 := by
  intro hz
  have hc := congrArg (fun f : K[X] => f.coeff 2) hz
  simp [quadratic, coeff_monomial, coeff_C] at hc
  exact hn hc

lemma quadratic_degree_le (d m n : K) : (quadratic K d m n).natDegree ≤ 2 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  have h1 : 1 ≠ i := by omega
  have h2 : 2 ≠ i := by omega
  have h0 : i ≠ 0 := by omega
  simp [quadratic, coeff_monomial, coeff_C, h1, h2, h0]

lemma quadratic_eval (d m n x : K) :
    (quadratic K d m n).eval x = d + m*x + n*x^2 := by
  simp [quadratic, eval_monomial, pow_one]

/-- A nonzero quadratic has at most two roots. -/
lemma rootFiber_le_two (d m n : K) (hn : n ≠ 0) :
    (rootFiber K d m n).ncard ≤ 2 := by
  have hsubset : rootFiber K d m n ⊆ (quadratic K d m n).rootSet K := by
    intro x hx
    rw [mem_rootSet_of_ne (quadratic_ne_zero K d m n hn)]
    simpa [quadratic_eval, rootFiber] using hx
  calc
    _ ≤ ((quadratic K d m n).rootSet K).ncard := Set.ncard_le_ncard hsubset
    _ ≤ (quadratic K d m n).natDegree := Polynomial.ncard_rootSet_le _ _
    _ ≤ 2 := quadratic_degree_le K d m n

/-- A nontrivial affine-linear equation has at most one root. -/
lemma linearFiber_le_one (d m : K) (hdm : d ≠ 0 ∨ m ≠ 0) :
    (rootFiber K d m 0).ncard ≤ 1 := by
  apply (Set.ncard_le_one).2
  intro x hx y hy
  change d + m*x + 0*x^2 = 0 at hx
  change d + m*y + 0*y^2 = 0 at hy
  simp only [zero_mul, add_zero] at hx hy
  by_cases hm : m = 0
  · subst m
    simp only [zero_mul, add_zero] at hx
    exact (hdm.resolve_right (not_not_intro rfl) hx).elim
  · apply (mul_left_cancel₀ hm)
    linear_combination hx - hy

/-- In a finite binary field, squaring is surjective. -/
lemma squareFiber_nonempty (d n : K) (hn : n ≠ 0) :
    (rootFiber K d 0 n).Nonempty := by
  have hs : Function.Surjective (fun x : K => x^2) :=
    Finite.surjective_of_injective CharTwo.sq_injective
  obtain ⟨x, hx⟩ := hs (d / n)
  refine ⟨x, ?_⟩
  change d + 0*x + n*x^2 = 0
  simp only [zero_mul, add_zero]
  change x^2 = d / n at hx
  rw [hx]
  have h : n * (d / n) = d := by field_simp
  rw [h]
  exact CharTwo.add_self_eq_zero d

/-- Undo the usual normalization of a quadratic to an Artin–Schreier equation. -/
lemma rootFiber_of_artinSchreier (d m n t z : K)
    (hm : m ≠ 0) (hn : n ≠ 0) (ht : t ≠ 0)
    (hz : z^2 + z = t * (n*d/m^2)) :
    (rootFiber K d m (n*t)).Nonempty := by
  refine ⟨m*z/(n*t), ?_⟩
  change d + m * (m*z/(n*t)) + (n*t)*(m*z/(n*t))^2 = 0
  have hz' : m^2 * (z^2 + z) = t*n*d := by
    have h := hz
    field_simp at h
    linear_combination h
  have htwo : (2 : K) = 0 := CharTwo.two_eq_zero
  field_simp
  linear_combination hz' + (d*n*t)*htwo

/-- Points and lines of the standard Desarguesian projective plane. -/
abbrev PG := ℙ K (Fin 3 → K)

def graphVector (t x : K) : Fin 3 → K := ![1, x, t*x^2]

lemma graphVector_ne_zero (t x : K) : graphVector K t x ≠ 0 := by
  intro hv
  have h := congrFun hv 0
  simp [graphVector] at h

noncomputable def graphPoint (t x : K) : PG K :=
  Projectivization.mk K (graphVector K t x) (graphVector_ne_zero K t x)

/-- The common point at infinity of vertical lines. -/
noncomputable def verticalInfinity : PG K :=
  Projectivization.mk K ![0, 0, 1] (by simp)

lemma graphPoint_mem_line (t x : K) (w : Fin 3 → K) (hw : w ≠ 0) :
    graphPoint K t x ∈ Projectivization.mk K w hw ↔
      x ∈ rootFiber K (w 0) (w 1) ((w 2)*t) := by
  rw [graphPoint, Configuration.ofField.mem_iff, Projectivization.orthogonal_mk]
  simp [graphVector, dotProduct, Fin.sum_univ_three, rootFiber]
  ring_nf

lemma infinity_mem_line (w : Fin 3 → K) (hw : w ≠ 0) :
    verticalInfinity K ∈ Projectivization.mk K w hw ↔ w 2 = 0 := by
  rw [verticalInfinity, Configuration.ofField.mem_iff, Projectivization.orthogonal_mk]
  simp [dotProduct, Fin.sum_univ_three]

noncomputable def graphSet (t : K) : Set (PG K) := Set.range (graphPoint K t)

/-- The three parabolas and their common vertical point at infinity. -/
noncomputable def blockingSet (a b : K) : Set (PG K) :=
  {verticalInfinity K} ∪ (graphSet K a ∪ (graphSet K b ∪ graphSet K (a+b)))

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

/-- Intersections inject into the three root sets, plus a possible point at infinity. -/
lemma line_upper (a b : K) (w : Fin 3 → K) (hw : w ≠ 0) :
    (blockingSet K a b ∩ {q : PG K | q ∈ Projectivization.mk K w hw}).ncard ≤
      ({verticalInfinity K} ∩ {q : PG K | q ∈ Projectivization.mk K w hw}).ncard +
      (rootFiber K (w 0) (w 1) ((w 2)*a)).ncard +
      (rootFiber K (w 0) (w 1) ((w 2)*b)).ncard +
      (rootFiber K (w 0) (w 1) ((w 2)*(a+b))).ncard := by
  let A := graphPoint K a '' rootFiber K (w 0) (w 1) ((w 2)*a)
  let B := graphPoint K b '' rootFiber K (w 0) (w 1) ((w 2)*b)
  let C := graphPoint K (a+b) '' rootFiber K (w 0) (w 1) ((w 2)*(a+b))
  let I := {verticalInfinity K} ∩ {q : PG K | q ∈ Projectivization.mk K w hw}
  have hcover : blockingSet K a b ∩ {q : PG K | q ∈ Projectivization.mk K w hw} ⊆
      I ∪ (A ∪ (B ∪ C)) := by
    rintro q ⟨hp, hl⟩
    rcases hp with hp | hp | hp | hp
    · exact Or.inl ⟨hp, hl⟩
    · exact Or.inr (Or.inl ((graph_inter_eq_image K a w hw).subset ⟨hp, hl⟩))
    · exact Or.inr (Or.inr (Or.inl ((graph_inter_eq_image K b w hw).subset ⟨hp, hl⟩)))
    · exact Or.inr (Or.inr (Or.inr ((graph_inter_eq_image K (a+b) w hw).subset ⟨hp, hl⟩)))
  have hA : A.ncard ≤ (rootFiber K (w 0) (w 1) ((w 2)*a)).ncard := Set.ncard_image_le
  have hB : B.ncard ≤ (rootFiber K (w 0) (w 1) ((w 2)*b)).ncard := Set.ncard_image_le
  have hC : C.ncard ≤ (rootFiber K (w 0) (w 1) ((w 2)*(a+b))).ncard := Set.ncard_image_le
  have hs := Set.ncard_le_ncard hcover
  have hI := Set.ncard_union_le I (A ∪ (B ∪ C))
  have hABC := Set.ncard_union_le A (B ∪ C)
  have hBC := Set.ncard_union_le B C
  dsimp [I] at hI hs
  omega

lemma graph_root_gives_intersection (a b t : K) (w : Fin 3 → K) (hw : w ≠ 0)
    (ht : t = a ∨ t = b ∨ t = a+b)
    (hr : (rootFiber K (w 0) (w 1) ((w 2)*t)).Nonempty) :
    (blockingSet K a b ∩ {q : PG K | q ∈ Projectivization.mk K w hw}).Nonempty := by
  obtain ⟨x, hx⟩ := hr
  refine ⟨graphPoint K t x, ?_, (graphPoint_mem_line K t x w hw).mpr hx⟩
  rcases ht with rfl | rfl | rfl
  · exact Or.inr (Or.inl ⟨x, rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨x, rfl⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨x, rfl⟩))

/-- Three nonzero coefficients `a`, `b`, `a+b` yield a six-blocker. -/
theorem blocking_six (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a+b ≠ 0) :
    ∀ l : PG K,
      1 ≤ (blockingSet K a b ∩ {q : PG K | q ∈ l}).ncard ∧
      (blockingSet K a b ∩ {q : PG K | q ∈ l}).ncard ≤ 6 := by
  classical
  intro l
  induction l using Projectivization.ind with
  | h w hw =>
    by_cases hc : w 2 = 0
    · have hpos : (blockingSet K a b ∩
          {q : PG K | q ∈ Projectivization.mk K w hw}).Nonempty := by
        refine ⟨verticalInfinity K, ?_, (infinity_mem_line K w hw).mpr hc⟩
        exact Or.inl rfl
      have hI : ({verticalInfinity K} ∩
          {q : PG K | q ∈ Projectivization.mk K w hw}).ncard ≤ 1 := by
        calc
          _ ≤ ({verticalInfinity K} : Set (PG K)).ncard :=
            Set.ncard_le_ncard Set.inter_subset_left
          _ = 1 := Set.ncard_singleton _
      have hlinear := linearFiber_le_one K (w 0) (w 1) (nonzero_first_two K w hw hc)
      have hu := line_upper K a b w hw
      simp only [hc, zero_mul] at hu
      exact ⟨(Set.ncard_pos).2 hpos, by omega⟩
    · have hI : ({verticalInfinity K} ∩
          {q : PG K | q ∈ Projectivization.mk K w hw}).ncard = 0 := by
        have hinf : verticalInfinity K ∉ Projectivization.mk K w hw := by
          intro hi
          exact hc ((infinity_mem_line K w hw).mp hi)
        have he : ({verticalInfinity K} ∩
            {q : PG K | q ∈ Projectivization.mk K w hw}) = ∅ := by
          ext q
          simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨rfl, hl⟩
          exact hinf hl
        rw [he, Set.ncard_empty]
      have h1 := rootFiber_le_two K (w 0) (w 1) ((w 2)*a) (mul_ne_zero hc ha)
      have h2 := rootFiber_le_two K (w 0) (w 1) ((w 2)*b) (mul_ne_zero hc hb)
      have h3 := rootFiber_le_two K (w 0) (w 1) ((w 2)*(a+b)) (mul_ne_zero hc hab)
      have hu := line_upper K a b w hw
      have hpos : (blockingSet K a b ∩
          {q : PG K | q ∈ Projectivization.mk K w hw}).Nonempty := by
        by_cases hm : w 1 = 0
        · have hr := squareFiber_nonempty K (w 0) ((w 2)*a) (mul_ne_zero hc ha)
          apply graph_root_gives_intersection K a b a w hw (Or.inl rfl)
          simpa [hm] using hr
        · let r : K := (w 2)*(w 0)/(w 1)^2
          rcases artinSchreier_three K (a*r) (b*r) with h | h | h
          · obtain ⟨z, hz⟩ := h
            apply graph_root_gives_intersection K a b a w hw (Or.inl rfl)
            apply rootFiber_of_artinSchreier K (w 0) (w 1) (w 2) a z hm hc ha
            simpa [r] using hz
          · obtain ⟨z, hz⟩ := h
            apply graph_root_gives_intersection K a b b w hw (Or.inr (Or.inl rfl))
            apply rootFiber_of_artinSchreier K (w 0) (w 1) (w 2) b z hm hc hb
            simpa [r] using hz
          · obtain ⟨z, hz⟩ := h
            apply graph_root_gives_intersection K a b (a+b) w hw (Or.inr (Or.inr rfl))
            apply rootFiber_of_artinSchreier K (w 0) (w 1) (w 2) (a+b) z hm hc hab
            have hz' : z^2 + z = (a+b)*r := by rw [add_mul]; exact hz
            simpa [r] using hz'
      exact ⟨(Set.ncard_pos).2 hpos, by omega⟩

lemma exists_three_coefficients (hK : 2 < Fintype.card K) :
    ∃ a b : K, a ≠ 0 ∧ b ≠ 0 ∧ a+b ≠ 0 := by
  classical
  have hpair : ({0, 1} : Set K).ncard = 2 :=
    Set.ncard_pair (zero_ne_one : (0 : K) ≠ 1)
  have hnot : ¬ ((Set.univ : Set K) ⊆ ({0, 1} : Set K)) := by
    intro hs
    have hn := Set.ncard_le_ncard hs
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, hpair] at hn
    omega
  obtain ⟨b, _, hb⟩ := Set.not_subset.mp hnot
  have hb0 : b ≠ 0 := by intro h; apply hb; simp [h]
  have hb1 : b ≠ 1 := by intro h; apply hb; simp [h]
  refine ⟨1, b, one_ne_zero, hb0, ?_⟩
  intro h
  exact hb1 (CharTwo.add_eq_zero.mp h).symm

open scoped Classical in
/-- The order of the standard projective plane is the cardinality of its field. -/
lemma plane_order_eq_card : ProjectivePlane.order (PG K) (PG K) = Nat.card K := by
  classical
  letI : Fintype (PG K) := Fintype.ofFinite _
  have hcard := Projectivization.card_of_finrank K (Fin 3 → K)
    (n := 3) (Module.finrank_fin_fun K)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.zero_add, pow_zero, pow_one] at hcard
  have hplane := ProjectivePlane.card_points (PG K) (PG K)
  rw [← Nat.card_eq_fintype_card] at hplane
  nlinarith

/-- A whole line blocks, with cap `|K|+1`. -/
theorem line_blocking :
    ∃ S : Set (PG K), ∀ l : PG K,
      1 ≤ (S ∩ {q : PG K | q ∈ l}).ncard ∧
      (S ∩ {q : PG K | q ∈ l}).ncard ≤ Nat.card K + 1 := by
  classical
  letI : Fintype (PG K) := Fintype.ofFinite _
  obtain ⟨p₁, p₂, p₃, l₁, l₂, l₃, h₁₂, h₁₃, h₂₁, h₂₂, h₂₃, h₃₁, h₃₂, h₃₃⟩ :=
    ProjectivePlane.exists_config (P := PG K) (L := PG K)
  refine ⟨{p : PG K | p ∈ l₂}, fun l => ⟨?_, ?_⟩⟩
  · by_cases h : l₂ = l
    · subst l
      exact (Set.ncard_pos).2 ⟨p₂, h₂₂, h₂₂⟩
    · have hp := HasPoints.mkPoint_ax (P := PG K) (L := PG K) h
      exact (Set.ncard_pos).2 ⟨HasPoints.mkPoint h, hp.1, hp.2⟩
  · calc
      ({p : PG K | p ∈ l₂} ∩ {p : PG K | p ∈ l}).ncard
          ≤ ({p : PG K | p ∈ l₂} : Set (PG K)).ncard :=
            Set.ncard_le_ncard Set.inter_subset_left
      _ = pointCount (PG K) l₂ := rfl
      _ = ProjectivePlane.order (PG K) (PG K) + 1 := ProjectivePlane.pointCount_eq _ l₂
      _ = Nat.card K + 1 := by rw [plane_order_eq_card K]

/-- Every finite field of characteristic two has a six-blocker in its standard plane. -/
theorem exists_blocking_six :
    ∃ S : Set (PG K), ∀ l : PG K,
      1 ≤ (S ∩ {q : PG K | q ∈ l}).ncard ∧
      (S ∩ {q : PG K | q ∈ l}).ncard ≤ 6 := by
  classical
  by_cases hsmall : Fintype.card K ≤ 2
  · obtain ⟨S, hS⟩ := line_blocking K
    refine ⟨S, fun l => ⟨(hS l).1, ?_⟩⟩
    have hcard : Nat.card K + 1 ≤ 6 := by rw [Nat.card_eq_fintype_card]; omega
    exact (hS l).2.trans hcard
  · have hbig : 2 < Fintype.card K := by omega
    obtain ⟨a, b, ha, hb, hab⟩ := exists_three_coefficients K hbig
    exact ⟨blockingSet K a b, blocking_six K a b ha hb hab⟩

/-- The result also has a formulation using `Finite`, without a chosen enumeration. -/
theorem exists_blocking_six_of_finite (F : Type*) [Field F] [Finite F] [CharP F 2] :
    ∃ S : Set (PG F), ∀ l : PG F,
      1 ≤ (S ∩ {q : PG F | q ∈ l}).ncard ∧
      (S ∩ {q : PG F | q ∈ l}).ncard ≤ 6 := by
  classical
  letI : Fintype F := Fintype.ofFinite F
  exact exists_blocking_six F

local instance : Fact (Nat.Prime 2) := ⟨by norm_num⟩

/-- The bound is uniform in the degree of the binary Galois field. -/
theorem galois_blocking_six (h : ℕ) :
    ∃ S : Set (PG (GaloisField 2 h)), ∀ l : PG (GaloisField 2 h),
      1 ≤ (S ∩ {q : PG (GaloisField 2 h) | q ∈ l}).ncard ∧
      (S ∩ {q : PG (GaloisField 2 h) | q ∈ l}).ncard ≤ 6 := by
  exact exists_blocking_six_of_finite _

end Erdos1159.BinarySix

