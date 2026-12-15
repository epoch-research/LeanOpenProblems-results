import FormalConjecturesUtil
import Mathlib

/-!
A diameter-independent necessary condition for planar integer-distance sets.
The odd-distance graph admits a proper three-colouring.  The proof reduces
an exact rank-two Gram determinant to a 32-case calculation in `ZMod 4`.

This is not a proof or disproof of Erdős 213: all three colour classes can
be arbitrarily large.  No conjectural statements are imported.
-/

namespace Erdos213ParityResearch

open EuclideanGeometry
open scoped EuclideanGeometry

/-- Half the determinant of the doubled Gram matrix, expressed in the six
squared distances from four planar points. -/
def reducedGram {R : Type*} [CommRing R] (a b c d e f : R) : R :=
  4*a*b*c + (a+b-d)*(a+c-e)*(b+c-f) -
    a*(b+c-f)^2 - b*(a+c-e)^2 - c*(a+b-d)^2

lemma plane_dist_sq (a b : ℝ²) :
    dist a b ^ 2 = (a 0 - b 0)^2 + (a 1 - b 1)^2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

/-- Rank two of the Euclidean Gram matrix, without integrality assumptions. -/
theorem planar_reducedGram (a b c d : ℝ²) :
    reducedGram (dist a b ^ 2) (dist a c ^ 2) (dist a d ^ 2)
      (dist b c ^ 2) (dist b d ^ 2) (dist c d ^ 2) = 0 := by
  simp only [plane_dist_sq, reducedGram]
  ring

/-- Square modulo four is either zero or one. -/
lemma square_mod4 (z : ZMod 4) : z^2 = 0 ∨ z^2 = 1 := by
  fin_cases z <;> decide

/-- An integral square vanishes modulo four exactly for an even base. -/
lemma square_mod4_eq_zero_iff_even (z : ℤ) :
    (z : ZMod 4)^2 = 0 ↔ Even z := by
  constructor
  · intro h
    have h4 : (4 : ℤ) ∣ z^2 := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (z^2) 4).mp
      simpa using h
    have h2 : (2 : ℤ) ∣ z^2 := dvd_trans (by norm_num) h4
    exact even_iff_two_dvd.mpr (Int.prime_two.dvd_of_dvd_pow h2)
  · rintro ⟨k, rfl⟩
    calc
      ((k + k : ℤ) : ZMod 4)^2 = 4 * (k : ZMod 4)^2 := by push_cast; ring
      _ = 0 := by rw [show (4 : ZMod 4) = 0 by decide, zero_mul]

/-- In `ZMod 4`, residue classes of the squared distances to an odd edge
produce three colours. -/
def residueColor (x y : ZMod 4) : Fin 3 :=
  if x = 1 then (if y = 1 then 2 else 0) else 1

/-- The finite arithmetic core: if two vertices get the same colour, their
mutual squared distance is 0 modulo 4. -/
lemma residueColor_table (x y z w v : ZMod 4)
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (hz : z = 0 ∨ z = 1) (hw : w = 0 ∨ w = 1)
    (hv : v = 0 ∨ v = 1)
    (hG : reducedGram 1 x y z w v = 0)
    (hc : residueColor x z = residueColor y w) : v = 0 := by
  have h01 : (0 : ZMod 4) ≠ 1 := by decide
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  rcases hx with rfl | rfl <;>
  rcases hy with rfl | rfl <;>
  rcases hz with rfl | rfl <;>
  rcases hw with rfl | rfl <;>
  rcases hv with rfl | rfl <;>
  norm_num [reducedGram, residueColor, h01, h10, h20] at * <;>
    first
    | exact (by decide : (1 : Fin 3) ≠ 2) hc
    | exact (by decide : (2 : Fin 3) ≠ 1) hc
    | exact (by decide : (0 : Fin 3) ≠ 2) hc
    | exact (by decide : (2 : Fin 3) ≠ 0) hc

/-- Full four-type table for vertices relative to a fixed odd edge.
The type `(0,0)` has only even edges and cannot coexist with type `(1,1)`.
For the other three types, two vertices have an even edge exactly when their
ordered pairs of types coincide. -/
lemma residue_type_table (x y z w v : ZMod 4)
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (hz : z = 0 ∨ z = 1) (hw : w = 0 ∨ w = 1)
    (hv : v = 0 ∨ v = 1)
    (hG : reducedGram 1 x y z w v = 0) :
    ((x = 0 ∧ z = 0) → v = 0 ∧ ¬(y = 1 ∧ w = 1)) ∧
    ((y = 0 ∧ w = 0) → v = 0 ∧ ¬(x = 1 ∧ z = 1)) ∧
    (((x = 1 ∨ z = 1) ∧ (y = 1 ∨ w = 1)) →
      (v = 0 ↔ x = y ∧ z = w)) := by
  have h01 : (0 : ZMod 4) ≠ 1 := by decide
  have h10 : (1 : ZMod 4) ≠ 0 := by decide
  have h20 : (2 : ZMod 4) ≠ 0 := by decide
  rcases hx with rfl | rfl <;>
  rcases hy with rfl | rfl <;>
  rcases hz with rfl | rfl <;>
  rcases hw with rfl | rfl <;>
  rcases hv with rfl | rfl <;>
  norm_num [reducedGram, h01, h10, h20] at *

/-- Integer-valued distance on a set with integral distances.  The floor also
makes this a total function away from the set. -/
noncomputable def intDist (a b : ℝ²) : ℤ := ⌊dist a b⌋

def DistanceIntegral (S : Set ℝ²) : Prop :=
  S.Pairwise (fun a b => dist a b ∈ Set.range (Int.cast : ℤ → ℝ))

lemma intDist_cast {S : Set ℝ²} (h : DistanceIntegral S)
    {a b : ℝ²} (ha : a ∈ S) (hb : b ∈ S) : (intDist a b : ℝ) = dist a b := by
  by_cases hab : a = b
  · subst b
    simp [intDist]
  · obtain ⟨z, hz⟩ := h ha hb hab
    unfold intDist
    rw [← hz]
    simp

lemma intDist_reducedGram {S : Set ℝ²} (h : DistanceIntegral S)
    {a b c d : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) :
    reducedGram (intDist a b ^ 2) (intDist a c ^ 2) (intDist a d ^ 2)
      (intDist b c ^ 2) (intDist b d ^ 2) (intDist c d ^ 2) = 0 := by
  apply Int.cast_injective (α := ℝ)
  simp only [reducedGram, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_pow,
    Int.cast_ofNat, Int.cast_zero]
  rw [intDist_cast h ha hb, intDist_cast h ha hc, intDist_cast h ha hd,
    intDist_cast h hb hc, intDist_cast h hb hd, intDist_cast h hc hd]
  simpa only [reducedGram] using planar_reducedGram a b c d

/-- The squared-distance residue carries exactly the distance parity. -/
noncomputable def paritySquare (a b : ℝ²) : ZMod 4 := (intDist a b : ZMod 4)^2

lemma paritySquare_eq_zero_iff (a b : ℝ²) :
    paritySquare a b = 0 ↔ Even (intDist a b) :=
  square_mod4_eq_zero_iff_even _

lemma square_mod4_eq_one_iff_odd (z : ℤ) : (z : ZMod 4)^2 = 1 ↔ Odd z := by
  constructor
  · intro h1
    apply Int.not_even_iff_odd.mp
    intro heven
    have h0 := (square_mod4_eq_zero_iff_even z).mpr heven
    have h01 : (0 : ZMod 4) = 1 := h0.symm.trans h1
    exact (by decide : (0 : ZMod 4) ≠ 1) h01
  · intro hodd
    rcases square_mod4 (z : ZMod 4) with h0 | h1
    · exact False.elim ((Int.not_even_iff_odd.mpr hodd)
        ((square_mod4_eq_zero_iff_even z).mp h0))
    · exact h1

/-- Reduction of the true Euclidean Gram identity modulo 4. -/
lemma residue_reducedGram {S : Set ℝ²} (h : DistanceIntegral S)
    {a b c d : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) :
    reducedGram ((intDist a b : ZMod 4)^2) ((intDist a c : ZMod 4)^2)
      ((intDist a d : ZMod 4)^2) ((intDist b c : ZMod 4)^2)
      ((intDist b d : ZMod 4)^2) ((intDist c d : ZMod 4)^2) = 0 := by
  have hh := congrArg (fun t : ℤ => (t : ZMod 4)) (intDist_reducedGram h ha hb hc hd)
  simpa [reducedGram] using hh

/-- For any odd edge `a,b`, this is the complete four-type classification of
the parity graph.  The three nonzero types are independent classes with odd
edges between them; the zero type is isolated and cannot coexist with the
`(1,1)` type. -/
theorem odd_edge_type_table {S : Set ℝ²} (h : DistanceIntegral S)
    {a b c d : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : Odd (intDist a b)) :
    ((paritySquare a c = 0 ∧ paritySquare b c = 0) →
      paritySquare c d = 0 ∧ ¬(paritySquare a d = 1 ∧ paritySquare b d = 1)) ∧
    ((paritySquare a d = 0 ∧ paritySquare b d = 0) →
      paritySquare c d = 0 ∧ ¬(paritySquare a c = 1 ∧ paritySquare b c = 1)) ∧
    (((paritySquare a c = 1 ∨ paritySquare b c = 1) ∧
      (paritySquare a d = 1 ∨ paritySquare b d = 1)) →
      (paritySquare c d = 0 ↔ paritySquare a c = paritySquare a d ∧
        paritySquare b c = paritySquare b d)) := by
  have hab' : paritySquare a b = 1 := (square_mod4_eq_one_iff_odd _).mpr hab
  have hG := residue_reducedGram h ha hb hc hd
  change reducedGram (paritySquare a b) (paritySquare a c) (paritySquare a d)
    (paritySquare b c) (paritySquare b d) (paritySquare c d) = 0 at hG
  rw [hab'] at hG
  exact residue_type_table _ _ _ _ _ (square_mod4 _) (square_mod4 _)
    (square_mod4 _) (square_mod4 _) (square_mod4 _) hG

/-- Every planar integer-distance set, finite or infinite, has a three-colouring
such that distances between points of the same colour are even integers. -/
theorem odd_distance_graph_three_colorable {S : Set ℝ²} (h : DistanceIntegral S) :
    ∃ color : ℝ² → Fin 3, ∀ a ∈ S, ∀ b ∈ S,
      color a = color b → Even (intDist a b) := by
  classical
  by_cases hedge : ∃ a ∈ S, ∃ b ∈ S, (intDist a b : ZMod 4)^2 = 1
  · obtain ⟨a, ha, b, hb, hab⟩ := hedge
    refine ⟨fun x => residueColor ((intDist a x : ZMod 4)^2)
      ((intDist b x : ZMod 4)^2), ?_⟩
    intro x hx y hy hc
    apply (square_mod4_eq_zero_iff_even _).mp
    have hg := residue_reducedGram h ha hb hx hy
    rw [hab] at hg
    exact residueColor_table _ _ _ _ _
      (square_mod4 _) (square_mod4 _) (square_mod4 _) (square_mod4 _) (square_mod4 _)
      hg hc
  · refine ⟨fun _ => 0, ?_⟩
    intro a ha b hb _
    apply (square_mod4_eq_zero_iff_even _).mp
    rcases square_mod4 (intDist a b : ZMod 4) with hz | ho
    · exact hz
    · exact False.elim (hedge ⟨a, ha, b, hb, ho⟩)

/-- A finite integral-distance set has an even-distance subset containing at
least one third of its points, uniformly in the diameter and in all anchors. -/
theorem large_even_distance_subset {S : Set ℝ²} (hf : S.Finite) (h : DistanceIntegral S) :
    ∃ T : Set ℝ², T ⊆ S ∧ T.Finite ∧ S.ncard ≤ 3*T.ncard ∧
      T.Pairwise (fun a b => Even (intDist a b)) := by
  classical
  obtain ⟨color, hcolor⟩ := odd_distance_graph_three_colorable h
  let A := hf.toFinset
  let fibers : Fin 3 → Finset ℝ² := fun c => A.filter (fun a => color a = c)
  obtain ⟨c, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
    (fun c => (fibers c).card) Finset.univ_nonempty
  let T : Finset ℝ² := fibers c
  have hsum : A.card = ∑ b : Fin 3, (fibers b).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro x hx
    exact Finset.mem_univ _
  have hbound : A.card ≤ 3*T.card := by
    rw [hsum]
    calc
      _ ≤ ∑ _b : Fin 3, T.card := by
        apply Finset.sum_le_sum
        intro b hb
        exact hmax b hb
      _ = 3*T.card := by simp
  refine ⟨(T : Set ℝ²), ?_, T.finite_toSet, ?_, ?_⟩
  · intro x hx
    exact hf.mem_toFinset.mp (Finset.mem_filter.mp hx).1
  · simpa [A, Set.ncard_eq_toFinset_card S hf] using hbound
  · intro a ha b hb hab
    obtain ⟨haA, hac⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbA, hbc⟩ := Finset.mem_filter.mp hb
    exact hcolor a (hf.mem_toFinset.mp haA) b (hf.mem_toFinset.mp hbA) (hac.trans hbc.symm)

/-- Four points cannot have all six pairwise distances odd. -/
theorem not_four_pairwise_odd {S : Set ℝ²} (h : DistanceIntegral S)
    {a b c d : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : Odd (intDist a b)) (hac : Odd (intDist a c)) (had : Odd (intDist a d))
    (hbc : Odd (intDist b c)) (hbd : Odd (intDist b d)) (hcd : Odd (intDist c d)) : False := by
  have sqodd (z : ℤ) (hz : Odd z) : (z : ZMod 4)^2 = 1 := by
    rcases square_mod4 (z : ZMod 4) with h0 | h1
    · exact False.elim ((Int.not_even_iff_odd.mpr hz) ((square_mod4_eq_zero_iff_even z).mp h0))
    · exact h1
  have hg := residue_reducedGram h ha hb hc hd
  rw [sqodd _ hab, sqodd _ hac, sqodd _ had, sqodd _ hbc, sqodd _ hbd, sqodd _ hcd] at hg
  norm_num [reducedGram] at hg
  exact (by decide : (2 : ZMod 4) ≠ 0) hg

/-- Heron's discriminant as a polynomial in the three squared side lengths.
It is sixteen times the triangle's squared area. -/
def heronSq {R : Type*} [CommRing R] (a b c : R) : R :=
  2*(a*b+b*c+c*a) - a^2-b^2-c^2

/-- Twice the dot product of the two displacement vectors, expressed
using only squared distances. -/
noncomputable def polarInt (a b c d : ℝ²) : ℤ :=
  intDist b c ^ 2 + intDist a d ^ 2 - intDist b d ^ 2 - intDist a c ^ 2

noncomputable def polarReal (a b c d : ℝ²) : ℝ :=
  dist b c ^ 2 + dist a d ^ 2 - dist b d ^ 2 - dist a c ^ 2

lemma polarInt_cast {S : Set ℝ²} (h : DistanceIntegral S)
    {a b c d : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) :
    (polarInt a b c d : ℝ) = polarReal a b c d := by
  simp only [polarInt, polarReal, Int.cast_sub, Int.cast_add, Int.cast_pow,
    intDist_cast h hb hc, intDist_cast h ha hd, intDist_cast h hb hd, intDist_cast h ha hc]

/-- The common-characteristic relation follows from the product of two
oriented areas.  The two triangles need not share an edge or a vertex. -/
theorem heron_product_identity_real (a b c d e f : ℝ²) :
    heronSq (dist a b ^ 2) (dist a c ^ 2) (dist b c ^ 2) *
      heronSq (dist d e ^ 2) (dist d f ^ 2) (dist e f ^ 2) =
      (polarReal a b d e * polarReal a c d f -
        polarReal a b d f * polarReal a c d e)^2 := by
  simp only [heronSq, polarReal, plane_dist_sq]
  ring

/-- Unconditional common-characteristic certificate: Heron discriminants
of any two triangles have an integer-square product. -/
theorem heron_product_integer_square {S : Set ℝ²} (h : DistanceIntegral S)
    {a b c d e f : ℝ²} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (hd : d ∈ S) (he : e ∈ S) (hf : f ∈ S) :
    heronSq (intDist a b ^ 2) (intDist a c ^ 2) (intDist b c ^ 2) *
      heronSq (intDist d e ^ 2) (intDist d f ^ 2) (intDist e f ^ 2) =
      (polarInt a b d e * polarInt a c d f - polarInt a b d f * polarInt a c d e)^2 := by
  apply Int.cast_injective (α := ℝ)
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_pow, heronSq,
    Int.cast_add, Int.cast_ofNat, intDist_cast h ha hb, intDist_cast h ha hc,
    intDist_cast h hb hc, intDist_cast h hd he, intDist_cast h hd hf, intDist_cast h he hf,
    polarInt_cast h ha hb hd he, polarInt_cast h ha hc hd hf,
    polarInt_cast h ha hb hd hf, polarInt_cast h ha hc hd he]
  simpa only [heronSq] using heron_product_identity_real a b c d e f

/-- An abstract integer matrix satisfying all planar four-point Gram identities. -/
def GramCompatible {α : Type*} (S : Set α) (d : α → α → ℤ) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ e ∈ S,
    reducedGram (d a b ^ 2) (d a c ^ 2) (d a e ^ 2)
      (d b c ^ 2) (d b e ^ 2) (d c e ^ 2) = 0

/-- The three-colour obstruction depends only on the rank-two matrix equation,
not on a chosen coordinate realization. -/
theorem gram_three_colorable {α : Type*} (S : Set α) (d : α → α → ℤ)
    (hG : GramCompatible S d) :
    ∃ color : α → Fin 3, ∀ a ∈ S, ∀ b ∈ S, color a = color b → Even (d a b) := by
  classical
  by_cases hedge : ∃ a ∈ S, ∃ b ∈ S, (d a b : ZMod 4)^2 = 1
  · obtain ⟨a, ha, b, hb, hab⟩ := hedge
    refine ⟨fun x => residueColor ((d a x : ZMod 4)^2) ((d b x : ZMod 4)^2), ?_⟩
    intro x hx y hy hc
    apply (square_mod4_eq_zero_iff_even _).mp
    have hg0 := congrArg (fun t : ℤ => (t : ZMod 4)) (hG a ha b hb x hx y hy)
    have hg : reducedGram ((d a b : ZMod 4)^2) ((d a x : ZMod 4)^2)
        ((d a y : ZMod 4)^2) ((d b x : ZMod 4)^2)
        ((d b y : ZMod 4)^2) ((d x y : ZMod 4)^2) = 0 := by
      simpa [reducedGram] using hg0
    rw [hab] at hg
    exact residueColor_table _ _ _ _ _ (square_mod4 _) (square_mod4 _)
      (square_mod4 _) (square_mod4 _) (square_mod4 _) hg hc
  · refine ⟨fun _ => 0, ?_⟩
    intro a ha b hb _
    apply (square_mod4_eq_zero_iff_even _).mp
    rcases square_mod4 (d a b : ZMod 4) with hz | ho
    · exact hz
    · exact False.elim (hedge ⟨a, ha, b, hb, ho⟩)

/-- Pigeonhole bound for the abstract distance matrix. -/
theorem gram_large_even_subset {α : Type*} {S : Set α} (hf : S.Finite)
    (d : α → α → ℤ) (hG : GramCompatible S d) :
    ∃ T : Set α, T ⊆ S ∧ T.Finite ∧ S.ncard ≤ 3*T.ncard ∧
      ∀ a ∈ T, ∀ b ∈ T, Even (d a b) := by
  classical
  obtain ⟨color, hcolor⟩ := gram_three_colorable S d hG
  let A := hf.toFinset
  let fibers : Fin 3 → Finset α := fun c => A.filter (fun a => color a = c)
  obtain ⟨c, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3))
    (fun c => (fibers c).card) Finset.univ_nonempty
  let T : Finset α := fibers c
  have hsum : A.card = ∑ b : Fin 3, (fibers b).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro x hx
    exact Finset.mem_univ _
  have hbound : A.card ≤ 3*T.card := by
    rw [hsum]
    calc
      _ ≤ ∑ _b : Fin 3, T.card := by
        apply Finset.sum_le_sum
        intro b hb
        exact hmax b hb
      _ = 3*T.card := by simp
  refine ⟨(T : Set α), ?_, T.finite_toSet, ?_, ?_⟩
  · intro x hx
    exact hf.mem_toFinset.mp (Finset.mem_filter.mp hx).1
  · simpa [A, Set.ncard_eq_toFinset_card S hf] using hbound
  · intro a ha b hb
    obtain ⟨haA, hac⟩ := Finset.mem_filter.mp ha
    obtain ⟨hbA, hbc⟩ := Finset.mem_filter.mp hb
    exact hcolor a (hf.mem_toFinset.mp haA) b (hf.mem_toFinset.mp hbA) (hac.trans hbc.symm)

/-- If a common nonzero integer divides all matrix entries, dividing the
entries preserves the rank-two Gram equations. -/
theorem gram_of_division {α : Type*} {S : Set α} (d : α → α → ℤ)
    (hG : GramCompatible S d) (t : ℤ) (ht : t ≠ 0)
    (hdiv : ∀ a ∈ S, ∀ b ∈ S, t ∣ d a b) :
    GramCompatible S (fun a b => d a b / t) := by
  intro a ha b hb c hc e he
  have hrep (x y : α) (hx : x ∈ S) (hy : y ∈ S) : d x y = (d x y / t)*t :=
    (Int.ediv_mul_cancel (hdiv x hx y hy)).symm
  have hh := hG a ha b hb c hc e he
  rw [hrep a b ha hb, hrep a c ha hc, hrep a e ha he,
    hrep b c hb hc, hrep b e hb he, hrep c e hc he] at hh
  have hfactor : reducedGram (((d a b / t)*t)^2) (((d a c / t)*t)^2)
      (((d a e / t)*t)^2) (((d b c / t)*t)^2) (((d b e / t)*t)^2)
      (((d c e / t)*t)^2) = t^6 *
      reducedGram ((d a b / t)^2) ((d a c / t)^2) ((d a e / t)^2)
        ((d b c / t)^2) ((d b e / t)^2) ((d c e / t)^2) := by
    simp only [reducedGram]
    ring
  rw [hfactor] at hh
  exact (mul_eq_zero.mp hh).resolve_left (pow_ne_zero 6 ht)

/-- Iterating the parity colouring gives a large subconfiguration all of
whose distances are divisible by `2^k`.  The fraction `3^(-k)` shrinks, so
this does not yield a cardinality bound independent of the scale. -/
theorem gram_hierarchy {α : Type*} {S : Set α} (hf : S.Finite)
    (d : α → α → ℤ) (hG : GramCompatible S d) (k : ℕ) :
    ∃ T : Set α, T ⊆ S ∧ T.Finite ∧ S.ncard ≤ 3^k*T.ncard ∧
      ∀ a ∈ T, ∀ b ∈ T, (2 : ℤ)^k ∣ d a b := by
  induction k with
  | zero =>
    refine ⟨S, Set.Subset.rfl, hf, ?_, ?_⟩
    · simp
    · intro a ha b hb
      simp
  | succ k ih =>
    obtain ⟨T, hTS, hTf, hcard, hdiv⟩ := ih
    have hTG : GramCompatible T d := by
      intro a ha b hb c hc e he
      exact hG a (hTS ha) b (hTS hb) c (hTS hc) e (hTS he)
    let q : α → α → ℤ := fun a b => d a b / (2 : ℤ)^k
    have hQG : GramCompatible T q := gram_of_division d hTG _ (pow_ne_zero k (by norm_num)) hdiv
    obtain ⟨U, hUT, hUf, hUC, hUeven⟩ := gram_large_even_subset hTf q hQG
    refine ⟨U, hUT.trans hTS, hUf, ?_, ?_⟩
    · calc
        S.ncard ≤ 3^k*T.ncard := hcard
        _ ≤ 3^k*(3*U.ncard) := Nat.mul_le_mul_left _ hUC
        _ = 3^(k+1)*U.ncard := by rw [pow_succ]; ring
    · intro a ha b hb
      have hOld := hdiv a (hUT ha) b (hUT hb)
      have hEven := even_iff_two_dvd.mp (hUeven a ha b hb)
      obtain ⟨r, hr⟩ := hEven
      change d a b / (2 : ℤ)^k = 2*r at hr
      refine ⟨r, ?_⟩
      rw [pow_succ]
      calc
        d a b = (d a b / (2 : ℤ)^k) * (2 : ℤ)^k := (Int.ediv_mul_cancel hOld).symm
        _ = ((2 : ℤ)^k * 2) * r := by rw [hr]; ring

/-- The hierarchy instantiated for the actual Euclidean distance. -/
theorem planar_distance_hierarchy {S : Set ℝ²} (hf : S.Finite) (h : DistanceIntegral S)
    (k : ℕ) : ∃ T : Set ℝ², T ⊆ S ∧ T.Finite ∧ S.ncard ≤ 3^k*T.ncard ∧
      ∀ a ∈ T, ∀ b ∈ T, (2 : ℤ)^k ∣ intDist a b := by
  have hG : GramCompatible S intDist := by
    intro a ha b hb c hc e he
    exact intDist_reducedGram h ha hb hc he
  exact gram_hierarchy hf intDist hG k

#print axioms planar_reducedGram
#print axioms odd_edge_type_table
#print axioms odd_distance_graph_three_colorable
#print axioms large_even_distance_subset
#print axioms not_four_pairwise_odd
#print axioms heron_product_integer_square
#print axioms gram_hierarchy
#print axioms planar_distance_hierarchy

end Erdos213ParityResearch
