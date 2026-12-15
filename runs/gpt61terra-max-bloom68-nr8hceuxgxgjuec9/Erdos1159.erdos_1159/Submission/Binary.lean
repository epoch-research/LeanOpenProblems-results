import FormalConjecturesUtil
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Algebraic ingredient for bounded blocking sets in binary projective planes

We prove, independently of `Submission.Spec`, that the points represented by
`(x, x², x⁴ + t)` with `t ∈ 𝔽₂` meet each line in between 1 and 7
points in every projective plane over a finite field of characteristic 2.
The proof uses only the usual classical axioms.
-/

open Polynomial Configuration Projectivization Matrix
open scoped LinearAlgebra.Projectivization

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

namespace Erdos1159.Binary

variable (K : Type) [Field K] [Fintype K] [CharP K 2]

local instance : Fact (Nat.Prime 2) := ⟨by norm_num⟩
local instance : Algebra (ZMod 2) K := ZMod.algebra K 2

noncomputable def binaryForm (a b c : K) : K × ZMod 2 →+ K where
  toFun z := a * z.1 + b * z.1 ^ 2 + c * (z.1 ^ 4 + algebraMap (ZMod 2) K z.2)
  map_zero' := by simp
  map_add' := by
    intro u v
    have hsquare : (u.1 + v.1) ^ 2 = u.1 ^ 2 + v.1 ^ 2 := add_pow_char _ _ 2
    have hfourth : (u.1 + v.1) ^ 4 = u.1 ^ 4 + v.1 ^ 4 := by
      simpa using (add_pow_char_pow u.1 v.1 2 2)
    simp only [Prod.fst_add, Prod.snd_add, map_add, hsquare, hfourth]
    ring

theorem binaryForm_has_nonzero_kernel (a b c : K) :
    ∃ z : K × ZMod 2, z ≠ 0 ∧ binaryForm K a b c z = 0 := by
  have hcard : Fintype.card K < Fintype.card (K × ZMod 2) := by
    rw [Fintype.card_prod, ZMod.card]
    have hp : 0 < Fintype.card K := Fintype.card_pos
    omega
  obtain ⟨u, v, huv, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt (binaryForm K a b c) hcard
  refine ⟨u - v, sub_ne_zero.mpr huv, ?_⟩
  rw [map_sub, heq, sub_self]


noncomputable def quartic (a b c : K) (t : ZMod 2) : K[X] :=
  monomial 1 a + monomial 2 b + monomial 4 c + C (c * algebraMap (ZMod 2) K t)

lemma quartic_ne_zero (a b c : K) (t : ZMod 2) (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    quartic K a b c t ≠ 0 := by
  intro hz
  have ha := congrArg (fun f : K[X] => f.coeff 1) hz
  have hb := congrArg (fun f : K[X] => f.coeff 2) hz
  have hc := congrArg (fun f : K[X] => f.coeff 4) hz
  simp [quartic, coeff_monomial, coeff_C] at ha hb hc
  exact h.elim (fun h => h ha) (fun h => h.elim (fun h => h hb) (fun h => h hc))

lemma quartic_degree_le (a b c : K) (t : ZMod 2) :
    (quartic K a b c t).natDegree ≤ 4 := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro n hn
  have h1 : 1 ≠ n := by omega
  have h2 : 2 ≠ n := by omega
  have h4 : 4 ≠ n := by omega
  have h0 : n ≠ 0 := by omega
  simp [quartic, coeff_monomial, coeff_C, h1, h2, h4, h0]

lemma quartic_eval (a b c : K) (t : ZMod 2) (x : K) :
    (quartic K a b c t).eval x = binaryForm K a b c (x, t) := by
  simp [quartic, binaryForm, eval_monomial, pow_one]
  ring

lemma quartic_roots_ncard_le_four (a b c : K) (t : ZMod 2)
    (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ({x : K | binaryForm K a b c (x, t) = 0} : Set K).ncard ≤ 4 := by
  have hsubset : {x : K | binaryForm K a b c (x, t) = 0} ⊆
      (quartic K a b c t).rootSet K := by
    intro x hx
    rw [mem_rootSet_of_ne (quartic_ne_zero K a b c t h)]
    simpa [quartic_eval] using hx
  calc
    _ ≤ ((quartic K a b c t).rootSet K).ncard := Set.ncard_le_ncard hsubset
    _ ≤ (quartic K a b c t).natDegree := Polynomial.ncard_rootSet_le _ _
    _ ≤ 4 := quartic_degree_le K a b c t


lemma binaryForm_nonzero_kernel_ncard_le_seven (a b c : K)
    (h : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) :
    ({z : K × ZMod 2 | z ≠ 0 ∧ binaryForm K a b c z = 0} : Set (K × ZMod 2)).ncard ≤ 7 := by
  classical
  let kerSet : Set (K × ZMod 2) := {z | binaryForm K a b c z = 0}
  let roots (t : ZMod 2) : Set K := {x | binaryForm K a b c (x, t) = 0}
  let a0 : Set (K × ZMod 2) := roots 0 ×ˢ {0}
  let a1 : Set (K × ZMod 2) := roots 1 ×ˢ {1}
  have hc0 : a0.ncard ≤ 4 := by
    dsimp [a0, roots]
    rw [Set.ncard_prod, Set.ncard_singleton, Nat.mul_one]
    exact quartic_roots_ncard_le_four K a b c 0 h
  have hc1 : a1.ncard ≤ 4 := by
    dsimp [a1, roots]
    rw [Set.ncard_prod, Set.ncard_singleton, Nat.mul_one]
    exact quartic_roots_ncard_le_four K a b c 1 h
  have hcover : kerSet ⊆ a0 ∪ a1 := by
    rintro ⟨x,t⟩ ht
    have ht' : t = 0 ∨ t = 1 := by fin_cases t <;> first | exact Or.inl rfl | exact Or.inr rfl
    rcases ht' with rfl | rfl
    · exact Or.inl ⟨ht, rfl⟩
    · exact Or.inr ⟨ht, rfl⟩
  have hkcard : kerSet.ncard ≤ 8 := by
    calc
      kerSet.ncard ≤ (a0 ∪ a1).ncard := Set.ncard_le_ncard hcover
      _ ≤ a0.ncard + a1.ncard := Set.ncard_union_le a0 a1
      _ ≤ 8 := by omega
  have hzero : ({0} : Set (K × ZMod 2)) ⊆ kerSet := by
    intro z hz
    simp only [Set.mem_singleton_iff] at hz
    subst z
    exact map_zero _
  have hdiff := Set.ncard_sdiff hzero (by simp : ({0} : Set (K × ZMod 2)).Finite)
  rw [Set.ncard_singleton] at hdiff
  have heq : {z : K × ZMod 2 | z ≠ 0 ∧ binaryForm K a b c z = 0} = kerSet \ {0} := by
    ext z
    simp [kerSet, and_comm]
  rw [heq, hdiff]
  omega


abbrev BinaryPG := ℙ K (Fin 3 → K)

def binaryVector (z : K × ZMod 2) : Fin 3 → K :=
  ![z.1, z.1 ^ 2, z.1 ^ 4 + algebraMap (ZMod 2) K z.2]

lemma binaryVector_ne_zero {z : K × ZMod 2} (hz : z ≠ 0) :
    binaryVector K z ≠ 0 := by
  intro hv
  have hx : z.1 = 0 := by
    have h := congrFun hv 0
    simpa [binaryVector] using h
  have ht' : algebraMap (ZMod 2) K z.2 = 0 := by
    have h := congrFun hv 2
    simpa [binaryVector, hx] using h
  have ht : z.2 = 0 := (map_eq_zero (algebraMap (ZMod 2) K)).mp ht'
  apply hz
  exact Prod.ext hx ht

noncomputable def binaryPoint (z : K × ZMod 2) : BinaryPG K := by
  classical
  exact if hz : z ≠ 0 then
      Projectivization.mk K (binaryVector K z) (binaryVector_ne_zero K hz)
    else
      Projectivization.mk K ![0, 0, 1] (by simp)

lemma binaryPoint_mem_line (z : K × ZMod 2) (hz : z ≠ 0)
    (w : Fin 3 → K) (hw : w ≠ 0) :
    binaryPoint K z ∈ Projectivization.mk K w hw ↔
      binaryForm K (w 0) (w 1) (w 2) z = 0 := by
  classical
  rw [binaryPoint, dif_pos hz, Configuration.ofField.mem_iff,
    Projectivization.orthogonal_mk]
  simp [binaryVector, dotProduct, Fin.sum_univ_three, binaryForm]
  ring_nf


noncomputable def binarySet : Set (BinaryPG K) :=
  binaryPoint K '' {z : K × ZMod 2 | z ≠ 0}

lemma nonzero_coefficients (w : Fin 3 → K) (hw : w ≠ 0) :
    w 0 ≠ 0 ∨ w 1 ≠ 0 ∨ w 2 ≠ 0 := by
  by_contra h
  simp only [not_or, not_not] at h
  apply hw
  rcases h with ⟨h0, h1, h2⟩
  funext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

theorem binary_blocking_seven :
    ∀ l : BinaryPG K,
      1 ≤ (binarySet K ∩ {p : BinaryPG K | p ∈ l}).ncard ∧
      (binarySet K ∩ {p : BinaryPG K | p ∈ l}).ncard ≤ 7 := by
  classical
  intro l
  induction l using Projectivization.ind with
  | h w hw =>
    let a := w 0
    let b := w 1
    let c := w 2
    have hcoeff : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := nonzero_coefficients K w hw
    let kerNonzero : Set (K × ZMod 2) :=
      {z | z ≠ 0 ∧ binaryForm K a b c z = 0}
    have hset : binarySet K ∩ {p : BinaryPG K | p ∈ Projectivization.mk K w hw} =
        binaryPoint K '' kerNonzero := by
      ext p
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, hl⟩
        exact ⟨z, ⟨hz, (binaryPoint_mem_line K z hz w hw).mp hl⟩, rfl⟩
      · rintro ⟨z, ⟨hz, hf⟩, rfl⟩
        exact ⟨⟨z, hz, rfl⟩, (binaryPoint_mem_line K z hz w hw).mpr hf⟩
    rw [hset]
    constructor
    · obtain ⟨z, hz, hf⟩ := binaryForm_has_nonzero_kernel K a b c
      have hn : (binaryPoint K '' kerNonzero).Nonempty := ⟨binaryPoint K z, ⟨z, ⟨hz, hf⟩, rfl⟩⟩
      exact (Set.ncard_pos).2 hn
    · exact (Set.ncard_image_le).trans (binaryForm_nonzero_kernel_ncard_le_seven K a b c hcoeff)


theorem binary_galois_blocking_seven (h : ℕ) :
    letI : Fintype (GaloisField 2 h) := Fintype.ofFinite _
    ∃ S : Set (BinaryPG (GaloisField 2 h)), ∀ l : BinaryPG (GaloisField 2 h),
      1 ≤ (S ∩ {p : BinaryPG (GaloisField 2 h) | p ∈ l}).ncard ∧
      (S ∩ {p : BinaryPG (GaloisField 2 h) | p ∈ l}).ncard ≤ 7 := by
  letI : Fintype (GaloisField 2 h) := Fintype.ofFinite _
  exact ⟨binarySet _, binary_blocking_seven _⟩


end Erdos1159.Binary
