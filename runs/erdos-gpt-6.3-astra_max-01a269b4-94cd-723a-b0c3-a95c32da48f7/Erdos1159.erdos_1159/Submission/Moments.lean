import Submission.Affine

/-! Incidence moments and a necessary lower bound on any universal constant. -/

open Configuration ProjectivePlane
namespace Erdos1159

section

variable {P L : Type} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]

noncomputable def hits (S : Set P) (l : L) : ℤ := (S ∩ {p : P | p ∈ l}).ncard

omit [Fintype L] [ProjectivePlane P L] in
open scoped Classical in
private theorem hits_eq (S : Set P) (l : L) :
    hits S l = ∑ p ∈ S.toFinset, if p ∈ l then (1 : ℤ) else 0 := by
  rw [hits, Set.ncard_eq_toFinset_card', Finset.sum_boole]
  congr 2
  ext
  simp

open scoped Classical in
private theorem sum_incidence (p : P) :
    (∑ l : L, if p ∈ l then (1 : ℤ) else 0) = (order P L : ℤ) + 1 := by
  rw [Finset.sum_boole, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
    ← lineCount, lineCount_eq]
  simp

open scoped Classical in
private theorem sum_incidence_pair (p r : P) :
    (∑ l : L, (if p ∈ l then (1 : ℤ) else 0) * (if r ∈ l then 1 else 0)) =
      (if p = r then (order P L : ℤ) else 0) + 1 := by
  by_cases he : p = r
  · subst r
    rw [if_pos rfl, ← sum_incidence p]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    split <;> simp
  · obtain ⟨l, hl, hu⟩ := HasLines.existsUnique_line P L p r he
    rw [Finset.sum_eq_single l, if_neg he]
    · simp [hl]
    · intro k _ hk
      by_cases hp : p ∈ k
      · have hr : r ∉ k := fun h => hk (hu k ⟨hp, h⟩)
        simp [hr]
      · simp [hp]
    · simp

theorem first_moment (S : Set P) :
    (∑ l : L, hits S l) = S.ncard * ((order P L : ℤ) + 1) := by
  classical
  simp_rw [hits_eq]
  rw [Finset.sum_comm]
  simp_rw [sum_incidence]
  rw [Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card']

theorem second_moment (S : Set P) :
    (∑ l : L, hits S l ^ 2) = S.ncard * ((order P L : ℤ) + S.ncard) := by
  classical
  simp_rw [hits_eq, sq, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  have h (p : P) (hp : p ∈ S.toFinset) :
      (∑ l : L, ∑ r ∈ S.toFinset,
         (if p ∈ l then (1 : ℤ) else 0) * (if r ∈ l then 1 else 0)) =
          (order P L : ℤ) + S.ncard := by
    rw [Finset.sum_comm]
    simp_rw [sum_incidence_pair]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq, if_pos hp, Finset.sum_const,
      nsmul_eq_mul, mul_one, Set.ncard_eq_toFinset_card']
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, Set.ncard_eq_toFinset_card']

/-- Every blocker with maximum line intersection `C` satisfies the following quadratic
inequality in its size and the order of the plane. -/
theorem moment_bound (S : Set P) (C : ℕ)
    (h : ∀ l : L, 1 ≤ (S ∩ {p : P | p ∈ l}).ncard ∧ (S ∩ {p : P | p ∈ l}).ncard ≤ C) :
    (S.ncard : ℤ) * (S.ncard - (1 : ℤ)) + (C : ℤ) * Fintype.card L ≤
      (C : ℤ) * (order P L + (1 : ℤ)) * S.ncard := by
  have hv (l : L) : hits S l ^ 2 - ((C : ℤ) + 1) * hits S l + C ≤ 0 := by
    have h1 : 1 ≤ hits S l := by unfold hits; exact_mod_cast (h l).1
    have h2 : hits S l ≤ C := by unfold hits; exact_mod_cast (h l).2
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h1) (sub_nonpos.mpr h2)]
  have H := Finset.sum_nonpos (s := Finset.univ) (fun l _ => hv l)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, second_moment,
    first_moment, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at H
  linarith

/-- Exact cost of intermediate intersection sizes. At cap four each such line
costs exactly two, so there can be only linearly many in the order. -/
theorem four_exceptional (S : Set P)
    (h : ∀ l : L, 1 ≤ (S ∩ {p : P | p ∈ l}).ncard ∧ (S ∩ {p : P | p ∈ l}).ncard ≤ 4) :
    let E := {l : L | hits S l = 2 ∨ hits S l = 3}
    let q : ℤ := order P L
    (2 * (S.ncard : ℤ) - 4*q - 5)^2 + 8 * E.ncard = 24*q + 9 ∧
      E.ncard ≤ 3 * order P L + 1 := by
  classical
  intro E q
  have pointwise (l : L) :
      (hits S l ^ 2 - 5 * hits S l + 4) = -2 * (if l ∈ E then (1 : ℤ) else 0) := by
    have lo : 1 ≤ hits S l := by unfold hits; exact_mod_cast (h l).1
    have hi : hits S l ≤ 4 := by unfold hits; exact_mod_cast (h l).2
    split_ifs with hm
    · change hits S l = 2 ∨ hits S l = 3 at hm
      rcases hm with hm | hm <;> rw [hm] <;> norm_num
    · change ¬ (hits S l = 2 ∨ hits S l = 3) at hm
      have : hits S l = 1 ∨ hits S l = 4 := by omega
      rcases this with e | e <;> rw [e] <;> norm_num
  have total := Finset.sum_congr (s₁ := Finset.univ) rfl (fun l _ => pointwise l)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, second_moment,
    first_moment, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_boole, card_lines P L] at total
  have he : Finset.univ.filter (fun l => l ∈ E) = E.toFinset := by ext; simp
  rw [he, ← Set.ncard_eq_toFinset_card'] at total
  push_cast at total
  have ident : (2 * (S.ncard : ℤ) - 4*q - 5)^2 + 8 * E.ncard = 24*q + 9 := by
    unfold q
    linear_combination 4 * total
  refine ⟨ident, ?_⟩
  have := sq_nonneg (2 * (S.ncard : ℤ) - 4*q - 5)
  unfold q at *
  omega

open scoped Classical in
/-- A point on no line with an intermediate intersection forces a congruence
on the size of the blocker. This applies to every proposed cap. -/
theorem pencil_congruence (S : Set P) (C : ℕ) (p : P)
    (hp : ∀ l : L, p ∈ l → hits S l = 1 ∨ hits S l = C) :
    (C : ℤ) - 1 ∣ (S.ncard : ℤ) - 1 - (if p ∈ S then (0 : ℤ) else order P L) := by
  classical
  have hd : (C : ℤ) - 1 ∣ ∑ l : L,
      ((if p ∈ l then (1 : ℤ) else 0) * hits S l - (if p ∈ l then 1 else 0)) := by
    refine Finset.dvd_sum fun l _ => ?_
    by_cases hl : p ∈ l
    · rcases hp l hl with e|e <;> simp [hl, e]
    · simp [hl]
  rw [Finset.sum_sub_distrib, sum_incidence] at hd
  simp_rw [hits_eq, Finset.mul_sum] at hd
  rw [Finset.sum_comm] at hd
  simp_rw [sum_incidence_pair] at hd
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.sum_const, nsmul_eq_mul,
    mul_one, ← Set.ncard_eq_toFinset_card'] at hd
  by_cases h : p ∈ S <;> simp only [Set.mem_toFinset, h, if_true, if_false] at hd ⊢ <;>
    convert hd using 1 <;> ring

end

open Erdos1159.Affine in
/-- The plane of order five already excludes every `C < 4`. -/
theorem four_le_of_universal {C : ℕ}
    (h : ∀ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L),
      ∀ _ : ProjectivePlane P L, ∃ S : Set P, ∀ l : L,
        1 ≤ (S ∩ {p : P | p ∈ l}).ncard ∧ (S ∩ {p : P | p ∈ l}).ncard ≤ C) :
    4 ≤ C := by
  let prime : Fact (Nat.Prime 5) := ⟨by decide⟩
  let f : ZMod 5 → ZMod 5 → ZMod 5 := (· * ·)
  have hf : DifferenceProperty f := by
    intro m n hmn
    simp only [f, ← sub_mul]
    exact (Fintype.bijective_iff_injective_and_card _).2
      ⟨mul_right_injective₀ (sub_ne_zero.mpr hmn), rfl⟩
  let I := incidence f
  let plane := dualPlane f hf
  let P := Label (ZMod 5)
  have hcard : Fintype.card P = 31 := by decide
  have hq : order P P = 5 := by
    have hh := ProjectivePlane.card_points P P
    rw [hcard] at hh
    by_cases h' : order P P < 5
    · nlinarith
    · nlinarith
  obtain ⟨S, hS⟩ := h P P I inferInstance inferInstance plane
  by_contra! hc
  have h3 : C ≤ 3 := by omega
  have hbound := moment_bound S 3 (L := P) (fun l => ⟨(hS l).1, (hS l).2.trans h3⟩)
  rw [hq, hcard] at hbound
  norm_num at hbound
  nlinarith [sq_nonneg (2 * (S.ncard : ℤ) - 19)]

end Erdos1159
