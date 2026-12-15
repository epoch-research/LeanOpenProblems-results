import FormalConjecturesUtil

/-! Incidence-moment lower bounds for Erdős problem 1159. -/

open Configuration Finset
open scoped BigOperators LinearAlgebra.Projectivization Classical

namespace Erdos1159.Bounds

set_option linter.unusedSectionVars false

section General
variable {P L : Type} [Membership P L] [Fintype P] [Fintype L] [ProjectivePlane P L]

local notation "ord" => (ProjectivePlane.order P L)

noncomputable def secantCount (S : Finset P) (l : L) : ℕ := by
  classical
  exact (S.filter fun p => p ∈ l).card

lemma line_through_point_count (p : P) :
    (univ.filter fun l : L => p ∈ l).card = ord + 1 := by
  classical
  have h := ProjectivePlane.lineCount_eq L p
  unfold lineCount at h
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h
  exact h

lemma line_through_pair_count (p r : P) :
    (univ.filter fun l : L => p ∈ l ∧ r ∈ l).card =
      if p = r then ord + 1 else 1 := by
  classical
  by_cases h : p = r
  · subst r
    simpa using line_through_point_count (L := L) p
  · simp only [h, ite_false]
    obtain ⟨l, hl, hu⟩ := HasLines.existsUnique_line P L p r h
    have heq : (univ.filter fun m : L => p ∈ m ∧ r ∈ m) = {l} := by
      ext m
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun hm => hu m hm, fun hm => hm ▸ hl⟩
    rw [heq, card_singleton]

lemma first_moment (S : Finset P) :
    (∑ l : L, (secantCount S l : ℤ)) = (S.card : ℤ) * ((ord : ℤ) + 1) := by
  classical
  calc
    (∑ l : L, (secantCount S l : ℤ)) =
        ∑ l : L, ∑ p ∈ S, if p ∈ l then (1 : ℤ) else 0 := by
      apply sum_congr rfl
      intro l _
      simp [secantCount, sum_boole]
    _ = ∑ p ∈ S, ∑ l : L, if p ∈ l then (1 : ℤ) else 0 := by rw [sum_comm]
    _ = ∑ _p ∈ S, ((ord : ℤ) + 1) := by
      apply sum_congr rfl
      intro p _
      rw [sum_boole, line_through_point_count]
      simp
    _ = _ := by simp

lemma square_expand (S : Finset P) (l : L) :
    (secantCount S l : ℤ)^2 =
      ∑ p ∈ S, ∑ r ∈ S, if p ∈ l ∧ r ∈ l then (1 : ℤ) else 0 := by
  classical
  calc
    (secantCount S l : ℤ)^2 =
        (∑ p ∈ S, if p ∈ l then (1 : ℤ) else 0) *
          (∑ r ∈ S, if r ∈ l then (1 : ℤ) else 0) := by
      simp [secantCount, sum_boole, pow_two]
    _ = _ := by
      simp only [sum_mul, mul_sum]
      apply sum_congr rfl
      intro p hp
      apply sum_congr rfl
      intro r hr
      by_cases hpl : p ∈ l <;> by_cases hrl : r ∈ l <;> simp [hpl, hrl]

lemma diagonal_sum (S : Finset P) (p : P) (hp : p ∈ S) :
    (∑ r ∈ S, if p = r then ((ord : ℤ) + 1) else 1) = (S.card : ℤ) + (ord : ℤ) := by
  classical
  calc
    (∑ r ∈ S, if p = r then ((ord : ℤ) + 1) else 1) =
        ∑ r ∈ S, ((if p = r then (ord : ℤ) else 0) + 1) := by
      apply sum_congr rfl
      intro r hr
      by_cases h : p = r <;> simp [h]
    _ = _ := by
      rw [sum_add_distrib]
      simp [hp, add_comm]

lemma second_moment (S : Finset P) :
    (∑ l : L, (secantCount S l : ℤ)^2) =
      (S.card : ℤ)^2 + (ord : ℤ) * (S.card : ℤ) := by
  classical
  calc
    (∑ l : L, (secantCount S l : ℤ)^2) =
        ∑ l : L, ∑ p ∈ S, ∑ r ∈ S,
          if p ∈ l ∧ r ∈ l then (1 : ℤ) else 0 := by
      apply sum_congr rfl
      intro l _
      exact square_expand S l
    _ = ∑ p ∈ S, ∑ r ∈ S, ∑ l : L,
          if p ∈ l ∧ r ∈ l then (1 : ℤ) else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro p _
      rw [sum_comm]
    _ = ∑ p ∈ S, ∑ r ∈ S, if p = r then ((ord : ℤ) + 1) else 1 := by
      apply sum_congr rfl
      intro p _
      apply sum_congr rfl
      intro r _
      rw [sum_boole, line_through_pair_count]
      split_ifs <;> simp
    _ = ∑ _p ∈ S, ((S.card : ℤ) + (ord : ℤ)) := by
      apply sum_congr rfl
      intro p hp
      exact diagonal_sum S p hp
    _ = _ := by simp; ring

theorem no_three_blocking_if_order_ge_five (hord : 5 ≤ ord) :
    ¬ ∃ S : Set P, ∀ l : L,
      1 ≤ (S ∩ {p : P | p ∈ l}).ncard ∧
      (S ∩ {p : P | p ∈ l}).ncard ≤ 3 := by
  classical
  rintro ⟨S, hS⟩
  let s : Finset P := S.toFinset
  have hcount (l : L) : secantCount s l = (S ∩ {p : P | p ∈ l}).ncard := by
    rw [Set.ncard_eq_toFinset_card]
    unfold secantCount
    congr 1
    ext p
    simp [s]
  have hbound (l : L) : 1 ≤ secantCount s l ∧ secantCount s l ≤ 3 := by
    rw [hcount]
    exact hS l
  have hline (l : L) : (secantCount s l : ℤ)^2 + 3 ≤ 4 * (secantCount s l : ℤ) := by
    have hk₁ : (1 : ℤ) ≤ secantCount s l := by exact_mod_cast (hbound l).1
    have hk₃ : (secantCount s l : ℤ) ≤ 3 := by exact_mod_cast (hbound l).2
    have hprod : 0 ≤ ((secantCount s l : ℤ) - 1) * (3 - (secantCount s l : ℤ)) :=
      mul_nonneg (by omega) (by omega)
    nlinarith
  have hsum :
      (∑ l : L, ((secantCount s l : ℤ)^2 + 3)) ≤
        ∑ l : L, 4 * (secantCount s l : ℤ) :=
    sum_le_sum (fun l _ => hline l)
  rw [sum_add_distrib, ← mul_sum, second_moment, first_moment] at hsum
  simp only [sum_const, card_univ, nsmul_eq_mul, ProjectivePlane.card_lines,
    Nat.cast_add, Nat.cast_pow, Nat.cast_one] at hsum
  have hq : (5 : ℤ) ≤ ord := by exact_mod_cast hord
  have hsq := sq_nonneg (2 * (s.card : ℤ) - 3 * (ord : ℤ) - 4)
  have hprod : 0 ≤ ((ord : ℤ) - 5) * (ord : ℤ) := mul_nonneg (by omega) (by omega)
  nlinarith

end General

instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

abbrev PG5 := ℙ (ZMod 5) (Fin 3 → ZMod 5)

noncomputable instance : Fintype PG5 := Fintype.ofFinite _

lemma pg5_order : ProjectivePlane.order PG5 PG5 = 5 := by
  classical
  have hcard := Projectivization.card_of_finrank (ZMod 5) (Fin 3 → ZMod 5)
    (n := 3) (Module.finrank_fin_fun (ZMod 5))
  norm_num [Finset.sum_range_succ, Nat.card_zmod] at hcard
  have hplane := ProjectivePlane.card_points PG5 PG5
  change Fintype.card PG5 = 31 at hcard
  nlinarith

-- C = 3 fails already for the projective plane over the field with five elements.
theorem no_universal_three :
    ¬ (∀ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L),
        ∀ _ : ProjectivePlane P L, ∃ S : Set P, ∀ l : L,
          1 ≤ (S ∩ {p : P | p ∈ l}).ncard ∧ (S ∩ {p : P | p ∈ l}).ncard ≤ 3) := by
  intro h
  have hge : 5 ≤ ProjectivePlane.order PG5 PG5 := by rw [pg5_order]
  exact no_three_blocking_if_order_ge_five hge
    (h PG5 PG5 inferInstance inferInstance inferInstance inferInstance)

theorem any_universal_constant_ge_four (C : ℕ)
    (h : ∀ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L),
        ∀ _ : ProjectivePlane P L, ∃ S : Set P, ∀ l : L,
          1 ≤ (S ∩ {p : P | p ∈ l}).ncard ∧ (S ∩ {p : P | p ∈ l}).ncard ≤ C) :
    4 ≤ C := by
  by_contra hC
  have hC' : C ≤ 3 := by omega
  apply no_universal_three
  intro P L mem finP finL plane
  obtain ⟨S, hS⟩ := h P L mem finP finL plane
  exact ⟨S, fun l => ⟨(hS l).1, (hS l).2.trans hC'⟩⟩

-- Formal integer counts satisfying both moments for arbitrarily large q when C = 4.
-- These are only a feasibility check for the equations, not constructed blocking sets.
theorem moments_allow_four (m : ℕ) :
    let q := 3 * m + 1
    let s := 2 * q
    let n1 := 6 * m^2 + 2
    let n2 := 9 * m + 1
    let n3 := 0
    let n4 := 3 * m^2
    n1 + n2 + n3 + n4 = q^2 + q + 1 ∧
    n1 + 2*n2 + 3*n3 + 4*n4 = (q+1)*s ∧
    n1 + 4*n2 + 9*n3 + 16*n4 = s^2 + q*s := by
  dsimp
  constructor
  · ring
  constructor <;> ring

/-- A single line blocks the plane, with a bound depending on its order. -/
theorem line_gives_blocking_set (P L : Type) [Membership P L] [Fintype P] [Fintype L]
    [ProjectivePlane P L] :
    ∃ S : Set P, ∀ l : L,
      1 ≤ (S ∩ {p : P | p ∈ l}).ncard ∧
        (S ∩ {p : P | p ∈ l}).ncard ≤ ProjectivePlane.order P L + 1 := by
  classical
  obtain ⟨p₁, p₂, p₃, l₁, l₂, l₃, h₁₂, h₁₃, h₂₁, h₂₂, h₂₃, h₃₁, h₃₂, h₃₃⟩ :=
    ProjectivePlane.exists_config (P := P) (L := L)
  refine ⟨{p : P | p ∈ l₂}, fun l => ⟨?_, ?_⟩⟩
  · by_cases h : l₂ = l
    · subst l
      exact Nat.one_le_iff_ne_zero.mpr (by
        apply ne_of_gt
        exact (Set.ncard_pos).2 ⟨p₂, h₂₂, h₂₂⟩)
    · have hp := HasPoints.mkPoint_ax (P := P) (L := L) h
      exact Nat.one_le_iff_ne_zero.mpr (by
        apply ne_of_gt
        exact (Set.ncard_pos).2 ⟨HasPoints.mkPoint h, hp.1, hp.2⟩)
  · calc
      ({p : P | p ∈ l₂} ∩ {p : P | p ∈ l}).ncard
          ≤ ({p : P | p ∈ l₂} : Set P).ncard := Set.ncard_le_ncard Set.inter_subset_left
      _ = pointCount P l₂ := rfl
      _ = ProjectivePlane.order P L + 1 := ProjectivePlane.pointCount_eq P l₂

end Erdos1159.Bounds
