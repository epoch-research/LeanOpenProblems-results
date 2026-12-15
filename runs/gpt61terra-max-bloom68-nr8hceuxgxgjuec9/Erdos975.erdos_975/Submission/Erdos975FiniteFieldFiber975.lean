import Mathlib

/-!
Finite multiplication fibers underlying the good-prime local density in the
number-field approach to Erdős 975.  These are finite statements only; no
asymptotic or instance of the original theorem is claimed.
-/

namespace Erdos975FiniteFieldFiber975

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Ordered factorizations of `z` inside a finite field. -/
noncomputable def factorPairs (z : F) : Finset (F × F) := by
  classical
  exact Finset.univ.filter fun xy => xy.1 * xy.2 = z

/-- A nonzero target has exactly `card F - 1` ordered factorizations. -/
theorem card_factorPairs_of_ne_zero (z : F) (hz : z ≠ 0) :
    (factorPairs z).card = Fintype.card F - 1 := by
  classical
  let emb : F ↪ F × F :=
    ⟨fun x => (x, z / x), fun x y h => congrArg Prod.fst h⟩
  have hs : factorPairs z = (Finset.univ.erase 0).map emb := by
    ext ⟨x, y⟩
    simp only [factorPairs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_map, Finset.mem_erase, and_true, emb]
    constructor
    · intro h
      have hx : x ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at h
        exact hz h.symm
      have hy : z / x = y := ((eq_div_iff hx).2 (by simpa [mul_comm] using h)).symm
      exact ⟨x, hx, Prod.ext rfl hy⟩
    · rintro ⟨t, ht, htxy⟩
      have htx : t = x := congrArg Prod.fst htxy
      have hty : z / t = y := congrArg Prod.snd htxy
      rw [← htx, ← hty]
      exact mul_div_cancel₀ z ht
  rw [hs, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ 0),
    Finset.card_univ]

/-- The zero target has `2 * card F - 1` ordered factorizations, without
    counting `(0,0)` twice. -/
theorem card_factorPairs_zero :
    (factorPairs (0 : F)).card = Fintype.card F + (Fintype.card F - 1) := by
  classical
  let embA : F ↪ F × F :=
    ⟨fun y => (0, y), fun x y h => congrArg Prod.snd h⟩
  let embB : F ↪ F × F :=
    ⟨fun x => (x, 0), fun x y h => congrArg Prod.fst h⟩
  let A : Finset (F × F) := Finset.univ.map embA
  let B : Finset (F × F) := (Finset.univ.erase 0).map embB
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro xy ha hb
    rcases Finset.mem_map.mp ha with ⟨a, _, ha⟩
    rcases Finset.mem_map.mp hb with ⟨b, hb, hb'⟩
    have hb0 : b ≠ 0 := (Finset.mem_erase.mp hb).1
    have hfirst : (0 : F) = b := by
      have hh := (congrArg Prod.fst ha).trans (congrArg Prod.fst hb').symm
      change (0 : F) = b at hh
      exact hh
    exact hb0 hfirst.symm
  have hs : factorPairs (0 : F) = A ∪ B := by
    ext ⟨x, y⟩
    simp only [factorPairs, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union]
    constructor
    · intro h
      by_cases hx : x = 0
      · left
        apply Finset.mem_map.mpr
        refine ⟨y, Finset.mem_univ _, ?_⟩
        change (0, y) = (x, y)
        exact Prod.ext hx.symm rfl
      · right
        have hy : y = 0 := (mul_eq_zero.mp h).resolve_left hx
        apply Finset.mem_map.mpr
        refine ⟨x, Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩, ?_⟩
        change (x, 0) = (x, y)
        exact Prod.ext rfl hy.symm
    · rintro (ha | hb)
      · rcases Finset.mem_map.mp ha with ⟨a, _, ha⟩
        have hx : x = 0 := by
          have hh := congrArg Prod.fst ha
          change (0 : F) = x at hh
          exact hh.symm
        simp [hx]
      · rcases Finset.mem_map.mp hb with ⟨b, _, hb⟩
        have hy : y = 0 := by
          have hh := congrArg Prod.snd hb
          change (0 : F) = y at hh
          exact hh.symm
        simp [hy]
  rw [hs, Finset.card_union_of_disjoint hd]
  simp [A, B, Finset.card_map, Finset.card_erase_of_mem]

/-- Uniform pointwise formula, convenient for local-density sums. -/
theorem card_factorPairs (z : F) :
    (factorPairs z).card = (Fintype.card F - 1) +
      if z = 0 then Fintype.card F else 0 := by
  classical
  by_cases hz : z = 0
  · subst z
    simp only [if_true]
    rw [card_factorPairs_zero]
    omega
  · simp [hz, card_factorPairs_of_ne_zero z hz]

/-- Summing fibers over the target is exactly `card F ^ 2`. -/
theorem sum_card_factorPairs :
    (∑ z : F, (factorPairs z).card) = (Fintype.card F)^2 := by
  classical
  simp only [card_factorPairs, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  have hq : 1 ≤ Fintype.card F := Fintype.card_pos
  nlinarith [Nat.sub_add_cancel hq]

#print axioms card_factorPairs_of_ne_zero
#print axioms card_factorPairs_zero
#print axioms card_factorPairs
#print axioms sum_card_factorPairs

end Erdos975FiniteFieldFiber975
