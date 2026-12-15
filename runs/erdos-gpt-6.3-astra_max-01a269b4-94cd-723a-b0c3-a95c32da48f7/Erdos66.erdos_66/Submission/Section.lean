import Submission.Coordinates

/-! # CRT representatives and the section of the low digits -/

namespace Erdos66.Book
open Finset

private lemma pairwise_moduli (B : Book) (I : Finset ℕ) :
    (I : Set ℕ).Pairwise (fun i k ↦ Nat.Coprime (B.D i) (B.D k)) :=
  fun i _ k _ h ↦ (Nat.coprime_primes (B.prime i) (B.prime k)).mpr (B.inj.ne h)

private lemma cast_moduli_zero (B : Book) {I : Finset ℕ} {l : ℕ} (hl : l ∈ I) :
    (B.moduli I : ZMod (B.D l)) = 0 :=
  (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_prod_of_mem B.D hl)

private lemma dvd_sub_of_same (B : Book) {I : Finset ℕ} {x y : ℤ} (h : B.Same I x y) :
    (B.moduli I : ℤ) ∣ y - x := by
  rw [moduli, Nat.cast_prod]
  exact prod_dvd_of_coprime (fun _ hi _ hk hik ↦ (B.pairwise_moduli I hi hk hik).isCoprime)
    fun i hi ↦ (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp (h i hi)

private lemma cast_base_succ (B : Book) (j : ℕ) :
    (B.base (j+1) : ℤ) = (B.base j : ℤ) * B.D j := by
  simp only [base, moduli, prod_range_succ, Nat.cast_mul]

theorem atom_mod (B : Book) (j i l : ℕ) (hi : i < j) (hl : l < j) (x : ℤ) :
    (B.atom j i x : ZMod (B.D l)) = if l = i then (x : ZMod (B.D l)) else 0 := by
  simp only [atom, Int.cast_mul, Int.cast_natCast]
  by_cases h : l = i
  · rw [if_pos h]
    subst l
    have hc : Nat.Coprime (B.moduli ((range j).erase i)) (B.D i) :=
      Nat.Coprime.prod_left fun k hk ↦
        B.pairwise_moduli (range j) (mem_of_mem_erase hk) (mem_range.mpr hi) (ne_of_mem_erase hk)
    rw [ZMod.natCast_zmod_val]
    exact mul_div_cancel₀ _ ((ZMod.isUnit_iff_coprime _ _).mpr hc).ne_zero
  · rw [if_neg h, B.cast_moduli_zero (mem_erase.mpr ⟨h, mem_range.mpr hl⟩), zero_mul]

theorem atom_range (B : Book) {j i : ℕ} (hi : i < j) (x : ℤ) :
    0 ≤ B.atom j i x ∧ B.atom j i x < B.base j := by
  have he : B.moduli ((range j).erase i) * B.D i = B.base j :=
    prod_erase_mul _ _ (mem_range.mpr hi)
  dsimp only [atom]
  refine ⟨by positivity, ?_⟩
  rw [← he, Nat.cast_mul]
  exact mul_lt_mul_of_pos_left (Int.ofNat_lt.mpr (ZMod.val_lt _))
    (Nat.cast_pos.mpr (B.moduli_pos _))

/-- The old representative is the remainder of the new one modulo the old base. -/
theorem jump_spec (B : Book) {j i : ℕ} (hi : i < j) (x : ℤ) :
    B.atom (j+1) i x = B.atom j i x + B.base j * B.jump j i x ∧
      0 ≤ B.jump j i x ∧ B.jump j i x < B.D j := by
  have hi' := Nat.lt_succ_of_lt hi
  obtain ⟨hn, hb⟩ := B.atom_range hi x
  obtain ⟨hn', hb'⟩ := B.atom_range hi' x
  have hp : 0 < (B.base j : ℤ) := Nat.cast_pos.mpr (B.base_pos j)
  unfold jump
  refine ⟨?_, Int.ediv_nonneg hn' hp.le, (Int.ediv_lt_iff_lt_mul hp).mpr ?_⟩
  · have hs : B.Same (range j) (B.atom j i x) (B.atom (j+1) i x) := by
      intro l hl
      have hlj := mem_range.mp hl
      rw [B.atom_mod _ _ _ hi hlj, B.atom_mod _ _ _ hi' (Nat.lt_succ_of_lt hlj)]
    have hm : B.atom j i x % B.base j = B.atom (j+1) i x % B.base j :=
      Int.modEq_iff_dvd.mpr (B.dvd_sub_of_same hs)
    rw [← Int.emod_eq_of_lt hn hb, hm, Int.emod_add_mul_ediv]
  · rw [mul_comm, ← B.cast_base_succ]
    exact hb'

theorem part_range (B : Book) (a : ℕ) {i : ℕ} (hi : i < B.hi a) (x : ℤ) :
    0 ≤ B.part a i x ∧ B.part a i x < (B.P a : ℤ) * B.D (B.hi a) := by
  obtain ⟨he, hj, _⟩ := B.jump_spec hi x
  have hp : 0 ≤ (B.P a : ℤ) := Int.natCast_nonneg _
  have ht : (0 : ℤ) < 2 ^ B.bits a := by positivity
  unfold part chop
  constructor
  · exact add_nonneg (B.atom_range hi x).1
      (mul_nonneg hp (mul_nonneg ht.le (Int.ediv_nonneg hj ht.le)))
  · -- Rounding down the jump can only decrease the new representative.
    rw [P, ← B.cast_base_succ]
    refine lt_of_le_of_lt ?_ (B.atom_range (Nat.lt_succ_of_lt hi) x).2
    rw [he]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hp)
    rw [mul_comm]
    exact Int.ediv_mul_le _ ht.ne'

theorem part_same (B : Book) (a i : ℕ) {x y : ℤ}
    (h : (x : ZMod (B.D i)) = (y : ZMod (B.D i))) : B.part a i x = B.part a i y := by
  simp only [part, jump, atom, h]

private lemma sect_add_same (B : Book) (a : ℕ) (x h : ℤ) :
    B.Same (range (B.hi a)) (B.sect a x + B.P a * h) x := by
  intro l hl
  have hz : (B.P a : ZMod (B.D l)) = 0 := B.cast_moduli_zero hl
  simp only [sect, part, Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast, hz,
    zero_mul, add_zero]
  calc
    _ = ∑ i ∈ range (B.hi a), if l = i then (x : ZMod (B.D l)) else 0 :=
      sum_congr rfl fun i hi ↦ B.atom_mod _ _ _ (mem_range.mp hi) (mem_range.mp hl) x
    _ = _ := by rw [sum_ite_eq, if_pos hl]

theorem coord (B : Book) (a : ℕ) (x : ℤ) :
    x = B.sect a x + (B.P a : ℤ) * B.high a x := by
  have hs : B.Same (range (B.hi a)) (B.sect a x) x := by
    simpa only [mul_zero, add_zero] using B.sect_add_same a x 0
  have hd : (B.P a : ℤ) ∣ x - B.sect a x := B.dvd_sub_of_same hs
  rw [high, Int.mul_ediv_cancel_of_dvd hd, add_sub_cancel]

theorem sect_same (B : Book) (a : ℕ) {x y : ℤ} (h : B.Same (range (B.hi a)) x y) :
    B.sect a x = B.sect a y :=
  sum_congr rfl fun i hi ↦ B.part_same a i (h i hi)

theorem realize (B : Book) (a : ℕ) (x h : ℤ) :
    B.Same (range (B.hi a)) (B.sect a x + B.P a * h) x ∧
      B.high a (B.sect a x + B.P a * h) = h := by
  have hs := B.sect_add_same a x h
  refine ⟨hs, ?_⟩
  rw [high, B.sect_same a hs, add_sub_cancel_left]
  exact Int.mul_ediv_cancel_left _ (Nat.cast_pos.mpr (B.P_pos a)).ne'

theorem high_inj (B : Book) (a : ℕ) {x y : ℤ} (h : B.Same (range (B.hi a)) x y)
    (hh : B.high a x = B.high a y) : x = y := by
  calc
    x = B.sect a x + (B.P a : ℤ) * B.high a x := B.coord a x
    _ = B.sect a y + (B.P a : ℤ) * B.high a y := by rw [B.sect_same a h, hh]
    _ = y := (B.coord a y).symm

end Erdos66.Book
