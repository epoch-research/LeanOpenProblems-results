import FormalConjecturesUtil

/-! Binary dual minimum by an arbitrary-plane pencil count. -/

open Configuration Finset
open scoped Classical
namespace SparseCrossCodeBinary

variable {P L : Type} [Membership P L] [Fintype P] [Fintype L]
variable [ProjectivePlane P L]

lemma lines_through (p : P) :
    (Finset.univ.filter fun l : L => p ∈ l).card = ProjectivePlane.order P L + 1 := by
  classical
  have h := ProjectivePlane.lineCount_eq L p
  simpa only [lineCount, Nat.card_eq_fintype_card, Fintype.card_subtype] using h

/-- Every nonempty point set meeting each line evenly has at least n+2 points. -/
theorem binary_dual_minimum (S : Finset P) (hS : S.Nonempty)
    (heven : ∀ l : L, 2 ∣ (S.filter fun p => p ∈ l).card) :
    ProjectivePlane.order P L + 2 ≤ S.card := by
  classical
  obtain ⟨p, hp⟩ := hS
  let T : Finset L := Finset.univ.filter fun l => p ∈ l
  have hT : T.card = ProjectivePlane.order P L + 1 := lines_through p
  have hpos : 0 < T.card := by omega
  obtain ⟨l₀, hl₀⟩ := Finset.card_pos.mp hpos
  have hp₀ : p ∈ l₀ := (Finset.mem_filter.mp hl₀).2
  let f : P → L := fun q => if h : p ≠ q then HasLines.mkLine h else l₀
  have hcover : T ⊆ (S.erase p).image f := by
    intro l hl
    have hpl : p ∈ l := (Finset.mem_filter.mp hl).2
    let Y : Finset P := S.filter fun q => q ∈ l
    have hpY : p ∈ Y := Finset.mem_filter.mpr ⟨hp, hpl⟩
    have hYpos : 0 < Y.card := Finset.card_pos.mpr ⟨p, hpY⟩
    have htwo : 2 ≤ Y.card := Nat.le_of_dvd hYpos (heven l)
    have he := Finset.card_erase_add_one hpY
    have hxpos : 0 < (Y.erase p).card := by omega
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hxpos
    have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
    have hqY : q ∈ Y := (Finset.mem_erase.mp hq).2
    have hqS : q ∈ S := (Finset.mem_filter.mp hqY).1
    have hql : q ∈ l := (Finset.mem_filter.mp hqY).2
    have hpq : p ≠ q := Ne.symm hqp
    have ha := HasLines.mkLine_ax (L := L) hpq
    have heq := (Nondegenerate.eq_or_eq ha.1 ha.2 hpl hql).resolve_left hpq
    have hf : f q = l := by simpa [f, hpq] using heq
    exact Finset.mem_image.mpr ⟨q, Finset.mem_erase.mpr ⟨hqp, hqS⟩, hf⟩
  have hcard : T.card ≤ (S.erase p).card := calc
    T.card ≤ ((S.erase p).image f).card := Finset.card_le_card hcover
    _ ≤ (S.erase p).card := Finset.card_image_le
  have he := Finset.card_erase_add_one hp
  omega

lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · left; rfl
  · right; rfl

/-- Integer line sums divisible by two make the odd support a binary dual word. -/
theorem odd_support_has_even_lines (y : P → ℤ)
    (horth : ∀ l : L, (2 : ℤ) ∣
      ∑ p ∈ Finset.univ.filter (fun p : P => p ∈ l), y p) :
    ∀ l : L, 2 ∣ ((Finset.univ.filter fun p => ¬ (2 : ℤ) ∣ y p).filter
      fun p => p ∈ l).card := by
  classical
  intro l
  let T : Finset P := Finset.univ.filter fun p : P => p ∈ l
  have hchar (p : P) : (y p : ZMod 2) =
      (if ¬ (2 : ℤ) ∣ y p then (1 : ZMod 2) else 0) := by
    by_cases h : (2 : ℤ) ∣ y p
    · have hz : (y p : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr h
      simp [h, hz]
    · have hn : (y p : ZMod 2) ≠ 0 := by
        intro hz
        exact h ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp hz)
      rcases zmod2_cases (y p : ZMod 2) with hz | ho
      · exact (hn hz).elim
      · simp [h, ho]
  have hzero : (∑ p ∈ T, (y p : ZMod 2)) = 0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (∑ p ∈ T, y p) 2).mpr (horth l)
    simpa using h
  have hsum : (∑ p ∈ T, (y p : ZMod 2)) =
      (((T.filter fun p => ¬ (2 : ℤ) ∣ y p).card : ℕ) : ZMod 2) := by
    calc
      _ = ∑ p ∈ T, (if ¬ (2 : ℤ) ∣ y p then (1 : ZMod 2) else 0) := by
        apply Finset.sum_congr rfl
        intro p _
        exact hchar p
      _ = _ := Finset.sum_boole (R := ZMod 2) _ T
  have hset : T.filter (fun p => ¬ (2 : ℤ) ∣ y p) =
      (Finset.univ.filter fun p => ¬ (2 : ℤ) ∣ y p).filter (fun p => p ∈ l) := by
    ext p
    simp [T, and_comm]
  rw [hset] at hsum
  apply (ZMod.natCast_eq_zero_iff _ 2).mp
  exact hsum.symm.trans hzero

/-- Projective-plane form of the odd-support minimum used in the lift. -/
theorem odd_support_minimum (y : P → ℤ)
    (horth : ∀ l : L, (2 : ℤ) ∣
      ∑ p ∈ Finset.univ.filter (fun p : P => p ∈ l), y p)
    (hne : (Finset.univ.filter fun p => ¬ (2 : ℤ) ∣ y p).Nonempty) :
    ProjectivePlane.order P L + 2 ≤
      (Finset.univ.filter fun p => ¬ (2 : ℤ) ∣ y p).card := by
  apply binary_dual_minimum _ hne
  exact odd_support_has_even_lines y horth

end SparseCrossCodeBinary
