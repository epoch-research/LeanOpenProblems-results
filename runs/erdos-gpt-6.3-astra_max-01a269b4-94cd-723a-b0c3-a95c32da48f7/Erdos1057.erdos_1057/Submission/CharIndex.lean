import Mathlib

/-! Indexing all complex Dirichlet characters of bounded positive level. -/

namespace Erdos1057

open Finset DirichletCharacter

/-- A character together with its level. -/
abbrev CharId := Σ n : ℕ, DirichletCharacter ℂ n

/-- All characters at a positive level, with the level-zero fiber omitted. -/
noncomputable def charsAt (n : ℕ) : Finset (DirichletCharacter ℂ n) :=
  if 0 < n then univ else ∅

theorem charsAt_eq_univ (n : ℕ) [NeZero n] : charsAt n = univ :=
  if_pos (NeZero.pos n)

/-- All characters of levels from `1` through `D`, including imprimitive ones. -/
noncomputable def charList (D : ℕ) : Finset CharId :=
  (Ico 1 (D + 1)).sigma charsAt

theorem mem_charList {D : ℕ} {i : CharId} :
    i ∈ charList D ↔ 0 < i.1 ∧ i.1 ≤ D := by
  rw [charList, mem_sigma, mem_Ico, Nat.lt_succ_iff]
  refine ⟨fun hi ↦ hi.1, fun hi ↦ ⟨hi, ?_⟩⟩
  rw [charsAt, if_pos hi.1]
  exact mem_univ _

theorem card_charList (D : ℕ) : (charList D).card ≤ D ^ 2 := by
  rw [charList, card_sigma]
  calc
    _ ≤ ∑ _n ∈ Ico 1 (D + 1), D := by
      refine sum_le_sum fun n hn ↦ ?_
      obtain ⟨hn₀, hnD⟩ := mem_Ico.mp hn
      have : NeZero n := NeZero.of_pos hn₀
      rw [charsAt_eq_univ, card_univ, ← Nat.card_eq_fintype_card,
        card_eq_totient_of_hasEnoughRootsOfUnity]
      exact (Nat.totient_le n).trans (Nat.lt_succ_iff.mp hnD)
    _ = D ^ 2 := by simp [Nat.card_Ico, pow_two]

theorem charList_distinct {i j : CharId} (hne : i ≠ j) (h : i.1 = j.1) :
    (h ▸ i.2) ≠ j.2 :=
  fun he ↦ hne (Sigma.eq h he)

theorem sum_charList {D : ℕ} {M : Type} [AddCommMonoid M] (f : CharId → M) :
    ∑ i ∈ charList D, f i = ∑ n ∈ Ico 1 (D + 1), ∑ χ ∈ charsAt n, f ⟨n, χ⟩ :=
  Finset.sum_sigma (Ico 1 (D + 1)) charsAt f

/-- At a fixed level the primitive character determines the original character. -/
theorem card_charsAt_low {n : ℕ} [NeZero n] (R : ℕ) :
    ((charsAt n).filter (fun χ ↦ χ.conductor < R)).card ≤ R ^ 2 := by
  refine le_trans ?_ (card_charList R)
  refine card_le_card_of_injOn (fun χ ↦ ⟨χ.conductor, χ.primitiveCharacter⟩) ?_ ?_
  · intro χ hχ
    exact mem_charList.mpr ⟨Nat.pos_of_ne_zero χ.conductor_ne_zero, (mem_filter.mp hχ).2.le⟩
  · intro χ _ ψ _ h
    have lift_eq {i j : CharId} (e : i = j) (hi : i.1 ∣ n) (hj : j.1 ∣ n) :
        changeLevel hi i.2 = changeLevel hj j.2 := by
      subst j
      rfl
    simpa only [changeLevel_primitiveCharacter] using
      lift_eq h χ.conductor_dvd_level ψ.conductor_dvd_level

end Erdos1057
