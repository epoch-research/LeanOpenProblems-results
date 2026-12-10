import Submission.BoseChowla

/-!
# Elementary finite upper bounds for strong B₃ sets

Injecting three-element multisets into their sums gives a binomial bound.
The resulting cubic constant is 18, not the conjectured constant 1.
This module does not import or use either conjecture declaration.
-/

namespace BoseChowla

open Finset

/-- The unordered triples inject into `Icc 3 (3 * N)`, including repeated entries. -/
theorem multichoose_card_le {N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Icc 1 N) (hB : StrongB3 A) :
    A.card.multichoose 3 ≤ 3 * N - 2 := by
  classical
  let m (s : Sym A 3) : Multiset ℕ := (s : Multiset A).map Subtype.val
  have hmc (s : Sym A 3) : (m s).card = 3 := by simp [m]
  have hmem (s : Sym A 3) (x : ℕ) (hx : x ∈ m s) : x ∈ A := by
    obtain ⟨a, _, rfl⟩ := Multiset.mem_map.mp hx
    exact a.property
  let g : Sym A 3 → ↥(Icc 3 (3 * N)) := fun s =>
    ⟨(m s).sum, Finset.mem_Icc.mpr ⟨by
      have h := Multiset.card_nsmul_le_sum (s := m s) (a := 1)
        (fun x hx => (mem_Icc.mp (hA (hmem s x hx))).1)
      simpa [hmc] using h,
      by
      have h := Multiset.sum_le_card_nsmul (m s) N
        (fun x hx => (mem_Icc.mp (hA (hmem s x hx))).2)
      simpa [hmc] using h⟩⟩
  have hinj : Function.Injective g := by
    intro s t h
    apply Sym.ext
    apply Multiset.map_injective Subtype.val_injective
    exact hB (m s) (m t) (hmc s) (hmc t) (hmem s) (hmem t)
      (congrArg Subtype.val h)
  have hcard := Fintype.card_le_of_injective g hinj
  simp only [Sym.card_sym_eq_multichoose, Fintype.card_coe, Nat.card_Icc] at hcard
  convert hcard using 1
  omega

/-- The polynomial form of the number of unordered triples. -/
theorem six_mul_multichoose_three (k : ℕ) :
    6 * k.multichoose 3 = k * (k + 1) * (k + 2) := by
  rw [Nat.multichoose_eq, show k + 3 - 1 = k + 2 by omega]
  have h₁ := Nat.add_one_mul_choose_eq k 1
  have h₂ := Nat.add_one_mul_choose_eq (k + 1) 2
  simp only [Nat.choose_one_right] at h₁
  have h₃ := congrArg (fun x : ℕ => x * (k + 2)) h₁
  nlinarith

/-- A coarse cubic upper bound, insufficient for the sharp asymptotic conjecture. -/
theorem cube_card_le {N : ℕ} {A : Finset ℕ}
    (hA : A ⊆ Icc 1 N) (hB : StrongB3 A) : A.card ^ 3 ≤ 18 * N := by
  have h := Nat.mul_le_mul_left 6 (multichoose_card_le hA hB)
  rw [six_mul_multichoose_three] at h
  have h₂ : 6 * (3 * N - 2) ≤ 18 * N := by omega
  nlinarith

end BoseChowla
