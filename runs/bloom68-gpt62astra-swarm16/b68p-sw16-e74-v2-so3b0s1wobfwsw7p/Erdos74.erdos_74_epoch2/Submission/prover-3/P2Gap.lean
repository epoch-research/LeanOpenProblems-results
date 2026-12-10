import FormalConjecturesUtil

/-! # Distance scales and an empty annulus -/

namespace E74

def radius : ℕ → ℕ
  | 0 => 1
  | t + 1 => (2*t+1) * (radius t + 1)

theorem radius_le_succ (t : ℕ) : radius t ≤ radius (t+1) := by
  simp only [radius]
  exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by omega))

theorem radius_mono : Monotone radius := monotone_nat_of_le_succ radius_le_succ

theorem thickGap {t : ℕ} (s : Finset ℕ) (h : s.card ≤ 2*t) : ∃ a : ℕ,
    a + radius t + 1 ≤ radius (t+1) ∧ ∀ d ∈ s, d ≤ a ∨ a + radius t + 1 < d := by
  classical
  let K := 2*t+1
  let L := radius t+1
  by_contra! hn
  have hh (i : Fin K) : ∃ d ∈ s, (i : ℕ) * L < d ∧ d ≤ ((i : ℕ)+1)*L := by
    have he : i.val * L + radius t + 1 = (i.val + 1)*L := by simp [L, Nat.add_mul, Nat.add_assoc]
    have hi := hn (i.val*L) (he ▸ Nat.mul_le_mul_right L i.isLt)
    simpa only [he] using hi
  choose f hf hlt hle using hh
  let f' (i : Fin K) : s := ⟨f i, hf i⟩
  have hstrict {i j : Fin K} (hij : i < j) : f i < f j :=
    (hle i).trans_lt <| (Nat.mul_le_mul_right L hij).trans_lt (hlt j)
  have hinj : Function.Injective f' := by
    intro i j he
    have hfij : f i = f j := congrArg Subtype.val he
    rcases lt_trichotomy i j with hi | hi | hi
    · exact False.elim ((hstrict hi).ne hfij)
    · exact hi
    · exact False.elim ((hstrict hi).ne hfij.symm)
  have he := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin, Fintype.card_coe] at he
  omega

end E74
