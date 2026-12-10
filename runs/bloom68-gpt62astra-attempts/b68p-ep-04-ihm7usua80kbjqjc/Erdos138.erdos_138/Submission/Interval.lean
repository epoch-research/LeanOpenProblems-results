import Submission.Digits
import Submission.Params
import Submission.Common

/-! # Pulling a splitter on digit keys back to an interval coloring -/

namespace E138

open Filter

/-- A universal splitter for finite families of words with quadratic radius rows. -/
def AbstractSplitter : Prop :=
  ∀ A : ℕ, ∀ᶠ n : ℕ in atTop,
    ∀ (Z I : Type) [Fintype Z] [DecidableEq Z] [Fintype I]
      (R : ℕ) (W : Finset (Fin (n ^ 20) → Z))
      (w : I → Fin (n ^ 20) → Z) (q : I → Fin (n ^ 20) → Fin (R + 1)) (H : I → ℕ),
      W.card ≤ 2 ^ (n ^ 11) → R ≤ 2 ^ (n ^ 11) →
      2 * Fintype.card I ≤ 2 ^ (A * n ^ 20) →
      Fintype.card Z * (10 * R + 10) ^ 4 ≤ 2 ^ (3 * n ^ 11) →
      (∀ i, w i ∈ W ∧ 1 ≤ H i ∧ H i ≤ R ∧ QuadRows (w i) (q i) (H i)) →
      ∃ col : Z × Fin (R + 1) → Bool, ∀ (i : I) (j : Bool), ∃ t : Fin (n ^ 20),
        col (fullKey (w i) (q i) t) = j

/-- Color each integer by the color of its digit row and squared radius. -/
theorem interval_of_abstract (h : AbstractSplitter) :
    ∀ C : ℕ, 1 ≤ C → ∀ᶠ n : ℕ in atTop, ∃ f : ℕ → Bool,
      ∀ a d : ℕ, 0 < d → a + (n ^ 20 - 1) * d < 2 ^ (C * n ^ 20) →
        ∀ j : Bool, ∃ t : Fin (n ^ 20), f (a + t.val * d) = j := by
  classical
  intro C hC
  filter_upwards [eventually_params C hC, h (8 * C + 8)] with n hp hsplit
  let k := plen n
  let r := places C n
  let b := radix n
  let R := cap C n
  let N := b ^ r
  obtain ⟨hn, hr, hb, hdiv, hlo, hsize, hwords, hR, htable⟩ := hp
  have hk : 2 ≤ k := (show 2 ≤ n from (by decide : 2 ≤ 64).trans hn).trans
    (Nat.le_self_pow (by decide : 20 ≠ 0) n)
  -- One test for every legal progression in the digit box.
  let I := {p : Fin N × Fin N // 0 < p.2.val ∧ p.1.val + (k - 1) * p.2.val < N}
  let x (i : I) (t : Fin k) := i.val.1.val + t.val * i.val.2.val
  let w (i : I) (t : Fin k) := rowAt k r b (x i t)
  let q (i : I) (t : Fin k) := radAt r b (x i t)
  have hdata (i : I) : ∃ H : ℕ, 1 ≤ H ∧ H ≤ R ∧ QuadRows (w i) (q i) H :=
    exists_quadRows hk hr hb hdiv i.property.1 i.property.2
  choose H hpos hle hquad using hdata
  have hI : Fintype.card I ≤ N ^ 2 := calc
    Fintype.card I ≤ Fintype.card (Fin N × Fin N) :=
      Fintype.card_le_of_injective (fun i : I => i.val) Subtype.val_injective
    _ = N ^ 2 := by simp [pow_two]
  have hZ : Fintype.card (RowType k r) = (4 * k + 1) ^ r := by simp [RowType]
  obtain ⟨col, hcol⟩ := hsplit (RowType k r) I R (rowSet k r) w q H
    ((rowSet_card_le k r).trans hwords) hR ((Nat.mul_le_mul_left 2 hI).trans hsize)
    (by rw [hZ]; exact htable)
    (fun i => ⟨rowAt_mem_rowSet _ _ hdiv, hpos i, hle i, hquad i⟩)
  refine ⟨fun y => col (rowAt k r b y, radAt r b y), ?_⟩
  intro a d hd htop j
  have hend : a + (k - 1) * d < N := htop.trans_le hlo
  have ha : a < N := (Nat.le_add_right ..).trans_lt hend
  have hdN : d < N := calc
    d ≤ (k - 1) * d := Nat.le_mul_of_pos_left d (by omega)
    _ ≤ a + (k - 1) * d := Nat.le_add_left ..
    _ < N := hend
  let i : I := ⟨(⟨a, ha⟩, ⟨d, hdN⟩), hd, hend⟩
  exact hcol i j

end E138
